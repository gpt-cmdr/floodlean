module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Spec `ChordNewtonRootEquivalence` (Chord-Newton & Cached-Factor PCG Safety)

Formal specification of:
1. Exact-residual stopping-gate conservation bounds: any iterate `z` passing the
   `l_inf` residual gate `|F z i| ≤ ε` for a cellwise mass-balance residual
   `F z i = storageDiff z i + netFlux z i - source z i` obeys the per-cell bound
   `|cellMassDefect| ≤ ε` and global conservation-defect bound `|∑ i, F z i| ≤ |n| * ε`.
2. Root-distance & exact-root equivalence (`two_iterate_root_distance_bound`,
   `exact_root_unique_of_coercive`): whenever `F` is `l_inf`-coercive with modulus `α > 0`
   (`α * ‖z₁ - z₂‖_∞ ≤ ‖F z₁ - F z₂‖_∞`), any two iterates `z₁` (e.g. fresh Newton) and
   `z₂` (e.g. stale chord-Newton) passing tolerances `ε₁, ε₂` satisfy
   `|z₁ i - z₂ i| ≤ (ε₁ + ε₂) / α`, and at `ε₁ = ε₂ = 0` they coincide (`z₁ = z₂`).
3. Linear geometric error contraction for chord-Newton / preconditioned Richardson
   updates `e_{k+1} = (I - M⁻¹ J) e_k` when `‖I - M⁻¹ J‖ ≤ ρ < 1`, both in an
   abstract normed-space formulation and in the concrete `l_inf` matrix-operator form.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `ChordNewtonRootEquivalence`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `F, storageDiff, netFlux, source` (exact nonlinear residual evaluation) | abstract-input | Semi-implicit 2D shallow-water Newton residual assembly | `probe_chord_newton_residual_gate_invariance` |
| Frozen linear Jacobian `J` (no wetting-front Jacobian jump across iterations) | abstract-input | Chord-Newton outer loop / `ras-commander-fast-unsteady (feat/p06-gpu-dw-amg @ 6fff80f) crates/fast-unsteady-2d/src/dw.rs` | `probe_chord_newton_wetting_front_jump_c8` |
| `dw.rs:929` pre-solve-in-tolerance inner-loop exit bypass (`accepted_before_correction` set when `inner_iterations == 0 && residual_depth.0 < volume_tolerance`, ending inner loop after 1 solve without re-testing post-wetting residual) | skipped-branch | `ras-commander-fast-unsteady (feat/p06-gpu-dw-amg @ 6fff80f) crates/fast-unsteady-2d/src/dw.rs:833-844,929-931` | `probe_chord_newton_pass0_exit_bypass_falsifier` |
| Finite-precision `f64` residual drift & cancellation in `F(z)` vs exact rational arithmetic | skipped-branch | Floating-point residual accumulation | `probe_chord_newton_residual_gate_invariance` |
| Max-iteration cap & stale-factor refactorization trigger (`k >= k_max` or `rho_est >= rho_crit`) | startup-override | Adaptive chord-Newton refactorization policy | `probe_chord_newton_wetting_front_jump_c8` |
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanFaerDirectAccel.ChordNewtonRootEquivalence

/-- Per-cell discrete wet/dry step mass-balance residual
`storageDiff z i + netFlux z i - source z i`. -/
def cellMassDefect {n : Type*}
    (storageDiff netFlux source : (n → ℝ) → (n → ℝ)) (z : n → ℝ) (i : n) : ℝ :=
  storageDiff z i + netFlux z i - source z i

/-- `l_inf` exact-residual stopping gate: every cell residual satisfies `|F z i| ≤ ε`. -/
def PassesResidualGate {n : Type*} (F : (n → ℝ) → (n → ℝ)) (z : n → ℝ) (ε : ℝ) : Prop :=
  ∀ i, |F z i| ≤ ε

/-- Global mass-conservation defect `|∑ i, r i|` across all mesh cells. -/
def globalMassDefect {n : Type*} [Fintype n] (r : n → ℝ) : ℝ :=
  |∑ i, r i|

/-- Validity bundle for an iterate `z` accepted by an exact-residual stopping gate `ε ≥ 0`
on a cellwise mass-balance residual `F`. -/
structure ResidualGateValid {n : Type*} [Fintype n]
    (F storageDiff netFlux source : (n → ℝ) → (n → ℝ)) (z : n → ℝ) (ε : ℝ) : Prop where
  hEpsNonneg : 0 ≤ ε
  hBalance : ∀ u i, F u i = cellMassDefect storageDiff netFlux source u i
  hGate : PassesResidualGate F z ε

/-- Validity bundle for an `l_inf`-coercive (inverse-stable) residual operator `F`
with modulus `α > 0`: whenever `|F z₁ j - F z₂ j| ≤ δ` holds at every cell `j`,
every cell difference obeys `α * |z₁ i - z₂ i| ≤ δ` (equivalently
`α * ‖z₁ - z₂‖_∞ ≤ ‖F z₁ - F z₂‖_∞`, as satisfied by strictly diagonally dominant
M-matrix / strongly monotone shallow-water residual operators). -/
structure CoerciveResidualValid {n : Type*} (F : (n → ℝ) → (n → ℝ)) (α : ℝ) : Prop where
  hAlphaPos : 0 < α
  hCoercive : ∀ (z₁ z₂ : n → ℝ) (δ : ℝ),
    (∀ j, |F z₁ j - F z₂ j| ≤ δ) → ∀ i, α * |z₁ i - z₂ i| ≤ δ

/-- Validity bundle for an abstract linear chord-Newton / cached-factor iteration
`e (k + 1) = E (e k)` with non-negative error functional `ν` and contraction factor
`0 ≤ ρ < 1` (`ν (E v) ≤ ρ * ν v`). -/
structure ChordContractionValid {V : Type*} (E : V → V) (ν : V → ℝ)
    (e : ℕ → V) (ρ : ℝ) : Prop where
  hRhoNonneg : 0 ≤ ρ
  hRhoLtOne : ρ < 1
  hNormNonneg : ∀ v, 0 ≤ ν v
  hStep : ∀ k, e (k + 1) = E (e k)
  hContract : ∀ v, ν (E v) ≤ ρ * ν v

/-- Matrix-vector product `(A * v)_i = ∑ j, A i j * v j`. -/
def matVec {n : Type*} [Fintype n] (A : n → n → ℝ) (v : n → ℝ) (i : n) : ℝ :=
  ∑ j, A i j * v j

/-- Iteration error matrix `E = I - M⁻¹ J` for preconditioner inverse `MInv` and Jacobian `J`. -/
def errMatrix {n : Type*} [Fintype n] [DecidableEq n] (MInv J : n → n → ℝ) : n → n → ℝ :=
  fun i j => (if i = j then 1 else 0) - ∑ k, MInv i k * J k j

/-- Iterated linear chord-Newton error sequence `e_{k+1} = (I - M⁻¹ J) e_k`. -/
def iterErr {n : Type*} [Fintype n] [DecidableEq n] (MInv J : n → n → ℝ) (e0 : n → ℝ) :
    ℕ → n → ℝ
  | 0 => e0
  | k + 1 => matVec (errMatrix MInv J) (iterErr MInv J e0 k)

/-- Validity bundle for concrete matrix chord-Newton contraction in the induced `l_inf`
operator norm: `max_i ∑_j |(I - M⁻¹ J)_{ij}| ≤ ρ < 1`. -/
structure MatrixChordContractionValid {n : Type*} [Fintype n] [DecidableEq n]
    (MInv J : n → n → ℝ) (ρ : ℝ) : Prop where
  hRhoNonneg : 0 ≤ ρ
  hRhoLtOne : ρ < 1
  hRowInf : ∀ i, ∑ j, |errMatrix MInv J i j| ≤ ρ

end FloodLeanFaerDirectAccel.ChordNewtonRootEquivalence
