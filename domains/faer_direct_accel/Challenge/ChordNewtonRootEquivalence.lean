module

public import FloodLeanFaerDirectAccel.Spec.ChordNewtonRootEquivalence

/-! Frozen challenge statements for `ChordNewtonRootEquivalence`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanFaerDirectAccel.ChordNewtonRootEquivalence

/-- CN.1 Exact-residual gate conservation bound: any iterate `z` accepted by the
exact-residual stopping gate `|F z i| ≤ ε` obeys the per-cell mass-balance bound
and global mass-defect bound `|∑ i, F z i| ≤ |n| * ε`, for any `z` regardless of
which linear solver or cached preconditioner produced it. -/
theorem residual_gate_conservation_bound {n : Type*} [Fintype n]
    (F storageDiff netFlux source : (n → ℝ) → (n → ℝ)) (z : n → ℝ) (ε : ℝ)
    (h : ResidualGateValid F storageDiff netFlux source z ε) :
    (∀ i, |cellMassDefect storageDiff netFlux source z i| ≤ ε) ∧
    globalMassDefect (F z) ≤ (Fintype.card n : ℝ) * ε := sorry

/-- CN.2 Zero-tolerance exact root: when `ε = 0`, the accepted iterate satisfies exact
zero per-cell and global mass-conservation defect. -/
theorem exact_root_zero_mass_defect {n : Type*} [Fintype n]
    (F storageDiff netFlux source : (n → ℝ) → (n → ℝ)) (z : n → ℝ)
    (h : ResidualGateValid F storageDiff netFlux source z 0) :
    (∀ i, cellMassDefect storageDiff netFlux source z i = 0) ∧
    globalMassDefect (F z) = 0 := sorry

/-- CN.2b Two-iterate root-distance bound: under an `l_inf`-coercive residual operator `F`
with modulus `α > 0`, any two iterates `z₁` (e.g. fresh Newton) and `z₂` (e.g. stale
chord-Newton) accepted at tolerances `ε₁` and `ε₂` satisfy `|z₁ i - z₂ i| ≤ (ε₁ + ε₂) / α`. -/
theorem two_iterate_root_distance_bound {n : Type*} (F : (n → ℝ) → (n → ℝ)) (α : ℝ)
    (h : CoerciveResidualValid F α)
    (z₁ z₂ : n → ℝ) (ε₁ ε₂ : ℝ)
    (h₁ : PassesResidualGate F z₁ ε₁) (h₂ : PassesResidualGate F z₂ ε₂) :
    ∀ i, |z₁ i - z₂ i| ≤ (ε₁ + ε₂) / α := sorry

/-- CN.2c Exact root uniqueness (fresh-Newton vs chord-Newton equivalence): under an
`l_inf`-coercive residual operator `F`, any two zero-residual solutions `z₁, z₂`
coincide identically (`z₁ = z₂`). -/
theorem exact_root_unique_of_coercive {n : Type*} (F : (n → ℝ) → (n → ℝ)) (α : ℝ)
    (h : CoerciveResidualValid F α)
    (z₁ z₂ : n → ℝ)
    (h₁ : PassesResidualGate F z₁ 0) (h₂ : PassesResidualGate F z₂ 0) :
    z₁ = z₂ := sorry

/-- CN.3 Geometric error contraction: under `ν (E v) ≤ ρ * ν v` with `0 ≤ ρ < 1`,
every iterate obeys `ν (e k) ≤ ρ ^ k * ν (e 0)`. -/
theorem chord_newton_geometric_bound {V : Type*} (E : V → V) (ν : V → ℝ)
    (e : ℕ → V) (ρ : ℝ) (h : ChordContractionValid E ν e ρ) :
    ∀ k : ℕ, ν (e k) ≤ ρ ^ k * ν (e 0) := sorry

/-- CN.4 Monotone non-increasing error sequence: `ν (e (k + 1)) ≤ ν (e k)` for all `k`. -/
theorem chord_newton_monotone_nonincreasing {V : Type*} (E : V → V) (ν : V → ℝ)
    (e : ℕ → V) (ρ : ℝ) (h : ChordContractionValid E ν e ρ) :
    ∀ k : ℕ, ν (e (k + 1)) ≤ ν (e k) := sorry

/-- CN.5 Strict single-step decrease whenever the current error is strictly positive. -/
theorem chord_newton_strict_decrease_of_pos {V : Type*} (E : V → V) (ν : V → ℝ)
    (e : ℕ → V) (ρ : ℝ) (h : ChordContractionValid E ν e ρ) :
    ∀ k : ℕ, 0 < ν (e k) → ν (e (k + 1)) < ν (e k) := sorry

/-- CN.6 Concrete matrix `l_inf` contraction: if `‖I - M⁻¹ J‖_∞ ≤ ρ < 1` and
`∀ j, |e0 j| ≤ B` (`0 ≤ B`), then every cell error at iteration `k` obeys
`|(I - M⁻¹ J)^k e0|_i ≤ ρ ^ k * B`. -/
theorem matrix_chord_iter_bound {n : Type*} [Fintype n] [DecidableEq n]
    (MInv J : n → n → ℝ) (ρ : ℝ) (h : MatrixChordContractionValid MInv J ρ)
    (e0 : n → ℝ) (B : ℝ) (hB : 0 ≤ B) (h0 : ∀ j, |e0 j| ≤ B) :
    ∀ k i, |iterErr MInv J e0 k i| ≤ ρ ^ k * B := sorry

end FloodLeanFaerDirectAccel.ChordNewtonRootEquivalence
