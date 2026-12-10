module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

/-!
# Spec `DepthRoughnessDichotomy` (Episode 45 Goodell-vs-Cary depth-roughness debate)

Formal specification of the two time discretizations of depth-varying roughness `n(h)` debated in
Full Momentum Episode 45:

* **Implicit preprocessed face table** (Goodell): conveyance `K(h) = A(h) · R(h)^(2/3) / n(h)` is
  evaluated at the current depth inside the solve.
* **Explicit lagged update** (Cary): wide-channel Manning normal depth `h = α · n^(1/β)` is solved
  with the roughness of the previous iterate, `h_{k+1} = Φ(h_k) = α · (n₀ · h_k^ε)^(1/β)`, for the
  power-law roughness `n(h) = n₀ · h^ε` (`β = 5/3` for wide-channel Manning).

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `DepthRoughnessDichotomy`

| Item | Kind | Source pointer | Paired model probe (engine L2 pending) |
| :--- | :--- | :--- | :--- |
| `A, R, n : ℝ → ℝ` (area, hydraulic radius, roughness as exact real functions of depth) | abstract-input | Preprocessed 2D face property tables (elevation-indexed `A`, `R`, `n`) | `probe_implicit_conveyance_monotone` |
| Monotone hydraulic radius `R` (fails at overbank breaks where `R` drops, Control `C4`) | skipped-branch | Compound channel / levee overtopping conveyance discontinuity | `probe_c4_overbank_radius_drop` |
| Wide-channel normal depth `h = α · n^(1/β)` replaces the full momentum / diffusion-wave solve | abstract-input | Manning normal-depth relation, `β = 5/3` | `probe_lagged_depth_flip` |
| Power-law roughness `n(h) = n₀ · h^ε` on `h > 0` (dry `h → 0⁺` branch not modelled, Control `C2`) | startup-override | Shallow sheet-flow depth-roughness curves | `probe_lagged_depth_flip` |
| Linearized multiplier only (bounded single-step magnitude `|Δh|` not proved, Control `C8`) | skipped-branch | First-step startup behaviour of the lagged update | `probe_lagged_depth_flip` |
| Exact real arithmetic instead of `f32` table interpolation | abstract-input | Solver `f32` face tables | `probe_implicit_conveyance_monotone` |
-/

@[expose] public section

noncomputable section

namespace FloodLeanEp45FlowRoughness.DepthRoughnessDichotomy

/-- Implicit preprocessed conveyance `K(h) = A(h) · R(h)^(2/3) / n(h)`. -/
def conveyance (A R n : ℝ → ℝ) (h : ℝ) : ℝ :=
  A h * R h ^ ((2 : ℝ) / 3) / n h

/-- Power-law depth roughness `n(h) = n₀ · h^ε`. -/
def powerLawRoughness (n0 ε : ℝ) (h : ℝ) : ℝ :=
  n0 * h ^ ε

/-- Lagged depth update `Φ(h) = α · (n₀ · h^ε)^(1/β)` (wide-channel normal depth evaluated with
the roughness of the previous iterate). -/
def laggedDepthMap (α n0 ε β : ℝ) (h : ℝ) : ℝ :=
  α * powerLawRoughness n0 ε h ^ (1 / β)

/-- Linearized deviation after `k` lagged steps with multiplier `λ`: `e_k = λ^k · e₀`. -/
def linearDeviation (lam e0 : ℝ) (k : ℕ) : ℝ :=
  lam ^ k * e0

/-- Implicit-table validity on a depth set `S`: positive strictly increasing area and hydraulic
radius, positive non-increasing roughness. -/
structure ImplicitConveyanceValid (A R n : ℝ → ℝ) (S : Set ℝ) : Prop where
  hAPos : ∀ h ∈ S, 0 < A h
  hRPos : ∀ h ∈ S, 0 < R h
  hnPos : ∀ h ∈ S, 0 < n h
  hAMono : StrictMonoOn A S
  hRMono : StrictMonoOn R S
  hnAnti : AntitoneOn n S

/-- Lagged-update validity: positive coefficients and a positive fixed point `Φ(h*) = h*`. -/
structure LaggedDepthValid (α n0 ε β hs : ℝ) : Prop where
  hAlpha : 0 < α
  hN0 : 0 < n0
  hBeta : 0 < β
  hDepth : 0 < hs
  hFixed : laggedDepthMap α n0 ε β hs = hs

/-- Flip regime of a linearized lagged update: multiplier below `-1`, nonzero initial deviation. -/
structure FlipValid (lam e0 : ℝ) : Prop where
  hLam : lam < -1
  hE0 : e0 ≠ 0

end FloodLeanEp45FlowRoughness.DepthRoughnessDichotomy
