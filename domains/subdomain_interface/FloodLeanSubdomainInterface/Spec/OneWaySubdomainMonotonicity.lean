module

public import Mathlib.Tactic

/-!
# Spec `OneWaySubdomainMonotonicity` (monotone subgrid operator, one-way breakout validity)

Formal specification of a subdomain interior solve of a semi-implicit (subgrid / diffusive-wave
linearised) 2D model, `A h = r + B hΓ`, where

* `A : n → n → ℝ` is the interior operator, assumed to be a **monotone Z-matrix with strictly
  positive row sums** (`A i j ≤ 0` for `i ≠ j`, `γ ≤ ∑ j, A i j` with `γ > 0`) — this pack's
  own linear-operator hypotheses motivated by subgrid semi-implicit shallow-water background
  (cf. Casulli 2009, DOI 10.1002/fld.1896);
* `B : n → m → ℝ` couples interior cells to the interface (boundary) stage vector `hΓ : m → ℝ`
  and is entrywise non-negative with row sums bounded by `β`;
* `r` is the remaining right-hand side (previous-step storage, rainfall, upstream inflow).

The frozen theorems state the discrete maximum principle (`A x ≥ 0 → x ≥ 0`), the induced
`l_inf` stability bound `|x i| ≤ M / γ`, uniqueness, the comparison principle for interface
stage perturbations `δhΓ ≥ 0` with exact bound `0 ≤ δh ≤ β δ / γ`, and exact one-way
(downstream-to-upstream) decoupling at fixed `A`, `r`, and coupling inputs when the backwater
weight vanishes — in particular, for the directional model weight `κ * max 0 (c - u)` (`c > 0`,
`κ ≥ 0`), `u ≥ c` (including the critical endpoint `u = c` with one stationary characteristic)
yields vanishing weight, while `κ > 0` and `u < c` yield strictly positive weight.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `OneWaySubdomainMonotonicity`

| Item | Kind | Source pointer | `L1` model probe | `L2` compiled-engine status |
| :--- | :--- | :--- | :--- | :--- |
| Interior operator `A` (linearised, frozen-coefficient; nonlinear conveyance / wetting updates between Picard iterations NOT modelled) | abstract-input | Semi-implicit subgrid / diffusive-wave interior system assembly (analytical L1 model; no engine source pinned) | `probe_ow_mmatrix_comparison_exact` | Pending |
| M-matrix property (`A i j ≤ 0` off-diagonal, strictly positive row sums `≥ γ`); fails for non-monotone higher-order or non-orthogonal-mesh corrections | abstract-input | Two-point-flux / subgrid operator sign structure (analytical L1 model) | `probe_ow_nonmonotone_operator_falsifier` | Pending |
| Interface coupling `B ≥ 0` with row sums `≤ β` | abstract-input | Interface boundary-stage coupling (analytical L1 model) | `probe_ow_perturbation_magnitude_bound` | Pending |
| Directional zero-backwater model weight `κ * max 0 (c - u)`: vanishes when `u ≥ c > 0` (including critical `u = c`), strictly positive when `κ > 0` and `u < c`; engine-specific subcritical/reversal branches excluded | skipped-branch | One-way breakout interface condition (analytical L1 model; `A`, `r`, and coupling inputs held fixed in OW.9) | `probe_c5_flow_reversal_backwater_counterexample` | Pending |
| Characteristic speeds `u ± c` taken as given interface data (`c = sqrt(g h)` evaluation, dry interface `c = 0` NOT modelled) | abstract-input | Interface Froude-number evaluation (analytical L1 model) | `probe_ow_froude_threshold_sweep` | Pending |
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanSubdomainInterface.OneWaySubdomainMonotonicity

/-- Matrix-vector product `(A x) i = ∑ j, A i j * x j` (rectangular). -/
def matVec {n m : Type*} [Fintype m] (A : n → m → ℝ) (x : m → ℝ) (i : n) : ℝ :=
  ∑ j, A i j * x j

/-- Validity bundle for a monotone subgrid / semi-implicit interior operator: a Z-matrix
(`A i j ≤ 0` for `i ≠ j`) whose row sums are bounded below by `γ > 0`. -/
structure MonotoneSubgridOperator {n : Type*} [Fintype n] (A : n → n → ℝ) (γ : ℝ) : Prop where
  hOffDiag : ∀ i j, i ≠ j → A i j ≤ 0
  hGammaPos : 0 < γ
  hRowSum : ∀ i, γ ≤ ∑ j, A i j

/-- `h` solves the subdomain interior system `A h = r + B hΓ`. -/
def IsSubdomainSolution {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (B : n → m → ℝ) (r : n → ℝ) (hΓ : m → ℝ) (h : n → ℝ) : Prop :=
  ∀ i, matVec A h i = r i + matVec B hΓ i

/-- Validity bundle for a one-way subdomain breakout solve: monotone interior operator `A`
(modulus `γ`) and entrywise non-negative interface coupling `B` with row sums `≤ β`. -/
structure OneWayBreakoutValid {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (B : n → m → ℝ) (γ β : ℝ) : Prop where
  hMono : MonotoneSubgridOperator A γ
  hBNonneg : ∀ i k, 0 ≤ B i k
  hBetaNonneg : 0 ≤ β
  hBRow : ∀ i, ∑ k, B i k ≤ β

/-- Backwater (downstream-to-upstream) coupling weight carried by the negative characteristic
`u - c` at an interface face: `κ * max 0 (c - u)` (flux-vector-splitting negative part). -/
def backwaterCoupling (κ u c : ℝ) : ℝ :=
  κ * max 0 (c - u)

/-- Validity bundle for a directional zero-backwater interface outflow face:
positive celerity `c > 0`, outward velocity `u ≥ c` (supercritical `u > c` or critical endpoint
`u = c` where one characteristic is stationary), and a non-negative coupling scale `κ ≥ 0`. -/
structure SupercriticalOutflow (κ u c : ℝ) : Prop where
  hCelerityPos : 0 < c
  hFroude : c ≤ u
  hKappaNonneg : 0 ≤ κ

end FloodLeanSubdomainInterface.OneWaySubdomainMonotonicity
