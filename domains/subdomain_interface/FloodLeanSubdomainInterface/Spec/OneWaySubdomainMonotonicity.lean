module

public import Mathlib.Tactic

/-!
# Spec `OneWaySubdomainMonotonicity` (monotone subgrid operator, one-way breakout validity)

Formal specification of a subdomain interior solve of a semi-implicit (subgrid / diffusive-wave
linearised) 2D model, `A h = r + B hΓ`, where

* `A : n → n → ℝ` is the interior operator, assumed to be a **monotone Z-matrix with strictly
  positive row sums** (`A i j ≤ 0` for `i ≠ j`, `γ ≤ ∑ j, A i j` with `γ > 0`), i.e. a strictly
  row-diagonally-dominant M-matrix as produced by two-point-flux / subgrid semi-implicit
  discretisations with positive storage terms (cf. Casulli 2009, subgrid semi-implicit
  finite-volume shallow-water model);
* `B : n → m → ℝ` couples interior cells to the interface (boundary) stage vector `hΓ : m → ℝ`
  and is entrywise non-negative with row sums bounded by `β`;
* `r` is the remaining right-hand side (previous-step storage, rainfall, upstream inflow).

The frozen theorems state the discrete maximum principle (`A x ≥ 0 → x ≥ 0`), the induced
`l_inf` stability bound `|x i| ≤ M / γ`, uniqueness, the comparison principle for interface
stage perturbations `δhΓ ≥ 0` with exact bound `0 ≤ δh ≤ β δ / γ`, and exact one-way
(downstream-to-upstream) decoupling when the backwater coupling vanishes, in particular when
the backwater coupling is the negative-characteristic part `κ * max 0 (c - u)` and the interface
outflow is supercritical (`c ≤ u`, Froude number `u / c ≥ 1`).

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `OneWaySubdomainMonotonicity`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Interior operator `A` (linearised, frozen-coefficient; nonlinear conveyance / wetting updates between Picard iterations NOT modelled) | abstract-input | Semi-implicit subgrid / diffusive-wave interior system assembly (model-level; no engine source pinned) | `probe_ow_mmatrix_comparison_exact` (standalone L1 model probe; compiled-engine L2 pending) |
| M-matrix property (`A i j ≤ 0` off-diagonal, strictly positive row sums `≥ γ`); fails for non-monotone higher-order or non-orthogonal-mesh corrections | abstract-input | Two-point-flux / subgrid operator sign structure (model-level) | `probe_ow_nonmonotone_operator_falsifier` (standalone L1 model probe; compiled-engine L2 pending) |
| Interface coupling `B ≥ 0` with row sums `≤ β` | abstract-input | Interface boundary-stage coupling (model-level) | `probe_ow_perturbation_magnitude_bound` (standalone L1 model probe; compiled-engine L2 pending) |
| Zero-backwater / supercritical interface (`c ≤ u`): backwater coupling `κ * max 0 (c - u)` vanishes; subcritical, transcritical, and flow-reversal interfaces leave this branch | skipped-branch | One-way breakout interface condition (model-level) | `probe_c5_flow_reversal_backwater_counterexample` (standalone L1 model probe; compiled-engine L2 pending) |
| Characteristic speeds `u ± c` taken as given interface data (`c = sqrt(g h)` evaluation, dry interface `c = 0` NOT modelled) | abstract-input | Interface Froude-number evaluation (model-level) | `probe_ow_froude_threshold_sweep` (standalone L1 model probe; compiled-engine L2 pending) |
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

/-- Validity bundle for a supercritical (zero-backwater) interface outflow face:
positive celerity `c > 0`, outward velocity with Froude number `u / c ≥ 1` (`c ≤ u`), and a
non-negative coupling scale `κ`. -/
structure SupercriticalOutflow (κ u c : ℝ) : Prop where
  hCelerityPos : 0 < c
  hFroude : c ≤ u
  hKappaNonneg : 0 ≤ κ

end FloodLeanSubdomainInterface.OneWaySubdomainMonotonicity
