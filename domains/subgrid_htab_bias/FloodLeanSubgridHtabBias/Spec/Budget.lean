module

public import FloodLeanSubgridHtabBias.Spec.Storage
public import FloodLeanSubgridHtabBias.Spec.Table
public import FloodLeanSubgridHtabBias.Spec.Filter

/-!
# Spec `Budget` — telescoping storage error budget at one reference WSE

Formal specification of the exact telescoping decomposition of the total storage error at one
reference water-surface elevation `z̄`:

`E = V̂_f32(z̄) − ∫ (z − b)⁺ dμ  =  I + F + Q + G` with

* `I = V̂_h(z̄) − V(z̄)` (interpolation of the initial table against exact storage),
* `F = V̂_τ(z̄) − V̂_h(z̄)` (tolerance-filter term),
* `Q = V̂_f32(z̄) − V̂_τ(z̄)` (knot-quantisation term),
* `G = V(z̄) − ∫ (z − b)⁺ dμ` (the `∇z` single-WSE-per-cell term).

`StageValues` carries the five stage values; `BudgetValid` is the bundle of the per-term bounds,
which are the **conclusions** of the chord (`T3`), interpolation (`T5`), filter (`T4`),
perturbation (`T6`) and `∇z` (`T7`) theorems. `BudgetWiredValid` instead collects the
**hypotheses** of `T4`, `T6` and `T7` on concrete objects (`storage`, `tabV`), so that the same
budget can be discharged from those theorems (interpolation and filter terms merged against exact
storage, `RuleE` read against `V`).

Definitions and hypothesis bundles only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `Budget`

| Item | Kind | Source pointer | Paired `L2` boundary probe |
| :--- | :--- | :--- | :--- |
| Five stage values at one reference WSE `z̄` are abstract reals (initial table, filtered table, `float32` table, exact, sloped) | abstract-input | Table pipeline: knot placement → tolerance filter → `float32` storage | `probe_budget_telescoping` |
| Per-term bounds of `BudgetValid` are hypotheses (conditional on `T3`–`T7`) | abstract-input | Theorems `T3`–`T7` of this package | `probe_budget_telescoping` |
| Interpolation term `I` and filter term `F` are bounded separately only in `BudgetValid`; `BudgetWiredValid` bounds the merged `V̂_τ − V` through `RuleE` against exact `V` | abstract-input | Initial knot placement and filter rule are undocumented | `probe_filter_bound_decimation` |
| Single reference WSE per cell; dynamic (time-stepping, wet/dry, Courant) refinement error is **not** part of the budget | skipped-branch | Solver time loop | `probe_gradz_sign_witness` |
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

/-- The five stage values of the storage pipeline at one reference WSE `z̄`. -/
structure StageValues where
  /-- `V(z̄) = ∫ (z̄ − b)⁺ dμ`. -/
  exact : ℝ
  /-- Initial-table value `V̂_h(z̄)`. -/
  base : ℝ
  /-- Tolerance-filtered table value `V̂_τ(z̄)`. -/
  filt : ℝ
  /-- Perturbed (`float32`-stored) filtered table value `V̂_f32(z̄)`. -/
  f32 : ℝ
  /-- Pixel-level storage at the sloped WSE field, `∫ (z − b)⁺ dμ`. -/
  sloped : ℝ

/-- Interpolation term `I = V̂_h − V`. -/
def StageValues.I (S : StageValues) : ℝ := S.base - S.exact

/-- Filter term `F = V̂_τ − V̂_h`. -/
def StageValues.F (S : StageValues) : ℝ := S.filt - S.base

/-- Quantisation term `Q = V̂_f32 − V̂_τ`. -/
def StageValues.Q (S : StageValues) : ℝ := S.f32 - S.filt

/-- The `∇z` term `G = V − ∫ (z − b)⁺ dμ`. -/
def StageValues.G (S : StageValues) : ℝ := S.exact - S.sloped

/-- Total storage error `E = V̂_f32 − ∫ (z − b)⁺ dμ`. -/
def StageValues.E (S : StageValues) : ℝ := S.f32 - S.sloped

/-- Bundle of per-term bounds (the conclusions of `T3`/`T5`, `T4`, `T6`, `T7`). -/
structure BudgetValid (S : StageValues) (τ sa δz δV M Ib Gb : ℝ) : Prop where
  I_nonneg : 0 ≤ S.I
  I_le : S.I ≤ Ib
  F_nonneg : 0 ≤ S.F
  F_le : S.F ≤ τ * sa
  Q_le : |S.Q| ≤ δV + M * δz
  G_le : |S.G| ≤ Gb

/-- Hypotheses of `T4`, `T6` and `T7` on concrete objects: a finite terrain measure with a valid
bed, a filter-bias bundle for the filtered table `Tτ` against exact storage, a perturbation bundle
`Tτ → Tf`, and the `∇z` integrability bundle. -/
structure BudgetWiredValid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (b z : Ω → ℝ)
    (zbar : ℝ) (Tτ Tf : List (ℝ × ℝ)) (sa τ δz δV M : ℝ) : Prop where
  finite : IsFiniteMeasure μ
  bed : BedValid b
  filter : FilterBiasValid (storage μ b) Tτ sa τ
  zbar_mem : zbar ∈ Icc (Tτ.head filter.nonempty).1 (Tτ.getLast filter.nonempty).1
  perturb : PerturbationValid Tτ Tf δz δV M
  zbar_mem_perturb : zbar ∈ Icc (max (Tτ.head perturb.nonempty).1 (Tf.head perturb.nonempty').1)
    (min (Tτ.getLast perturb.nonempty).1 (Tf.getLast perturb.nonempty').1)
  gradz : GradzValid μ b z zbar

end FloodLeanSubgridHtabBias
