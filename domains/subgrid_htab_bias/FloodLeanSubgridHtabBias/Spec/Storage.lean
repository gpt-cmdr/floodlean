module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Tactic

/-!
# Spec `Storage` — subgrid cell storage `V(z) = ∫ (z - b)⁺ dμ`

Formal specification of the subgrid storage (volume–elevation) function of a cell whose terrain is
sampled by a finite measure `μ` (pixel areas) over bed elevations `b : Ω → ℝ`:
`V(z) = ∫ max 0 (z - b ω) dμ(ω)`. Casulli (2009), `10.1002/fld.1896`, describes subgrid
bathymetry of this form; Volp et al. (2013), `10.1002/wrcr.20324`, discuss the face-conveyance side.

Definitions and hypothesis bundles only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `Storage`

| Item | Kind | Source pointer | Paired `L2` boundary probe |
| :--- | :--- | :--- | :--- |
| Terrain / measure `(Ω, μ, b)` (raster sampling method and resolution of the preprocessor) | abstract-input | Subgrid-bathymetry volume curves built by the preprocessor from terrain raster pixels | `probe_storage_pixel_additivity` |
| One reference WSE `z̄` per cell (centroid-WSE choice) in the `∇z` term | abstract-input | Single water-surface elevation per computational cell | `probe_gradz_sign_witness` |
| `Measurable b` and bounded bed (exact reals; no `float32` DEM quantisation) | abstract-input | Raster DEM pixel elevations stored as `float32` | `probe_storage_pixel_additivity` |
| Wet/dry and tiny-area guards (`Laminar Depth`, `Cell Minimum Area Fraction`) are not modelled | skipped-branch | HDF attributes of the solver geometry file | `probe_dry_branch_guard` (model-level; engine `L2` pending, **open freeze blocker**) |
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace FloodLeanSubgridHtabBias

/-- Subgrid storage `V(z) = ∫ max 0 (z - b ω) dμ(ω)` of a cell with terrain measure `μ` and bed
elevation field `b`. -/
def storage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (b : Ω → ℝ) (z : ℝ) : ℝ :=
  ∫ ω, max 0 (z - b ω) ∂μ

/-- Hypothesis bundle for a well-behaved bed: measurable and bounded (so `max 0 (z - b)` is
integrable for a finite measure). -/
structure BedValid {Ω : Type*} [MeasurableSpace Ω] (b : Ω → ℝ) : Prop where
  measurable : Measurable b
  bounded : ∃ B : ℝ, ∀ ω, |b ω| ≤ B

/-- Hypothesis bundle for a finite measurable pairwise-disjoint partition of the cell space. -/
structure PartitionValid {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} (Ωi : ι → Set Ω) : Prop where
  measurableSet : ∀ i, MeasurableSet (Ωi i)
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint Ωi)
  cover : ⋃ i, Ωi i = univ

/-- Hypothesis bundle for the `∇z` bound: the three integrands are integrable
(`z̄` the single cell WSE, `z ω` the pixel-level WSE field). -/
structure GradzValid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (b z : Ω → ℝ) (zbar : ℝ) :
    Prop where
  integrableCoarse : Integrable (fun ω => max 0 (zbar - b ω)) μ
  integrableExact : Integrable (fun ω => max 0 (z ω - b ω)) μ
  integrableOsc : Integrable (fun ω => |z ω - zbar|) μ

/-- The `∇z` term: coarse (single-WSE) storage minus pixel-level storage at the sloped
water surface `z ω`. -/
def gradzTerm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (b z : Ω → ℝ) (zbar : ℝ) : ℝ :=
  storage μ b zbar - ∫ ω, max 0 (z ω - b ω) ∂μ

/-- Equal-area raster pixel measure on `Fin n`: each of the `n` pixels carries area `a`. Used for
the exact finite instances (witnesses and the `∇z` sign-indefiniteness statement). -/
def pixelMeasure (n : ℕ) (a : ℝ≥0) : Measure (Fin n) :=
  a • Measure.count

end FloodLeanSubgridHtabBias
