module

public import FloodLeanSubgridHtabBias.Spec.Storage

/-! Frozen challenge statements for `Convexity`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

/-- T1a Subgrid storage `V(z) = ∫ (z - b)⁺ dμ` over a finite terrain measure with measurable
bounded bed is convex on `ℝ`. -/
theorem storage_convexOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (b : Ω → ℝ) (h : BedValid b) : ConvexOn ℝ univ (storage μ b) := sorry

/-- T1b Storage is non-decreasing and Lipschitz with constant the cell surface area
`A_surf = μ.real univ`: `0 ≤ V z₂ - V z₁ ≤ A_surf (z₂ - z₁)` for `z₁ ≤ z₂`. -/
theorem storage_mono_lipschitz {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (b : Ω → ℝ) (h : BedValid b) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    0 ≤ storage μ b z₂ - storage μ b z₁ ∧
      storage μ b z₂ - storage μ b z₁ ≤ μ.real univ * (z₂ - z₁) := sorry

/-- T1c Storage vanishes when the water surface is at or below the bed almost everywhere. -/
theorem storage_eq_zero_of_ae_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (b : Ω → ℝ)
    {z : ℝ} (h : ∀ᵐ ω ∂μ, z ≤ b ω) : storage μ b z = 0 := sorry

/-- T2 Finite-partition additivity at equal water-surface elevation: the parent cell storage is the
sum of the child storages over a finite measurable pairwise-disjoint partition. -/
theorem storage_additive_equal_wse {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (b : Ω → ℝ) (z : ℝ) (Ωi : ι → Set Ω) (hP : PartitionValid Ωi)
    (hint : Integrable (fun ω => max 0 (z - b ω)) μ) :
    storage μ b z = ∑ i, storage (μ.restrict (Ωi i)) b z := sorry

end FloodLeanSubgridHtabBias
