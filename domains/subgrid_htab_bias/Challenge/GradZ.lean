module

public import FloodLeanSubgridHtabBias.Spec.Storage

/-! Frozen challenge statements for `GradZ`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

/-- T7 Two-sided magnitude bound for the single-WSE-per-cell (`∇z`) error:
`|V(z̄) - ∫ (z - b)⁺ dμ| ≤ ∫ |z - z̄| dμ`. -/
theorem gradz_lipschitz_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (b z : Ω → ℝ)
    (zbar : ℝ) (h : GradzValid μ b z zbar) :
    |storage μ b zbar - ∫ ω, max 0 (z ω - b ω) ∂μ| ≤ ∫ ω, |z ω - zbar| ∂μ := sorry

/-- T7ʷ The `∇z` term has no sign: a two-pixel instance (equal weights `1/2`, coarse WSE equal to
the mean pixel WSE) gives `+1/2` for one bed and `-1/2` for the swapped bed. -/
theorem gradz_not_signed :
    ∃ (b₁ b₂ z : Fin 2 → ℝ) (zbar : ℝ),
      GradzValid (pixelMeasure 2 (1 / 2)) b₁ z zbar ∧
      GradzValid (pixelMeasure 2 (1 / 2)) b₂ z zbar ∧
      zbar = (z 0 + z 1) / 2 ∧
      gradzTerm (pixelMeasure 2 (1 / 2)) b₁ z zbar = 1 / 2 ∧
      gradzTerm (pixelMeasure 2 (1 / 2)) b₂ z zbar = -(1 / 2) := sorry

end FloodLeanSubgridHtabBias
