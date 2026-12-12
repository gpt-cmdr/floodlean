module

public import FloodLeanSubgridHtabBias.Proof.GradZ
public import FloodLeanSubgridHtabBias.Proof.Budget

/-! Non-vacuity witness for `GradZ` (`T7`). `T7ʷ` (`gradz_not_signed`) is itself an exact
two-pixel instance. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

/-- W-T7 The `∇z` bundle is inhabited with a strictly positive, non-tight term:
`|term| = 1/2 < 1 = ∫ |z - z̄|`. -/
theorem gradzValid_witness : ∃ (b z : Fin 2 → ℝ) (zbar : ℝ),
    GradzValid (pixelMeasure 2 (1 / 2)) b z zbar ∧
      |gradzTerm (pixelMeasure 2 (1 / 2)) b z zbar| = 1 / 2 ∧
      ∫ ω, |z ω - zbar| ∂(pixelMeasure 2 (1 / 2)) = 1 := by
  refine ⟨![0, 3], ![1 / 2, 5 / 2], 3 / 2,
    ⟨integrable_pixelMeasure _ _ _, integrable_pixelMeasure _ _ _,
      integrable_pixelMeasure _ _ _⟩, ?_, ?_⟩
  · have : gradzTerm (pixelMeasure 2 (1 / 2)) ![0, 3] ![1 / 2, 5 / 2] (3 / 2) = 1 / 2 := by
      simp only [gradzTerm, storage, integral_pixelMeasure, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [this]
    norm_num
  · rw [integral_pixelMeasure, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [abs_of_nonpos, abs_of_nonneg]

end FloodLeanSubgridHtabBias
