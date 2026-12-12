module

public import FloodLeanSubgridHtabBias.Spec.Storage

/-!
Proof plan — D05-T7 `gradz_lipschitz_bound` and D05-T7ʷ `gradz_not_signed`
Strategy (T7): `(·)⁺` is `1`-Lipschitz, so pointwise
`|(z̄ - b)⁺ - (z - b)⁺| ≤ |z - z̄|`; integrate and use `|∫ f| ≤ ∫ |f|`. Strategy (T7ʷ): exact
two-pixel instance with beds `(0, 3)` / `(3, 0)` and WSE `(1/2, 5/2)`; evaluate both integrals as
finite sums over `pixelMeasure 2 (1/2)`.
Lemmas: `integral_pixelMeasure` (proved) · `gradz_lipschitz_bound` (proved) ·
  `gradz_not_signed` (proved)
Paired model-level (L1) probes: `probe_gradz_sign_witness`, `probe_gradz_lipschitz_bound`
first_unjustified_step: the single cell WSE `z̄` and the pixel WSE field `z` are abstract inputs;
no statement here says how a solver chooses `z̄` or how `z` relates to a hydrodynamic solution.
`T7` is a two-sided magnitude bound; `T7ʷ` shows that **no sign theorem** for `∇z` (hence none for
the total error) is available.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace FloodLeanSubgridHtabBias

theorem isFiniteMeasure_pixelMeasure (n : ℕ) (a : ℝ≥0) : IsFiniteMeasure (pixelMeasure n a) := by
  unfold pixelMeasure
  infer_instance

/-- Integrals against equal-area pixels are area-weighted finite sums. -/
theorem integral_pixelMeasure (n : ℕ) (a : ℝ≥0) (f : Fin n → ℝ) :
    ∫ ω, f ω ∂(pixelMeasure n a) = (a : ℝ) * ∑ i, f i := by
  unfold pixelMeasure
  rw [integral_smul_nnreal_measure, integral_count, NNReal.smul_def, smul_eq_mul]

theorem integrable_pixelMeasure (n : ℕ) (a : ℝ≥0) (f : Fin n → ℝ) :
    Integrable f (pixelMeasure n a) := by
  have := isFiniteMeasure_pixelMeasure n a
  exact Integrable.of_finite

/-- T7 Two-sided magnitude bound for the single-WSE-per-cell (`∇z`) error:
`|V(z̄) - ∫ (z - b)⁺ dμ| ≤ ∫ |z - z̄| dμ`. -/
theorem gradz_lipschitz_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (b z : Ω → ℝ)
    (zbar : ℝ) (h : GradzValid μ b z zbar) :
    |storage μ b zbar - ∫ ω, max 0 (z ω - b ω) ∂μ| ≤ ∫ ω, |z ω - zbar| ∂μ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsub : storage μ b zbar - ∫ ω, max 0 (z ω - b ω) ∂μ
      = ∫ ω, (max 0 (zbar - b ω) - max 0 (z ω - b ω)) ∂μ := by
    unfold storage
    rw [integral_sub h1 h2]
  rw [hsub]
  refine abs_integral_le_integral_abs.trans (integral_mono (h1.sub h2).abs h3 fun ω => ?_)
  show |max 0 (zbar - b ω) - max 0 (z ω - b ω)| ≤ |z ω - zbar|
  rw [max_comm 0 (zbar - b ω), max_comm 0 (z ω - b ω), abs_sub_comm (z ω) zbar]
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  congr 1
  ring

/-- T7ʷ The `∇z` term has no sign: a two-pixel instance (equal weights `1/2`, coarse WSE equal to
the mean pixel WSE) gives `+1/2` for one bed and `-1/2` for the swapped bed. -/
theorem gradz_not_signed :
    ∃ (b₁ b₂ z : Fin 2 → ℝ) (zbar : ℝ),
      GradzValid (pixelMeasure 2 (1 / 2)) b₁ z zbar ∧
      GradzValid (pixelMeasure 2 (1 / 2)) b₂ z zbar ∧
      zbar = (z 0 + z 1) / 2 ∧
      gradzTerm (pixelMeasure 2 (1 / 2)) b₁ z zbar = 1 / 2 ∧
      gradzTerm (pixelMeasure 2 (1 / 2)) b₂ z zbar = -(1 / 2) := by
  refine ⟨![0, 3], ![3, 0], ![1 / 2, 5 / 2], 3 / 2, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 6 exact integrable_pixelMeasure _ _ _
  · simp [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp only [gradzTerm, storage, integral_pixelMeasure, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [gradzTerm, storage, integral_pixelMeasure, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end FloodLeanSubgridHtabBias
