module

public import FloodLeanSubgridHtabBias.Spec.Storage

/-!
Proof plan — D05-T1 / D05-T2 (`storage_convexOn`, `storage_mono_lipschitz`,
`storage_eq_zero_of_ae_le`, `storage_additive_equal_wse`)
Strategy: with a measurable bounded bed and a finite measure, `ω ↦ max 0 (z - b ω)` is a bounded
measurable (hence integrable) function of `ω` for every `z`; the pointwise inequalities
`(a x + c y - b)⁺ ≤ a (x - b)⁺ + c (y - b)⁺` (`a + c = 1`), `0 ≤ (z₂ - b)⁺ - (z₁ - b)⁺ ≤ z₂ - z₁` and
the a.e. vanishing for `z ≤ b` integrate to convexity, monotonicity, the area-Lipschitz bound and
zero-below-bed; additivity at equal `z` is `integral_iUnion_fintype` on the partition.
Lemmas: `integrable_storage_integrand` (proved) · `storage_convexOn` (proved) ·
  `storage_mono_lipschitz` (proved) · `storage_eq_zero_of_ae_le` (proved) ·
  `storage_additive_equal_wse` (proved)
Paired model-level (L1) magnitude/boundary probes: `probe_storage_pixel_additivity`,
  `probe_dry_branch_guard`
first_unjustified_step: that the preprocessor's volume tables are exact values of this raster
integral `V(z) = ∫ (z - b)⁺ dμ` (abstract input `(Ω, μ, b)`, ledger row 1): the theorems are
unconditional given `BedValid`, but their *applicability* to a real terrain is not kernel-checked
and the static LiDAR-vs-table probe is blocked.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

/-- Helper: for a finite measure and a measurable bounded bed the storage integrand is
integrable for every `z`. -/
theorem integrable_storage_integrand {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (b : Ω → ℝ) (h : BedValid b) (z : ℝ) :
    Integrable (fun ω => max 0 (z - b ω)) μ := by
  obtain ⟨B, hB⟩ := h.bounded
  refine Integrable.of_bound ?_ (|z| + B) (Filter.Eventually.of_forall fun ω => ?_)
  · exact (measurable_const.max (measurable_const.sub h.measurable)).aestronglyMeasurable
  · have hb := hB ω
    have h1 : -B ≤ b ω := by linarith [neg_abs_le (b ω)]
    have h2 : b ω ≤ B := le_trans (le_abs_self _) hb
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    refine max_le (by linarith [abs_nonneg z, abs_nonneg (b ω)]) ?_
    linarith [le_abs_self z, abs_nonneg z]

/-- T1a (convexity). -/
theorem storage_convexOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (b : Ω → ℝ) (h : BedValid b) : ConvexOn ℝ univ (storage μ b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c ha hc hac
  have hx := integrable_storage_integrand μ b h x
  have hy := integrable_storage_integrand μ b h y
  have hxy := integrable_storage_integrand μ b h (a • x + c • y)
  simp only [storage, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hx.const_mul a) (hy.const_mul c)]
  refine integral_mono (by simpa [smul_eq_mul] using hxy) ((hx.const_mul a).add (hy.const_mul c))
    fun ω => ?_
  have h1 := le_max_right 0 (x - b ω)
  have h2 := le_max_right 0 (y - b ω)
  have h3 : 0 ≤ max 0 (x - b ω) := le_max_left _ _
  have h4 : 0 ≤ max 0 (y - b ω) := le_max_left _ _
  have hb : b ω = a * b ω + c * b ω := by rw [← add_mul, hac, one_mul]
  have e1 := mul_le_mul_of_nonneg_left h1 ha
  have e2 := mul_le_mul_of_nonneg_left h2 hc
  have e3 := mul_nonneg ha h3
  have e4 := mul_nonneg hc h4
  show max 0 (a * x + c * y - b ω) ≤ a * max 0 (x - b ω) + c * max 0 (y - b ω)
  exact max_le (by linarith) (by nlinarith)

/-- T1b (monotone and `A_surf`-Lipschitz, with `A_surf = μ.real univ`). -/
theorem storage_mono_lipschitz {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (b : Ω → ℝ) (h : BedValid b) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    0 ≤ storage μ b z₂ - storage μ b z₁ ∧
      storage μ b z₂ - storage μ b z₁ ≤ μ.real univ * (z₂ - z₁) := by
  have h1 := integrable_storage_integrand μ b h z₁
  have h2 := integrable_storage_integrand μ b h z₂
  have hsub : storage μ b z₂ - storage μ b z₁
      = ∫ ω, (max 0 (z₂ - b ω) - max 0 (z₁ - b ω)) ∂μ := by
    simp only [storage]
    rw [integral_sub h2 h1]
  rw [hsub]
  constructor
  · refine integral_nonneg fun ω => ?_
    have : max 0 (z₁ - b ω) ≤ max 0 (z₂ - b ω) := max_le_max le_rfl (by linarith)
    simp only [Pi.zero_apply]
    linarith
  · have hc : ∫ _ : Ω, (z₂ - z₁) ∂μ = μ.real univ * (z₂ - z₁) := by
      rw [integral_const, smul_eq_mul]
    rw [← hc]
    refine integral_mono (h2.sub h1) (integrable_const _) fun ω => ?_
    show max 0 (z₂ - b ω) - max 0 (z₁ - b ω) ≤ z₂ - z₁
    rcases le_total 0 (z₂ - b ω) with ha | ha <;> rcases le_total 0 (z₁ - b ω) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; linarith
    · rw [max_eq_right ha, max_eq_left hb]; linarith
    · rw [max_eq_left ha, max_eq_right hb]; linarith
    · rw [max_eq_left ha, max_eq_left hb]; linarith

/-- T1c (zero below the bed, a.e. form; no finiteness or integrability needed). -/
theorem storage_eq_zero_of_ae_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (b : Ω → ℝ)
    {z : ℝ} (h : ∀ᵐ ω ∂μ, z ≤ b ω) : storage μ b z = 0 := by
  unfold storage
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with ω hω
  simp only [Pi.zero_apply]
  exact max_eq_left (by linarith)

/-- T2 (finite-partition additivity at equal `z`). -/
theorem storage_additive_equal_wse {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (b : Ω → ℝ) (z : ℝ) (Ωi : ι → Set Ω) (hP : PartitionValid Ωi)
    (hint : Integrable (fun ω => max 0 (z - b ω)) μ) :
    storage μ b z = ∑ i, storage (μ.restrict (Ωi i)) b z := by
  unfold storage
  have := integral_iUnion_fintype (μ := μ) (f := fun ω => max 0 (z - b ω)) hP.measurableSet
    hP.pairwiseDisjoint (fun i => hint.integrableOn)
  rw [hP.cover, setIntegral_univ] at this
  exact this

end FloodLeanSubgridHtabBias
