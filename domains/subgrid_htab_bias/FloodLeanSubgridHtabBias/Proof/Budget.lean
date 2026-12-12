module

public import FloodLeanSubgridHtabBias.Spec.Budget
public import FloodLeanSubgridHtabBias.Proof.Convexity
public import FloodLeanSubgridHtabBias.Proof.Filter
public import FloodLeanSubgridHtabBias.Proof.Quantisation
public import FloodLeanSubgridHtabBias.Proof.GradZ

/-!
Proof plan — D05-T8 `storage_error_budget`, `storage_error_budget_wired`,
`storage_error_not_signed`
Strategy: `E = I + F + Q + G` is a telescoping identity; add the per-term bounds. In the wired form
`T4` gives `0 ≤ V̂_τ - V ≤ τ sa`, `T6` gives `|V̂_f32 - V̂_τ| ≤ δV + M δz`, `T7` gives `|G| ≤ ∫|z - z̄|`.
The sign statement evaluates two pixel instances whose storage curves coincide (beds `(0,3)` and
`(3,0)`) with the exact table `[(0,0), (3,3/2)]`, so every table term vanishes and `E = G = ±1/2`.
Lemmas: `twoPixel_storage` (proved) · `twoPixel_table_valid` (proved) · `storage_error_budget`
  (proved) · `storage_error_budget_wired` (proved) · `storage_error_not_signed` (proved)
Paired model-level (L1) probes: `probe_budget_telescoping`, `probe_gradz_sign_witness`
first_unjustified_step: the budget is conditional on the per-term hypotheses (table knots on the
exact storage curve, `RuleE`, parameterised `δz`/`δV`, abstract `z̄`); dynamic (time-stepping,
wet/dry) refinement error is outside the budget, and no sign for `E` exists
(`storage_error_not_signed`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

/-- T8 Exact telescoping storage error budget with per-term bounds (conditional on the term bounds
delivered by `T3`–`T7`): `E = I + F + Q + G` and
`-(δV + M δz) - Gb ≤ E ≤ Ib + τ sa + (δV + M δz) + Gb`. There is no sign statement for `E`. -/
theorem storage_error_budget (S : StageValues) {τ sa δz δV M Ib Gb : ℝ}
    (h : BudgetValid S τ sa δz δV M Ib Gb) :
    S.E = S.I + S.F + S.Q + S.G ∧
      -(δV + M * δz) - Gb ≤ S.E ∧
      S.E ≤ Ib + τ * sa + (δV + M * δz) + Gb := by
  obtain ⟨hI0, hI, hF0, hF, hQ, hG⟩ := h
  have hQ' := abs_le.1 hQ
  have hG' := abs_le.1 hG
  have he : S.E = S.I + S.F + S.Q + S.G := by
    unfold StageValues.E StageValues.I StageValues.F StageValues.Q StageValues.G
    ring
  refine ⟨he, ?_, ?_⟩
  · rw [he]; linarith
  · rw [he]; linarith

/-- T8-wired The budget on concrete objects, discharging the filter, quantisation and `∇z` terms
from `T4`, `T6` and `T7` (interpolation and filter terms merged against exact storage). -/
theorem storage_error_budget_wired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b z : Ω → ℝ}
    {zbar : ℝ} {Tτ Tf : List (ℝ × ℝ)} {sa τ δz δV M : ℝ}
    (h : BudgetWiredValid μ b z zbar Tτ Tf sa τ δz δV M) :
    tabV Tf sa zbar - ∫ ω, max 0 (z ω - b ω) ∂μ =
        (tabV Tτ sa zbar - storage μ b zbar) + (tabV Tf sa zbar - tabV Tτ sa zbar) +
          gradzTerm μ b z zbar ∧
      -(δV + M * δz) - ∫ ω, |z ω - zbar| ∂μ ≤
        tabV Tf sa zbar - ∫ ω, max 0 (z ω - b ω) ∂μ ∧
      tabV Tf sa zbar - ∫ ω, max 0 (z ω - b ω) ∂μ ≤
        τ * sa + (δV + M * δz) + ∫ ω, |z ω - zbar| ∂μ := by
  obtain ⟨_, _, hfil, hz1, hpert, hz2, hgr⟩ := h
  have h4 := filter_bias_le_tau_area hfil hz1
  have h6 := abs_le.1 (f32_perturbation_bound hpert sa hz2)
  have h7 := abs_le.1 (gradz_lipschitz_bound μ b z zbar hgr)
  have he : tabV Tf sa zbar - ∫ ω, max 0 (z ω - b ω) ∂μ =
      (tabV Tτ sa zbar - storage μ b zbar) + (tabV Tf sa zbar - tabV Tτ sa zbar) +
        gradzTerm μ b z zbar := by
    unfold gradzTerm
    ring
  have hG : gradzTerm μ b z zbar = storage μ b zbar - ∫ ω, max 0 (z ω - b ω) ∂μ := rfl
  rw [← hG] at h7
  refine ⟨he, ?_, ?_⟩
  · rw [he]; linarith [h4.1, h4.2, h6.1, h6.2, h7.1, h7.2]
  · rw [he]; linarith [h4.1, h4.2, h6.1, h6.2, h7.1, h7.2]

/-- The storage curve of a two-pixel cell with area `1/2` each. -/
theorem twoPixel_storage (b : Fin 2 → ℝ) (x : ℝ) :
    storage (pixelMeasure 2 (1 / 2)) b x = (max 0 (x - b 0) + max 0 (x - b 1)) / 2 := by
  unfold storage
  rw [integral_pixelMeasure, Fin.sum_univ_two]
  push_cast
  ring

theorem twoPixel_bedValid (b : Fin 2 → ℝ) : BedValid b :=
  ⟨measurable_of_finite _, ⟨|b 0| + |b 1|, fun i => by
    fin_cases i
    · show |b 0| ≤ |b 0| + |b 1|
      linarith [abs_nonneg (b 1)]
    · show |b 1| ≤ |b 0| + |b 1|
      linarith [abs_nonneg (b 0)]⟩⟩

/-- The exact table `[(0,0), (3,3/2)]` of the two-pixel curve with beds `0` and `3`, with
surface area `sa = 1` and `τ = 0`: all `T4` hypotheses hold. -/
theorem twoPixel_table_valid {V : ℝ → ℝ} (hV : ∀ x, V x = (max 0 x + max 0 (x - 3)) / 2)
    (hconv : ConvexOn ℝ univ V) :
    FilterBiasValid V [(0, 0), (3, 3 / 2)] 1 0 := by
  have hne : ([(0, 0), (3, 3 / 2)] : List (ℝ × ℝ)) ≠ [] := List.cons_ne_nil _ _
  refine ⟨⟨hconv, hne, ⟨?_, ?_⟩, ?_⟩, le_rfl, zero_le_one, ?_, ?_⟩
  · simp
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [hV]
    · rw [hV]
      norm_num
  · show V 0 = 0
    rw [hV]
    norm_num
  · intro x
    rw [sub_zero, hV]
    by_cases h0 : x ≤ 0
    · rw [tabV_cons_cons_le h0]
      positivity
    · rw [not_le] at h0
      by_cases h3 : x ≤ 3
      · rw [tabV_cons_cons_mid h0 h3, max_eq_right h0.le, max_eq_left (by linarith)]
        unfold chord
        linarith
      · rw [not_le] at h3
        rw [tabV_cons_cons_gt h0 h3, tabV_single_gt h3, max_eq_right h0.le,
          max_eq_right (by linarith)]
        linarith
  · intro i hi
    have : i = 0 := by
      simp at hi
      omega
    subst this
    show ((3 / 2 : ℝ) - 0) / (3 - 0) ≤ 1
    norm_num

/-- T8-sign The total storage error has no sign: two instances satisfying every hypothesis of the
wired budget have `E = +1/2` and `E = -1/2`. -/
theorem storage_error_not_signed :
    ∃ (T : List (ℝ × ℝ)) (sa τ δz δV M zbar : ℝ) (b₁ b₂ z : Fin 2 → ℝ),
      BudgetWiredValid (pixelMeasure 2 (1 / 2)) b₁ z zbar T T sa τ δz δV M ∧
      BudgetWiredValid (pixelMeasure 2 (1 / 2)) b₂ z zbar T T sa τ δz δV M ∧
      tabV T sa zbar - ∫ ω, max 0 (z ω - b₁ ω) ∂(pixelMeasure 2 (1 / 2)) = 1 / 2 ∧
      tabV T sa zbar - ∫ ω, max 0 (z ω - b₂ ω) ∂(pixelMeasure 2 (1 / 2)) = -(1 / 2) := by
  have hfin := isFiniteMeasure_pixelMeasure 2 (1 / 2)
  have hvalid : ∀ b : Fin 2 → ℝ,
      (∀ x, storage (pixelMeasure 2 (1 / 2)) b x = (max 0 x + max 0 (x - 3)) / 2) →
      BudgetWiredValid (pixelMeasure 2 (1 / 2)) b ![1 / 2, 5 / 2] (3 / 2)
        [(0, 0), (3, 3 / 2)] [(0, 0), (3, 3 / 2)] 1 0 0 0 (1 / 2) := by
    intro b hV
    have hfil := twoPixel_table_valid hV
      (storage_convexOn (pixelMeasure 2 (1 / 2)) b (twoPixel_bedValid b))
    have hpert : PerturbationValid [(0, 0), (3, 3 / 2)] [(0, 0), (3, 3 / 2)] 0 0 (1 / 2) := by
      refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_, by simp, by simp, rfl, rfl,
        by norm_num, ?_⟩
      · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil) <;> simp
      · intro i hi
        have : i = 0 := by
          simp at hi
          omega
        subst this
        show |((3 / 2 : ℝ) - 0) / (3 - 0)| ≤ 1 / 2
        rw [abs_of_nonneg (by norm_num)]
        norm_num
    refine ⟨hfin, twoPixel_bedValid b, hfil, ?_, hpert, ?_, ?_⟩
    · show (3 / 2 : ℝ) ∈ Icc (0 : ℝ) 3
      constructor <;> norm_num
    · show (3 / 2 : ℝ) ∈ Icc (max (0 : ℝ) 0) (min 3 3)
      rw [max_self, min_self]
      constructor <;> norm_num
    · exact ⟨integrable_pixelMeasure _ _ _, integrable_pixelMeasure _ _ _,
        integrable_pixelMeasure _ _ _⟩
  have hV1 : ∀ x, storage (pixelMeasure 2 (1 / 2)) ![0, 3] x = (max 0 x + max 0 (x - 3)) / 2 := by
    intro x
    rw [twoPixel_storage]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hV2 : ∀ x, storage (pixelMeasure 2 (1 / 2)) ![3, 0] x = (max 0 x + max 0 (x - 3)) / 2 := by
    intro x
    rw [twoPixel_storage]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]
  have hT : tabV [(0, 0), (3, 3 / 2)] 1 (3 / 2) = 3 / 4 := by
    rw [tabV_cons_cons_mid (by norm_num) (by norm_num)]
    unfold chord
    norm_num
  refine ⟨[(0, 0), (3, 3 / 2)], 1, 0, 0, 0, 1 / 2, 3 / 2, ![0, 3], ![3, 0], ![1 / 2, 5 / 2],
    hvalid _ hV1, hvalid _ hV2, ?_, ?_⟩
  · rw [hT, integral_pixelMeasure, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [hT, integral_pixelMeasure, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end FloodLeanSubgridHtabBias
