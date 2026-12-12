module

public import FloodLeanSubgridHtabBias.Proof.Filter
public import FloodLeanSubgridHtabBias.Witness.Chord

/-! Non-vacuity witness for `Filter` (`T4`), a finer-table comparison, and the negative control for
the refuted first-revision statement. All `T4` hypotheses hold **simultaneously** for the reference
curve with the end-knot table, `τ = 1/2`, `sa = 1`. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

theorem wT_ruleE : RuleE wV wT 1 (1 / 2) := by
  intro x
  rw [wV_eq]
  unfold wT
  by_cases h0 : x - 1 / 2 ≤ 0
  · rw [tabV_cons_cons_le h0]
    positivity
  rw [not_le] at h0
  have hx0 : 0 ≤ x := by linarith
  rw [max_eq_right hx0]
  by_cases h3 : x - 1 / 2 ≤ 3
  · rw [tabV_cons_cons_mid h0 h3]
    unfold chord
    by_cases h1 : x ≤ 1
    · rw [max_eq_left (by linarith : x - 1 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0)]
      linarith
    rw [not_le] at h1
    rw [max_eq_right (by linarith : 0 ≤ x - 1)]
    by_cases h2 : x ≤ 3
    · rw [max_eq_left (by linarith : x - 3 ≤ 0)]
      linarith
    · rw [not_le] at h2
      rw [max_eq_right (by linarith : 0 ≤ x - 3)]
      linarith
  · rw [not_le] at h3
    rw [tabV_cons_cons_gt h0 h3, tabV_single_gt h3, max_eq_right (by linarith : 0 ≤ x - 1),
      max_eq_right (by linarith : 0 ≤ x - 3)]
    linarith

theorem wT_slopes : ChordSlopesLe wT 1 := by
  intro i hi
  have : i = 0 := by
    simp [wT] at hi
    omega
  subst this
  show ((2 : ℝ) - 0) / (3 - 0) ≤ 1
  norm_num

theorem wT_filterBiasValid : FilterBiasValid wV wT 1 (1 / 2) :=
  ⟨wT_chordDominanceValid, by norm_num, zero_le_one, wT_ruleE, wT_slopes⟩

/-- W-T4 All filter-bias hypotheses hold at once and the conclusion is non-trivial: the bias at
`z = 1` is `1/6 > 0`, within `τ · sa = 1/2`. -/
theorem filterBiasValid_witness : ∃ (V : ℝ → ℝ) (T : List (ℝ × ℝ)) (sa τ : ℝ),
    FilterBiasValid V T sa τ ∧ 0 < tabV T sa 1 - V 1 ∧ tabV T sa 1 - V 1 ≤ τ * sa := by
  refine ⟨wV, wT, 1, 1 / 2, wT_filterBiasValid, ?_, ?_⟩
  · rw [wT_at_one, wV_one]; norm_num
  · rw [wT_at_one, wV_one]; norm_num

/-- Keeping one interior knot strictly reduces the bias at `z = 1`. -/
theorem finer_table_smaller_bias :
    tabV [(0, 0), (1, 1 / 2), (3, 2)] 1 1 - wV 1 < tabV wT 1 1 - wV 1 := by
  rw [wT_at_one, wV_one, tabV_cons_cons_mid (by norm_num) (by norm_num)]
  unfold chord
  norm_num

/-- Negative control for the first-revision `T4`: with a convex `V` that does **not** vanish at the
first knot, `RuleE`, `0 ≤ τ`, `0 ≤ sa` and chord slopes `≤ sa` all hold yet the bias is `10⁴`
times `τ · sa`. -/
theorem v1_filter_bound_false : ∃ (V : ℝ → ℝ) (T : List (ℝ × ℝ)) (sa τ x : ℝ),
    ConvexOn ℝ univ V ∧ OnCurve V T ∧ 0 ≤ τ ∧ 0 ≤ sa ∧ RuleE V T sa τ ∧ ChordSlopesLe T sa ∧
      x ∈ Icc (0 : ℝ) (1 / 100) ∧ τ * sa < tabV T sa x - V x := by
  set V : ℝ → ℝ := fun x => max (100 - 20000 * x) (20000 * (x - 1 / 200)) with hV
  have hconv : ConvexOn ℝ univ V := by
    have h1 : ConvexOn ℝ univ fun x : ℝ => 100 - 20000 * x :=
      (convexOn_const (100 : ℝ) convex_univ).sub
        (((LinearMap.mulLeft ℝ (20000 : ℝ)).concaveOn convex_univ))
    have h2 : ConvexOn ℝ univ fun x : ℝ => 20000 * (x - 1 / 200) :=
      (((LinearMap.mulLeft ℝ (20000 : ℝ)).convexOn convex_univ).sub
        (concaveOn_const (100 : ℝ) convex_univ)).congr fun x _ => by
          simp only [Pi.sub_apply, LinearMap.mulLeft_apply]; ring
    exact h1.sup h2
  have hV0 : V 0 = 100 := by simp [hV]; norm_num
  have hV1 : V (1 / 100) = 100 := by simp [hV]; norm_num
  refine ⟨V, [(0, 100), (1 / 100, 100)], 1, 1 / 100, 1 / 200, hconv, ⟨by simp, ?_⟩,
    by norm_num, zero_le_one, ?_, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hV0.symm
    · exact hV1.symm
  · intro x
    have hA : 100 - 20000 * x ≤ V x := le_max_left _ _
    have hB : 20000 * (x - 1 / 200) ≤ V x := le_max_right _ _
    by_cases h0 : x - 1 / 100 ≤ 0
    · rw [tabV_cons_cons_le h0]
      linarith
    rw [not_le] at h0
    by_cases h1 : x - 1 / 100 ≤ 1 / 100
    · rw [tabV_cons_cons_mid h0 h1]
      unfold chord
      linarith
    · rw [not_le] at h1
      rw [tabV_cons_cons_gt h0 h1, tabV_single_gt h1]
      linarith
  · intro i hi
    have : i = 0 := by
      simp at hi
      omega
    subst this
    show ((100 : ℝ) - 100) / (1 / 100 - 0) ≤ 1
    norm_num
  · rw [tabV_cons_cons_mid (by norm_num) (by norm_num)]
    have : V (1 / 200) = 0 := by simp [hV]; norm_num
    rw [this]
    unfold chord
    norm_num

end FloodLeanSubgridHtabBias
