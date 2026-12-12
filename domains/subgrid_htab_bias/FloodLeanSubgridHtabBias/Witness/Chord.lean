module

public import FloodLeanSubgridHtabBias.Proof.Chord
public import FloodLeanSubgridHtabBias.Witness.Convexity

/-! Non-vacuity witnesses for `Chord` (`T3`, `T5`) and the negative controls for the two
corresponding refuted first-revision statements. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

/-- The reference table keeping only the end knots of `wV` (interior knots dropped). -/
def wT : List (ℝ × ℝ) := [(0, 0), (3, 2)]

theorem wV_convex : ConvexOn ℝ univ wV := by
  have := isFiniteMeasure_pixelMeasure 4 (1 / 4)
  exact storage_convexOn _ _ wBed_bedValid

theorem wV_zero : wV 0 = 0 := by rw [wV_eq]; norm_num

theorem wV_three : wV 3 = 2 := by rw [wV_eq]; norm_num

theorem wV_one : wV 1 = 1 / 2 := by rw [wV_eq]; norm_num

theorem wT_chordDominanceValid : ChordDominanceValid wV wT := by
  refine ⟨wV_convex, List.cons_ne_nil _ _, ⟨by simp [wT], ?_⟩, wV_zero⟩
  intro p hp
  simp only [wT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact wV_zero.symm
  · exact wV_three.symm

theorem wT_at_one : tabV wT 1 1 = 2 / 3 := by
  unfold wT
  rw [tabV_cons_cons_mid (by norm_num) (by norm_num)]
  unfold chord
  norm_num

/-- W-T3 Chord dominance has a non-trivial instance: the dropped-knot table is strictly above
`V` at `z = 1` (bias `1/6`). -/
theorem chordDominanceValid_witness : ∃ (V : ℝ → ℝ) (T : List (ℝ × ℝ)),
    ChordDominanceValid V T ∧ V 1 < tabV T 1 1 := by
  refine ⟨wV, wT, wT_chordDominanceValid, ?_⟩
  rw [wV_one, wT_at_one]
  norm_num

/-- W-T5 The sharp interpolation bound is attained: `V = (x - 1/2)⁺` on `[0, 1]` has secants in
`[0, 1]` and `chord - V = 1/4 = (b - a)(m_hi - m_lo)/4` at `x = 1/2`. -/
theorem chordErrorValid_witness : ∃ (V : ℝ → ℝ) (a b m_lo m_hi : ℝ),
    ChordErrorValid V a b m_lo m_hi ∧
      chord a (V a) b (V b) (1 / 2) - V (1 / 2) = (b - a) * (m_hi - m_lo) / 4 := by
  refine ⟨fun x => max 0 (x - 1 / 2), 0, 1, 0, 1, ⟨by norm_num, ?_, ?_⟩, ?_⟩
  · exact (convexOn_const (0 : ℝ) (convex_Icc _ _)).sup
      ((convexOn_id (convex_Icc (0 : ℝ) 1)).sub (concaveOn_const (1 / 2 : ℝ) (convex_Icc _ _)))
  · intro u _ v _ huv
    have hvu : 0 < v - u := sub_pos.2 huv
    have hmono : max 0 (u - 1 / 2) ≤ max 0 (v - 1 / 2) := max_le_max le_rfl (by linarith)
    have hlip : max 0 (v - 1 / 2) - max 0 (u - 1 / 2) ≤ v - u := by
      have h1 : max 0 (v - 1 / 2) ≤ max 0 (u - 1 / 2) + (v - u) :=
        max_le (by linarith [le_max_left (0 : ℝ) (u - 1 / 2)])
          (by linarith [le_max_right (0 : ℝ) (u - 1 / 2)])
      linarith
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hvu]
      simp only [zero_mul]
      linarith
    · rw [div_le_iff₀ hvu, one_mul]
      exact hlip
  · unfold chord
    norm_num

/-- Negative control for the first-revision `T3`: without `V z_first = 0` chord dominance is
false (`V ≡ 1`). -/
theorem v1_chord_dominates_false : ∃ (V : ℝ → ℝ) (T : List (ℝ × ℝ)) (sa x : ℝ),
    ConvexOn ℝ univ V ∧ OnCurve V T ∧ x ∈ Icc (0 : ℝ) 1 ∧ tabV T sa x < V x := by
  refine ⟨fun _ => 1, [(0, 1), (1, 1)], 0, 0, convexOn_const 1 convex_univ, ⟨by simp, ?_⟩,
    ⟨le_rfl, zero_le_one⟩, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · rw [tabV_cons_cons_le le_rfl]
    exact one_pos

/-- Negative control for the first-revision `T5`: without convexity the lower bound
`0 ≤ chord - V` is false (`V = -x²` on `[0, 1]`, secants in `[-2, 0]`). -/
theorem v1_chord_error_false : ∃ (V : ℝ → ℝ),
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v →
      (-2 : ℝ) ≤ (V v - V u) / (v - u) ∧ (V v - V u) / (v - u) ≤ 0) ∧
    chord 0 (V 0) 1 (V 1) (1 / 2) - V (1 / 2) < 0 := by
  refine ⟨fun x => -x ^ 2, fun u hu v hv huv => ?_, ?_⟩
  · have hvu : v - u ≠ 0 := (sub_pos.2 huv).ne'
    have : (-v ^ 2 - -u ^ 2) / (v - u) = -(u + v) := by
      rw [div_eq_iff hvu]; ring
    rw [this]
    exact ⟨by linarith [hu.2, hv.2], by linarith [hu.1, hv.1]⟩
  · unfold chord
    norm_num

end FloodLeanSubgridHtabBias
