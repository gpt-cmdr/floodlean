module

public import FloodLeanSubgridHtabBias.Proof.Quantisation
public import FloodLeanSubgridHtabBias.Proof.Chord

/-! Non-vacuity and tightness witness for `Quantisation` (`T6`), plus the negative control for the
refuted first-revision statement. -/

@[expose] public section

noncomputable section

open Set

namespace FloodLeanSubgridHtabBias

/-- Original three-knot table (slope `2/3` on both segments). -/
def qT : List (ℝ × ℝ) := [(0, 0), (3, 2), (6, 4)]

/-- Perturbed table: knot elevations shifted by `δz = 1/100`, non-first volumes by
`δV = 1/100`. -/
def qT' : List (ℝ × ℝ) := [(1 / 100, 0), (3 + 1 / 100, 2 - 1 / 100), (6 + 1 / 100, 4 - 1 / 100)]

theorem qT_perturbationValid : PerturbationValid qT qT' (1 / 100) (1 / 100) (2 / 3) := by
  refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_, ?_, ?_, rfl, rfl, by norm_num, ?_⟩
  · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)) <;>
      norm_num [abs_of_nonneg, abs_of_nonpos]
  · simp [qT]; norm_num
  · simp [qT']; norm_num
  · intro i hi
    have : i = 0 ∨ i = 1 := by
      simp [qT] at hi
      omega
    rcases this with rfl | rfl
    · show |((2 : ℝ) - 0) / (3 - 0)| ≤ 2 / 3
      rw [abs_of_nonneg (by norm_num)]
      norm_num
    · show |((4 : ℝ) - 2) / (6 - 3)| ≤ 2 / 3
      rw [abs_of_nonneg (by norm_num)]
      norm_num

/-- W-T6 The perturbation bundle is inhabited and the bound `δV + M δz` is **attained**
(tight) at `x = 3 + δz`. -/
theorem perturbationValid_witness : ∃ (T T' : List (ℝ × ℝ)) (δz δV M : ℝ),
    PerturbationValid T T' δz δV M ∧
      |tabV T' 1 (3 + 1 / 100) - tabV T 1 (3 + 1 / 100)| = δV + M * δz ∧ 0 < δV + M * δz := by
  refine ⟨qT, qT', 1 / 100, 1 / 100, 2 / 3, qT_perturbationValid, ?_, by norm_num⟩
  have h1 : tabV qT' 1 (3 + 1 / 100) = 2 - 1 / 100 := by
    unfold qT'
    rw [tabV_cons_cons_mid (by norm_num) le_rfl]
    unfold chord
    norm_num
  have h2 : tabV qT 1 (3 + 1 / 100) = 2 + 2 / 3 * (1 / 100) := by
    unfold qT
    rw [tabV_cons_cons_gt (by norm_num) (by norm_num),
      tabV_cons_cons_mid (by norm_num) (by norm_num)]
    unfold chord
    norm_num
  rw [h1, h2, abs_of_nonpos (by norm_num)]
  norm_num

/-- Negative control for the first-revision `T6`: without `V_0 = Ṽ_0 = 0` the bound fails by a
factor of more than `10³`. -/
theorem v1_perturbation_bound_false : ∃ (T T' : List (ℝ × ℝ)) (δz δV M sa x : ℝ),
    List.Forall₂ (fun p q => |q.1 - p.1| ≤ δz ∧ |q.2 - p.2| ≤ δV) T T' ∧ 0 ≤ M ∧
      ChordSlopesAbsLe T M ∧ x ∈ Icc (1 / 100 : ℝ) 1 ∧
      1000 * (δV + M * δz) < |tabV T' sa x - tabV T sa x| := by
  refine ⟨[(0, 10), (1, 11)], [(1 / 100, 10), (101 / 100, 11)], 1 / 100, 0, 1, 1, 1 / 100, ?_,
    zero_le_one, ?_, ⟨le_rfl, by norm_num⟩, ?_⟩
  · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil) <;>
      norm_num [abs_of_nonneg, abs_of_nonpos]
  · intro i hi
    have : i = 0 := by
      simp at hi
      omega
    subst this
    show |((11 : ℝ) - 10) / (1 - 0)| ≤ 1
    norm_num
  · rw [tabV_cons_cons_le le_rfl, tabV_cons_cons_mid (by norm_num) (by norm_num)]
    unfold chord
    rw [abs_of_nonpos (by norm_num)]
    norm_num

end FloodLeanSubgridHtabBias
