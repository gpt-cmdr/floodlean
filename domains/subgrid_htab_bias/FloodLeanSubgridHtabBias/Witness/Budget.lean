module

public import FloodLeanSubgridHtabBias.Proof.Budget
public import FloodLeanSubgridHtabBias.Witness.Filter

/-! Non-vacuity witnesses for `Budget` (`T8`): an abstract budget with every term non-zero, and a
wired instance in which the filter term is genuinely non-zero (the reference curve with the
end-knot table). -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

/-- W-T8 The abstract budget bundle is inhabited with all four terms non-zero. -/
theorem budgetValid_witness : ∃ (S : StageValues) (τ sa δz δV M Ib Gb : ℝ),
    BudgetValid S τ sa δz δV M Ib Gb ∧ S.I ≠ 0 ∧ S.F ≠ 0 ∧ S.Q ≠ 0 ∧ S.G ≠ 0 := by
  refine ⟨⟨1, 11 / 10, 6 / 5, 119 / 100, 9 / 10⟩, 1, 1, 0, 1 / 100, 0, 1 / 10, 1 / 10,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [StageValues.I, StageValues.F, StageValues.Q, StageValues.G, abs_of_nonneg,
      abs_of_nonpos]

/-- W-T8-wired A wired instance with a non-zero filter term: `V̂_τ(1) - V(1) = 1/6`, flat WSE. -/
theorem budgetWiredValid_witness : ∃ (b z : Fin 4 → ℝ) (zbar : ℝ) (Tτ Tf : List (ℝ × ℝ))
    (sa τ δz δV M : ℝ),
    BudgetWiredValid (pixelMeasure 4 (1 / 4)) b z zbar Tτ Tf sa τ δz δV M ∧
      tabV Tτ sa zbar - storage (pixelMeasure 4 (1 / 4)) b zbar = 1 / 6 := by
  have hfin := isFiniteMeasure_pixelMeasure 4 (1 / 4)
  have hpert : PerturbationValid wT wT 0 0 (2 / 3) := by
    refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_, by simp [wT], by simp [wT], rfl, rfl,
      by norm_num, ?_⟩
    · unfold wT
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil) <;> simp
    · intro i hi
      have : i = 0 := by
        simp [wT] at hi
        omega
      subst this
      show |((2 : ℝ) - 0) / (3 - 0)| ≤ 2 / 3
      rw [abs_of_nonneg (by norm_num)]
      norm_num
  refine ⟨wBed, fun _ => 1, 1, wT, wT, 1, 1 / 2, 0, 0, 2 / 3,
    ⟨hfin, wBed_bedValid, wT_filterBiasValid, ?_, hpert, ?_,
      ⟨integrable_pixelMeasure _ _ _, integrable_pixelMeasure _ _ _,
        integrable_pixelMeasure _ _ _⟩⟩, ?_⟩
  · show (1 : ℝ) ∈ Icc (0 : ℝ) 3
    constructor <;> norm_num
  · show (1 : ℝ) ∈ Icc (max (0 : ℝ) 0) (min 3 3)
    rw [max_self, min_self]
    constructor <;> norm_num
  · change tabV wT 1 1 - wV 1 = 1 / 6
    rw [wT_at_one, wV_one]
    norm_num

end FloodLeanSubgridHtabBias
