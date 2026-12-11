module

public import FloodLeanHecHms.Proof.WatershedCdaAndArf
import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation

/-! Non-vacuity witnesses for rooted networks, incremental areas, and strict DAR knots. -/

@[expose] public section

noncomputable section

namespace FloodLeanHecHms.WatershedCdaAndArf

def twoBranchBasin : Network (Fin 3) where
  downstream := fun _ => 0
  rank := Fin.val
  outlet := 0

private theorem twoBranch_rooted : RootedTree twoBranchBasin := by
  refine ⟨rfl, fun v hv => ?_⟩
  fin_cases v <;> simp_all [twoBranchBasin]

/-- Two distinct tributaries both reach outlet 0. -/
theorem rooted_tree_witness :
    ∃ T : Network (Fin 3), RootedTree T ∧
      (1 : Fin 3) ∈ children T 0 ∧ (2 : Fin 3) ∈ children T 0 := by
  refine ⟨twoBranchBasin, twoBranch_rooted, ?_, ?_⟩ <;> simp [children, twoBranchBasin]

/-- A reach with zero local area and a positive tributary satisfy non-negativity. -/
theorem nonnegative_area_witness :
    ∃ a : Fin 3 → ℝ, NonnegativeArea a ∧ a 0 = 0 ∧ a 1 = 1 := by
  refine ⟨![0, 1, 2], ⟨fun v => ?_⟩, rfl, rfl⟩
  fin_cases v <;> norm_num [Matrix.cons_val']

/-- Positive unequal local areas realize the strict-edge hypothesis. -/
theorem positive_area_witness :
    ∃ a : Fin 3 → ℝ, PositiveArea a ∧ a 0 < a 1 := by
  refine ⟨![1, 2, 3], ⟨fun v => ?_⟩, ?_⟩
  · fin_cases v <;> norm_num [Matrix.cons_val']
  · change (1 : ℝ) < 2
    norm_num

/-- Two distinct supplied knots give two active segments after anchoring. -/
theorem ordered_dar_witness :
    ∃ m d f, OrderedDar m d f ∧ m = 2 ∧ f 1 = 3 / 4 ∧ f 2 = 1 / 2 := by
  refine ⟨2, fun i => i, fun i => 1 - (i : ℝ) / 4,
    ⟨by decide, by norm_num, by norm_num, ?_, ?_, by norm_num⟩,
    rfl, by norm_num, by norm_num⟩
  · intro i _ j _ hij
    change (i : ℝ) < (j : ℝ)
    exact_mod_cast hij
  · intro i _ j _ hij
    have hc : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith

end FloodLeanHecHms.WatershedCdaAndArf
