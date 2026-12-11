module

public import FloodLeanSubdomainInterface.Spec.OneWaySubdomainMonotonicity
public import FloodLeanSubdomainInterface.Proof.OneWaySubdomainMonotonicity

/-! Non-vacuity witnesses for `OneWaySubdomainMonotonicity`. -/

@[expose] public section

noncomputable section

namespace FloodLeanSubdomainInterface.OneWaySubdomainMonotonicity

/-- Concrete 2-cell monotone interior operator `[[2, -1], [-1, 2]]` (row sums `1`). -/
private def witnessA : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 2 else -1

/-- Interface coupling: only cell `1` touches the single interface node. -/
private def witnessB : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 1 then 1 else 0

private lemma witnessA_mono : MonotoneSubgridOperator witnessA 1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro i j hij
    simp [witnessA, hij]
  · intro i
    fin_cases i <;> simp [witnessA, Fin.sum_univ_two] <;> norm_num

/-- W.OW1 Non-vacuity witness for `MonotoneSubgridOperator`: the 2-cell operator
`[[2, -1], [-1, 2]]` with modulus `γ = 1`. -/
theorem monotoneSubgridOperator_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (γ : ℝ), MonotoneSubgridOperator A γ ∧ γ = 1 ∧ A 0 1 = -1 :=
  ⟨witnessA, 1, witnessA_mono, rfl, by simp [witnessA]⟩

/-- W.OW2 Non-vacuity witness for `OneWayBreakoutValid`: operator `[[2, -1], [-1, 2]]`,
interface coupling `B = [0, 1]ᵀ`, `γ = β = 1`, and the nontrivial interior solution
`h = (1/3, 2/3)` for zero right-hand side and interface stage `hΓ = 1`. -/
theorem oneWayBreakoutValid_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (B : Fin 2 → Fin 1 → ℝ) (γ β : ℝ),
      OneWayBreakoutValid A B γ β ∧
      IsSubdomainSolution A B (fun _ => 0) (fun _ => 1) (fun i => if i = 0 then 1 / 3 else 2 / 3) := by
  refine ⟨witnessA, witnessB, 1, 1, ⟨witnessA_mono, ?_, by norm_num, ?_⟩, ?_⟩
  · intro i k
    unfold witnessB
    split_ifs <;> norm_num
  · intro i
    fin_cases i <;> simp [witnessB]
  · intro i
    unfold matVec
    fin_cases i <;> simp [witnessA, witnessB, Fin.sum_univ_two] <;> norm_num

/-- W.OW3 Non-vacuity witness for `SupercriticalOutflow`: celerity `c = 1`, velocity `u = 2`
(Froude number `2`), coupling scale `κ = 1`. -/
theorem supercriticalOutflow_witness :
    ∃ κ u c : ℝ, SupercriticalOutflow κ u c ∧ c < u ∧ 0 < κ :=
  ⟨1, 2, 1, ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

end FloodLeanSubdomainInterface.OneWaySubdomainMonotonicity
