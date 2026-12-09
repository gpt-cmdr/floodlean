module

public import FloodLeanSwmm.Spec.T13_SwmmSlotVarstep
public import FloodLeanSwmm.Proof.T13_SwmmSlotVarstep

/-! T13 non-vacuity witnesses for `SwmmSlotVarstep`. -/

@[expose] public section

open Finset FloodLeanSwmm.Core
namespace FloodLeanSwmm.SwmmSlotVarstep

/-- W13.1 Non-vacuity witness for `SlotPipeParams.Valid`: the 3-pipe #247 circular conduit
(`g = 980665/100000`, `A_full = 7854/10000`, `T_slot = 1/100`, `L = 300`, `v = 1/10`)
with strictly positive slot wave speed and Courant step. -/
theorem slotPipeParams_witness :
    ∃ p : SlotPipeParams, p.Valid ∧
      p.L = 300 ∧ 0 < slotWaveSpeed p ∧ 0 < slotCourantStep p := by
  let p : SlotPipeParams := ⟨980665 / 100000, 7854 / 10000, 1 / 100, 300, 1 / 10⟩
  have hp : p.Valid := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact ⟨p, hp, rfl, (slot_wave_speed_pos hp).1, (slot_courant_bound hp).1⟩

/-- W13.2 Non-vacuity witness for `SurchargedNetworkValid`: a mixed 3-node SLOT network
(`Fin 3`) with two surcharged nodes `S = {0, 1}` (one junction, one storage above pipe crown)
and one below-crown unsurcharged node `2 ∉ S`, with `α = 3 / 4` and `maxStep = 30`. -/
theorem surchargedNetwork_witness :
    ∃ (S : Finset (Fin 3)) (K_rate : Fin 3 → Fin 3 → ℝ) (κ_rate m : Fin 3 → ℝ)
      (α maxStep : ℝ) (links : List LinkStepState) (nodes : List NodeStepState),
      SurchargedNetworkValid S K_rate κ_rate m α maxStep links nodes ∧
      K_rate 0 1 = 1 / 40 ∧ α = 3 / 4 ∧ maxStep = 30 := by
  let S : Finset (Fin 3) := {0, 1}
  let K_rate : Fin 3 → Fin 3 → ℝ := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 40
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 80
    else 0
  let κ_rate : Fin 3 → ℝ := fun i => if i = 0 then 1 / 40 else 0
  let m : Fin 3 → ℝ := fun _ => 3
  let α : ℝ := 3 / 4
  let maxStep : ℝ := 30
  let links : List LinkStepState := [⟨true, 1⟩, ⟨false, 5⟩]
  let nd0 : NodeStepState := ⟨false, false, 2, 1, 1 / 10000, 1, 3, 1 / 20⟩
  let nd1 : NodeStepState := ⟨false, true, 2, 1, 1 / 10000, 1, 3, 3 / 80⟩
  let nd2 : NodeStepState := ⟨false, false, 1 / 2, 1, 1 / 10000, 5, 3, 1 / 80⟩
  let nodes : List NodeStepState := [nd0, nd1, nd2]
  refine ⟨S, K_rate, κ_rate, m, α, maxStep, links, nodes, ?_, by simp [K_rate], rfl, rfl⟩
  refine
    { hK := ⟨fun i j => by dsimp [K_rate]; fin_cases i <;> fin_cases j <;> norm_num,
             fun i j => by dsimp [K_rate]; fin_cases i <;> fin_cases j <;> norm_num⟩
      hκ := fun i => by dsimp [κ_rate]; fin_cases i <;> norm_num
      hm := fun _ => by dsimp [m]; norm_num
      hα_pos := by dsimp [α]; norm_num
      hmax_pos := by dsimp [maxStep]; norm_num
      hlinks_nonneg := fun lk hlk => by
        simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hlk
        rcases hlk with rfl | rfl <;> norm_num
      hnodes_nonneg := fun nd hnd => by
        simp only [nodes, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num⟩
      hcover := fun i hiS => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hiS
        rcases hiS with rfl | rfl
        · refine ⟨nd0, List.mem_cons_self .., ⟨rfl, by norm_num, by norm_num⟩, rfl, ?_⟩
          have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
          simp only [nd0, offSum, he0, K_rate, κ_rate, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
          norm_num
        · refine ⟨nd1, List.mem_cons_of_mem _ (List.mem_cons_self ..),
            ⟨rfl, by norm_num, by norm_num⟩, rfl, ?_⟩
          have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
          simp only [nd1, offSum, he1, K_rate, κ_rate, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
          norm_num }

/-- W13.3 Non-vacuity witness for `TwoBranchNodeValid`: a surcharged junction attached to
one friction-damped conduit (`c = 1 / 10`, `f = 1 / 2`) and one orifice regulator
(`dReg = 1 / 5`), with `CourantFactor = 3 / 2` (> 3 / 4, capped to 3 / 4), `area = 12`, `tLast = 30`. -/
theorem twoBranchNode_witness :
    ∃ (c f : Fin 1 → ℝ) (α area tLast dReg : ℝ),
      TwoBranchNodeValid c f α area tLast dReg ∧ α = 3 / 2 ∧ dReg = 1 / 5 := by
  let c : Fin 1 → ℝ := fun _ => 1 / 10
  let f : Fin 1 → ℝ := fun _ => 1 / 2
  refine ⟨c, f, 3 / 2, 12, 30, 1 / 5, ?_, rfl, rfl⟩
  refine
    { hc := fun _ => by norm_num [c]
      hf := fun _ => by norm_num [f]
      hα_pos := by norm_num
      harea_pos := by norm_num
      htLast_pos := by norm_num
      hdReg_nonneg := by norm_num
      hdTotal_pos := by
        simp [conduitConductance, c, f, Finset.univ_unique, Fin.default_eq_zero]
        norm_num }

/-- W13.4 Non-vacuity witness for `TwoBranchNetworkValid`: a mixed 3-node SLOT network
(`Fin 3`) with surcharged subset `S = {0, 1}`, nonzero conduit friction `K_f`, nonzero
regulator conductance `K_reg`, `CourantFactor = 3 / 2` (> 3 / 4, capped to 3 / 4),
`tLast = 30`, and `tUnpatched = 60`. -/
theorem twoBranchNetwork_witness :
    ∃ (S : Finset (Fin 3)) (K_c K_f K_reg : Fin 3 → Fin 3 → ℝ)
      (κ_c κ_f κ_reg m : Fin 3 → ℝ) (α tLast tUnpatched : ℝ) (nodeList : List (Fin 3)),
      TwoBranchNetworkValid S K_c K_f K_reg κ_c κ_f κ_reg m α tLast tUnpatched nodeList ∧
      K_f 0 1 = 1 / 4 ∧ K_reg 1 2 = 1 / 5 ∧ α = 3 / 2 := by
  let S : Finset (Fin 3) := {0, 1}
  let K_c : Fin 3 → Fin 3 → ℝ := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 40 else 0
  let K_f : Fin 3 → Fin 3 → ℝ := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 4 else 0
  let K_reg : Fin 3 → Fin 3 → ℝ := fun i j =>
    if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 5 else 0
  let κ_c : Fin 3 → ℝ := fun i => if i = 0 then 1 / 40 else 0
  let κ_f : Fin 3 → ℝ := fun i => if i = 0 then 1 / 2 else 0
  let κ_reg : Fin 3 → ℝ := fun _ => 0
  let m : Fin 3 → ℝ := fun _ => 3
  let nodeList : List (Fin 3) := [0, 1, 2]
  refine ⟨S, K_c, K_f, K_reg, κ_c, κ_f, κ_reg, m, 3 / 2, 30, 60, nodeList, ?_,
    by simp [K_f], by simp [K_reg], rfl⟩
  refine
    { hKc := ⟨fun i j => by dsimp [K_c]; fin_cases i <;> fin_cases j <;> norm_num,
              fun i j => by dsimp [K_c]; fin_cases i <;> fin_cases j <;> norm_num⟩
      hKf := ⟨fun i j => by dsimp [K_f]; fin_cases i <;> fin_cases j <;> norm_num,
              fun i j => by dsimp [K_f]; fin_cases i <;> fin_cases j <;> norm_num⟩
      hKreg := ⟨fun i j => by dsimp [K_reg]; fin_cases i <;> fin_cases j <;> norm_num,
                fun i j => by dsimp [K_reg]; fin_cases i <;> fin_cases j <;> norm_num⟩
      hκc := fun i => by dsimp [κ_c]; fin_cases i <;> norm_num
      hκf := fun i => by dsimp [κ_f]; fin_cases i <;> norm_num
      hκreg := fun _ => by dsimp [κ_reg]; norm_num
      hm := fun _ => by dsimp [m]; norm_num
      hα_pos := by norm_num
      htLast_pos := by norm_num
      htUnp_nn := by norm_num
      hcover := fun i hiS => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hiS
        rcases hiS with rfl | rfl <;> simp [nodeList] }

end FloodLeanSwmm.SwmmSlotVarstep
