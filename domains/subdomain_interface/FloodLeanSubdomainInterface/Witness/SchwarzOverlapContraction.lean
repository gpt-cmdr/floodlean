module

public import FloodLeanSubdomainInterface.Spec.SchwarzOverlapContraction
public import FloodLeanSubdomainInterface.Proof.SchwarzOverlapContraction

/-! Non-vacuity witnesses for `SchwarzOverlapContraction`. -/

@[expose] public section

noncomputable section

namespace FloodLeanSubdomainInterface.SchwarzOverlapContraction

/-- W.SC Non-vacuity witness for `OverlapValid`: `a = 1/3`, `b = 2/3` with
`ρ = (1/3)(1/3) / ((2/3)(2/3)) = 1/4`. -/
theorem overlapValid_witness :
    ∃ a b : ℝ, OverlapValid a b ∧ schwarzRho a b = 1 / 4 := by
  refine ⟨1 / 3, 2 / 3, ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  unfold schwarzRho
  norm_num

/-- W.C5 Non-vacuity witness for `FlowReversalScenario`: `K = 1`, `hU = 1`, `hT₀ = 0`,
`hT = 2`, `xΓ = 1/2`, with one-way stage error exactly `1`. -/
theorem flowReversalScenario_witness :
    ∃ K hU hT₀ hT xΓ : ℝ, FlowReversalScenario K hU hT₀ hT xΓ ∧
      coupledInterfaceStage hU hT xΓ - oneWayInterfaceStage hU hT₀ xΓ = 1 := by
  refine ⟨1, 1, 0, 2, 1 / 2, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  unfold oneWayInterfaceStage coupledInterfaceStage
  norm_num

end FloodLeanSubdomainInterface.SchwarzOverlapContraction
