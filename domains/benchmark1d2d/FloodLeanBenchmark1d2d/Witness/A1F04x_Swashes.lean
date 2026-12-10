module

public import FloodLeanBenchmark1d2d.Spec.A1F04x_Swashes

/-! A1F-040..043 non-vacuity witnesses for `Swashes`. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Swashes

/-- WS. Non-vacuity witness for `FlowParams.Valid` and `IsCritical`: the A1F-040 flow is valid,
and the flow `g = 1`, `q = 1` has critical depth `1`. -/
theorem flowParams_witness :
    ∃ p : FlowParams, p.Valid ∧ p = a1f040 ∧
      ∃ p' : FlowParams, p'.Valid ∧ p'.IsCritical 1 := by
  refine ⟨a1f040, ⟨by norm_num [a1f040], by norm_num [a1f040]⟩, rfl,
    ⟨1, 1⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

end FloodLeanBenchmark1d2d.Swashes
