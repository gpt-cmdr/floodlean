module

public import FloodLeanBenchmark1d2d.Spec.A1F010_Ritter

/-! A1F-010 non-vacuity witnesses for `Ritter`. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Ritter

/-- WR. Non-vacuity witness for `DamParams.Valid`: the A1F-010 case itself
(`g = 981/100`, `h0 = 1`, `x0 = 1000`) and a second state (`g = 1`, `h0 = 4`, `x0 = 0`)
both satisfy the bundle. -/
theorem damParams_witness :
    ∃ p : DamParams, p.Valid ∧ p = a1f010 ∧
      ∃ p' : DamParams, p'.Valid ∧ p'.h0 = 4 := by
  refine ⟨a1f010, ⟨by norm_num [a1f010], by norm_num [a1f010]⟩, rfl,
    ⟨1, 4, 0⟩, ⟨by norm_num, by norm_num⟩, rfl⟩

end FloodLeanBenchmark1d2d.Ritter
