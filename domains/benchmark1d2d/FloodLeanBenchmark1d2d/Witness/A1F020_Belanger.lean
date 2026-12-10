module

public import FloodLeanBenchmark1d2d.Spec.A1F020_Belanger

/-! A1F-020 non-vacuity witnesses for `Belanger`. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Belanger

/-- WB. Non-vacuity witness for `JumpParams.Valid`: the A1F-020 case itself
(`g = 981/100`, `h1 = 1/5`, `Fr1 = 5/2`) and a second, unrelated supercritical state
(`g = 1`, `h1 = 1`, `Fr1 = 3`) both satisfy the bundle. -/
theorem jumpParams_witness :
    ∃ p : JumpParams, p.Valid ∧ p = a1f020 ∧
      ∃ p' : JumpParams, p'.Valid ∧ p'.Fr1 = 3 := by
  refine ⟨a1f020, ⟨by norm_num [a1f020], by norm_num [a1f020], by norm_num [a1f020]⟩, rfl,
    ⟨1, 1, 3⟩, ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩

end FloodLeanBenchmark1d2d.Belanger
