module

public import FloodLeanBenchmark1d2d.Spec.A1F011_Stoker

/-! A1F-011 non-vacuity witnesses for `Stoker`. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Stoker

/-- WK. Non-vacuity witness for `RiemannParams.Valid`: the A1F-011 case itself
(`g = 981/100`, `hl = 1`, `hr = 1/10`) and a second state (`g = 1`, `hl = 4`, `hr = 1`) both
satisfy the bundle. -/
theorem riemannParams_witness :
    ∃ p : RiemannParams, p.Valid ∧ p = a1f011 ∧
      ∃ p' : RiemannParams, p'.Valid ∧ p'.hl = 4 := by
  refine ⟨a1f011, ⟨by norm_num [a1f011], by norm_num [a1f011], by norm_num [a1f011]⟩, rfl,
    ⟨1, 4, 1⟩, ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩

end FloodLeanBenchmark1d2d.Stoker
