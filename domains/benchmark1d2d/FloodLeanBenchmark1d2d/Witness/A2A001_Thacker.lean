module

public import FloodLeanBenchmark1d2d.Spec.A2A001_Thacker

/-! A2A-001 non-vacuity witnesses for `Thacker`. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Thacker

/-- WT. Non-vacuity witness for `BowlParams.Valid`: the A2A-001 case itself and a second bowl
(`h0 = 1`, `L = 10`, `eta = 2`, `g = 1`) both satisfy the bundle. -/
theorem bowlParams_witness :
    ∃ p : BowlParams, p.Valid ∧ p = a2a001 ∧
      ∃ p' : BowlParams, p'.Valid ∧ p'.L = 10 := by
  refine ⟨a2a001, ⟨by norm_num [a2a001], by norm_num [a2a001], by norm_num [a2a001],
    by norm_num [a2a001]⟩, rfl, ⟨1, 10, 2, 1⟩, ⟨by norm_num, by norm_num, by norm_num,
    by norm_num⟩, rfl⟩

end FloodLeanBenchmark1d2d.Thacker
