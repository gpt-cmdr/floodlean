module

public import FloodLeanBenchmark1d2d.Spec.A1F001_MacDonald

/-! A1F-001 non-vacuity witness for `MacDonald`. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.MacDonald

/-- WM. Non-vacuity witness for `Params.Valid`: a channel with nonzero discharge and friction
(`g = 10`, `L = 1000`, `B = 10`, `Q = 2`, `n = 3/100`, `href = 1`, `amp = 1/2`, `k = 16`)
satisfies the bundle. (The A1F-001 case `m1` itself is shown valid in `m1_subcritical`.) -/
theorem params_witness :
    ∃ p : Params, p.Valid ∧ p.Q ≠ 0 ∧ 0 < p.n :=
  ⟨⟨10, 1000, 10, 2, 3 / 100, 1, 1 / 2, 16⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num⟩

end FloodLeanBenchmark1d2d.MacDonald
