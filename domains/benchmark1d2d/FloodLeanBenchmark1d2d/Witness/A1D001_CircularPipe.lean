module

public import FloodLeanBenchmark1d2d.Spec.A1D001_CircularPipe

/-! A1D-001 non-vacuity witness for `CircularPipe`. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.CircularPipe

/-- WC. Non-vacuity witness for `PipeParams.Valid`: the A1D-001 pipe and a second pipe
(`D = 3/2`, `n = 1/50`, `S = 1/100`) both satisfy the bundle. -/
theorem pipeParams_witness :
    ∃ p : PipeParams, p.Valid ∧ p = a1d001 ∧ ∃ p' : PipeParams, p'.Valid ∧ p'.D = 3 / 2 :=
  ⟨a1d001, ⟨by norm_num [a1d001], by norm_num [a1d001], by norm_num [a1d001]⟩, rfl,
    ⟨3 / 2, 1 / 50, 1 / 100⟩, ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩

end FloodLeanBenchmark1d2d.CircularPipe
