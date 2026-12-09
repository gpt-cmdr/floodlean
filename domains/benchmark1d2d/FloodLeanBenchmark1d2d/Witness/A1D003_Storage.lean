module

public import FloodLeanBenchmark1d2d.Spec.A1D003_Storage

/-! A1D-003 non-vacuity witness for `Storage`. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Storage

/-- WS. Non-vacuity witness for `TankParams.Valid`: the A1D-003 tank (`b = 1/2`) and a
second tank with a constant-rate outlet, `b = 0`, both satisfy the bundle. -/
theorem tankParams_witness :
    ∃ p : TankParams, p.Valid ∧ p = a1d003 ∧ ∃ p' : TankParams, p'.Valid ∧ p'.b = 0 :=
  ⟨a1d003, ⟨by norm_num [a1d003], by norm_num [a1d003], by norm_num [a1d003],
    by norm_num [a1d003], by norm_num [a1d003]⟩, rfl,
    ⟨10, 1, 0, 1⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl⟩

end FloodLeanBenchmark1d2d.Storage
