module

public import FloodLeanBenchmark1d2d.Spec.A1D002_Surcharge

/-! A1D-002 non-vacuity witness for `Surcharge`. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Surcharge

/-- WG. Non-vacuity witness for `ChainParams.Valid`: the A1D-002 chain itself, with nonzero
flow and slope. -/
theorem chainParams_witness :
    ∃ p : ChainParams, p.Valid ∧ p = a1d002 ∧ 0 < p.Q ∧ 0 < p.s :=
  ⟨a1d002, ⟨by norm_num [a1d002], by norm_num [a1d002], by norm_num [a1d002],
    by norm_num [a1d002], by norm_num [a1d002]⟩, rfl, by norm_num [a1d002], by norm_num [a1d002]⟩

end FloodLeanBenchmark1d2d.Surcharge
