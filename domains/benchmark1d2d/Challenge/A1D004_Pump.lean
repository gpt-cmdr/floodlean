module

public import FloodLeanBenchmark1d2d.Spec.A1D004_Pump
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A1D-004 challenge `Pump`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Pump

/-- U1 The pump passes the 0.1 m³/s inflow at exactly one wet-well depth, `8/7` m
(head rise `10 − 8/7 ≈ 8.857` m). -/
theorem equilibrium_unique (h : ℝ) : pumpFlow (10 - h) = 1 / 10 ↔ h = 8 / 7 := sorry

/-- U2 The closed form starts at 1 m and obeys wet-well continuity
`20 dh/dt = 0.1 − Q_pump(10 − h)` at every `t ≥ 0`. -/
theorem transient_exact :
    depth 0 = 1 ∧ ∀ t : ℝ, 0 ≤ t → 20 * deriv depth t = 1 / 10 - pumpFlow (10 - depth t) := sorry

/-- U3 After the case's six hours the wet well is within `1e-8` m of `8/7`. -/
theorem settled_after_six_hours : |depth 21600 - 8 / 7| < 1 / 10 ^ 8 := sorry

end FloodLeanBenchmark1d2d.Pump
