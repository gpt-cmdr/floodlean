module

public import FloodLeanBenchmark1d2d.Spec.A1D003_Storage
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A1D-003 challenge `Storage`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Storage

/-- T1 [H] Continuity `A dh/dt = −C h^b` holds exactly, with `h > 0`, at every `t` before the
drain time. -/
theorem storage_continuity (p : TankParams) (hp : p.Valid) (t : ℝ) (ht : t < drainTime p) :
    0 < depth p t ∧ p.A * deriv (depth p) t = -(p.C * depth p t ^ p.b) := sorry

/-- T2 [H] The tank starts at `h0`. -/
theorem storage_initial (p : TankParams) (hp : p.Valid) : depth p 0 = p.h0 := sorry

/-- T3 [H] It is empty from the drain time on. -/
theorem storage_empty (p : TankParams) (hp : p.Valid) (t : ℝ) (ht : drainTime p ≤ t) :
    depth p t = 0 := sorry

/-- T4 [H] The depth falls strictly from `0` to the drain time. -/
theorem storage_strictAntiOn (p : TankParams) (hp : p.Valid) :
    StrictAntiOn (depth p) (Set.Icc 0 (drainTime p)) := sorry

/-- T5 The A1D-003 numbers: the drain time is `400 √2` s; at 300 s the depth is in
`(0.44115, 0.44125)` m and the outlet flow `C h^b` in `(0.33205, 0.33215)` m³/s. -/
theorem a1d003_numbers :
    drainTime a1d003 = 400 * Real.sqrt 2 ∧
      44115 / 100000 < depth a1d003 300 ∧ depth a1d003 300 < 44125 / 100000 ∧
      33205 / 100000 < a1d003.C * depth a1d003 300 ^ a1d003.b ∧
      a1d003.C * depth a1d003 300 ^ a1d003.b < 33215 / 100000 := sorry

end FloodLeanBenchmark1d2d.Storage
