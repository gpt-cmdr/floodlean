module

public import FloodLeanBenchmark1d2d.Spec.A2A001_Thacker
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A2A-001 challenge `Thacker`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Thacker

/-- H1 [H] Mass: `h_t + (h u)_x + (h v)_y = 0` with `v = 0`, at every `t, x, y`. -/
theorem thacker_mass (p : BowlParams) (hp : p.Valid) (t x y : ℝ) :
    deriv (fun s => depth p s x y) t + deriv (fun x' => depth p t x' y * velocity p t) x = 0 :=
  sorry

/-- H2 [H] x-momentum with the bed source:
`(h u)_t + (h u^2 + g h^2 / 2)_x = -g h ∂zb/∂x`. -/
theorem thacker_momentum_x (p : BowlParams) (hp : p.Valid) (t x y : ℝ) :
    deriv (fun s => depth p s x y * velocity p s) t +
      deriv (fun x' => depth p t x' y * velocity p t ^ 2 + p.g * depth p t x' y ^ 2 / 2) x =
        -(p.g * depth p t x y * deriv (fun x' => bed p x' y) x) := sorry

/-- H3 [H] y-momentum with `v = 0`: `(g h^2 / 2)_y = -g h ∂zb/∂y`. -/
theorem thacker_momentum_y (p : BowlParams) (hp : p.Valid) (t x y : ℝ) :
    deriv (fun y' => p.g * depth p t x y' ^ 2 / 2) y =
      -(p.g * depth p t x y * deriv (fun y' => bed p x y') y) := sorry

/-- H4 [H] Shoreline: the water is wet exactly inside the circle of radius `L` centred at
`(eta cos ωt, 0)`. -/
theorem thacker_wet_iff (p : BowlParams) (hp : p.Valid) (t x y : ℝ) :
    0 < depth p t x y ↔ (x - p.eta * Real.cos (p.omega * t)) ^ 2 + y ^ 2 < p.L ^ 2 := sorry

/-- H5 [H] Periodicity: depth and velocity repeat after `2 π / ω`. -/
theorem thacker_periodic (p : BowlParams) (hp : p.Valid) (t x y : ℝ) :
    depth p (t + 2 * Real.pi / p.omega) x y = depth p t x y ∧
      velocity p (t + 2 * Real.pi / p.omega) = velocity p t := sorry

/-- H6 [H] The v1 reference satisfies momentum, `u_t + g ∂zs/∂x = 0`, for every `t, x`. -/
theorem thackerV1_momentum (p : BowlParams) (hp : p.Valid) (t x : ℝ) :
    deriv (velocityV1 p) t + p.g * deriv (fun x' => surfaceV1 p t x') x = 0 := sorry

/-- H7 [H] The v1 reference violates mass conservation: there is a point where
`h_t + (h u)_x ≠ 0`. -/
theorem thackerV1_mass_fails (p : BowlParams) (hp : p.Valid) :
    ∃ t x y : ℝ, deriv (fun s => depthV1 p s x y) t +
      deriv (fun x' => depthV1 p t x' y * velocityV1 p t) x ≠ 0 := sorry

/-- H8 The A2A-001 frequency: `a2a001` is valid and `1.4007 < ω < 1.4008` rad/s. -/
theorem a2a001_omega :
    a2a001.Valid ∧ 14007 / 10000 < a2a001.omega ∧ a2a001.omega < 14008 / 10000 := sorry

end FloodLeanBenchmark1d2d.Thacker
