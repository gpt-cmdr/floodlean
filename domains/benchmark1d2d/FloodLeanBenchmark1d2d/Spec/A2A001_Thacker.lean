module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! A2A-001 spec `Thacker`: planar free-surface oscillation in a frictionless parabolic bowl
(Benchmark1D2D case `A2A-001_thacker_parabolic_bowl`, reference `references/thacker.py`,
case v2.0.0). 2D shallow-water equations; the velocity is uniform and along `x`, `v = 0`.
Also the case's v1 reference, kept so that its error can be stated. Definitions only.
Trusted; provers never edit this file. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Thacker

/-- Still-water centre depth `h0`, still shoreline radius `L`, shoreline excursion `eta`,
gravity `g`. -/
structure BowlParams where
  h0 : ℝ
  L : ℝ
  eta : ℝ
  g : ℝ

/-- Validity bundle: all four parameters positive. -/
structure BowlParams.Valid (p : BowlParams) : Prop where
  hh0 : 0 < p.h0
  hL : 0 < p.L
  heta : 0 < p.eta
  hg : 0 < p.g

/-- `ω = sqrt(2 g h0) / L` (`thacker.py`, `angular_frequency`). -/
def BowlParams.omega (p : BowlParams) : ℝ := Real.sqrt (2 * p.g * p.h0) / p.L

/-- Bed `zb = h0 ((x^2 + y^2) / L^2 - 1)`. -/
def bed (p : BowlParams) (x y : ℝ) : ℝ := p.h0 * ((x ^ 2 + y ^ 2) / p.L ^ 2 - 1)

/-- Free surface `zs = (eta h0 / L^2) (2 x cos ωt - eta cos^2 ωt)`. -/
def surface (p : BowlParams) (t x : ℝ) : ℝ :=
  p.eta * p.h0 / p.L ^ 2 * (2 * x * Real.cos (p.omega * t) - p.eta * Real.cos (p.omega * t) ^ 2)

/-- Depth on the wet region, `h = zs - zb` (`thacker.py` takes `max(0, zs - zb)`). -/
def depth (p : BowlParams) (t x y : ℝ) : ℝ := surface p t x - bed p x y

/-- Uniform velocity `u = -eta ω sin ωt` (and `v = 0`). -/
def velocity (p : BowlParams) (t : ℝ) : ℝ := -p.eta * p.omega * Real.sin (p.omega * t)

/-- v1 reference (case < 2.0.0): `ω1 = sqrt(8 g h0) / L`. -/
def BowlParams.omegaV1 (p : BowlParams) : ℝ := Real.sqrt (8 * p.g * p.h0) / p.L

/-- v1 surface `zs = (eta / L) x cos ω1 t`. -/
def surfaceV1 (p : BowlParams) (t x : ℝ) : ℝ := p.eta / p.L * x * Real.cos (p.omegaV1 * t)

/-- v1 depth on the wet region. -/
def depthV1 (p : BowlParams) (t x y : ℝ) : ℝ := surfaceV1 p t x - bed p x y

/-- v1 velocity `u = -(g eta / (ω1 L)) sin ω1 t`. -/
def velocityV1 (p : BowlParams) (t : ℝ) : ℝ :=
  -(p.g * p.eta / (p.omegaV1 * p.L)) * Real.sin (p.omegaV1 * t)

/-- The A2A-001 parameters: `h0 = 0.1`, `L = 1`, `eta = 0.05`, `g = 9.81` (`manifest.json`). -/
def a2a001 : BowlParams := ⟨1 / 10, 1, 1 / 20, 981 / 100⟩

end FloodLeanBenchmark1d2d.Thacker
