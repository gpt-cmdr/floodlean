module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-! A1D-004 spec `Pump`: a 20 m² wet well with 0.1 m³/s inflow, pumped into an outfall held at
10 m on a TYPE3 head–flow curve (12 m, 0), (10 m, 0.08), (6 m, 0.15), linear between points and
clipped outside (Benchmark1D2D case `A1D-004_pump_on_its_curve`, reference
`references/drainage.py`, `pump_flow`, `pump_curve`, `pump_wet_well_depth`). Wet-well invert
0 m, initial depth 1 m. Case-specific constants. Definitions only. Trusted; provers never edit
this file. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Pump

/-- Pump flow at head rise `H`, as `pump_flow` interpolates the curve. -/
def pumpFlow (H : ℝ) : ℝ :=
  if 12 ≤ H then 0
  else if 10 ≤ H then (12 - H) * (8 / 100) / 2
  else if 6 ≤ H then 8 / 100 + (10 - H) * (7 / 100) / 4
  else 15 / 100

/-- Time constant `A ΔH/ΔQ = 20 · 4 / 0.07` s on the (10 m, 6 m) segment. -/
def tau : ℝ := 8000 / 7

/-- Closed-form wet-well depth from 1 m: `8/7 − (1/7) exp(−t/τ)`. -/
def depth (t : ℝ) : ℝ := 8 / 7 - 1 / 7 * Real.exp (-t / tau)

end FloodLeanBenchmark1d2d.Pump
