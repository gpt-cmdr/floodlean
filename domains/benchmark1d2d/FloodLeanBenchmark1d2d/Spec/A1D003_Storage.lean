module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! A1D-003 spec `Storage`: a prismatic storage draining through a power-law outlet
`Q = C h^b` (Benchmark1D2D case `A1D-003_storage_power_law_outlet`, reference
`references/drainage.py`, `storage_depth`). Definitions only. Trusted; provers never edit this
file. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Storage

/-- Plan area `A`, outlet coefficient `C`, exponent `b`, initial depth `h0`. -/
structure TankParams where
  A : ℝ
  C : ℝ
  b : ℝ
  h0 : ℝ

/-- Validity bundle: `A, C, h0 > 0`, `0 ≤ b < 1`. -/
structure TankParams.Valid (p : TankParams) : Prop where
  hA : 0 < p.A
  hC : 0 < p.C
  hb0 : 0 ≤ p.b
  hb1 : p.b < 1
  hh0 : 0 < p.h0

/-- `h0^(1−b) − (1−b) C t / A`. -/
def remainder (p : TankParams) (t : ℝ) : ℝ := p.h0 ^ (1 - p.b) - (1 - p.b) * p.C * t / p.A

/-- The reference depth `max(remainder, 0)^(1/(1−b))`, as in `storage_depth`. -/
def depth (p : TankParams) (t : ℝ) : ℝ := max (remainder p t) 0 ^ (1 / (1 - p.b))

/-- Time to empty, `A h0^(1−b) / ((1−b) C)`. -/
def drainTime (p : TankParams) : ℝ := p.A * p.h0 ^ (1 - p.b) / ((1 - p.b) * p.C)

/-- The A1D-003 tank: `A = 100` m², `C = 0.5`, `b = 0.5`, `h0 = 2` m. -/
def a1d003 : TankParams := ⟨100, 1 / 2, 1 / 2, 2⟩

end FloodLeanBenchmark1d2d.Storage
