module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! A1D-001 spec `CircularPipe`: uniform (normal-depth) flow in a partly full circular pipe
(Benchmark1D2D case `A1D-001_circular_pipe_normal_depth`, reference `references/drainage.py`,
functions `theta`, `area`, `perimeter`, `manning_flow`, `normal_depth`). SI Manning.
Definitions only. Trusted; provers never edit this file. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.CircularPipe

/-- Diameter `D`, Manning `n`, slope `S`. -/
structure PipeParams where
  D : ℝ
  n : ℝ
  S : ℝ

/-- Validity bundle: all three positive. -/
structure PipeParams.Valid (p : PipeParams) : Prop where
  hD : 0 < p.D
  hn : 0 < p.n
  hS : 0 < p.S

/-- Central angle of the wetted sector, `θ = 2 arccos(1 − 2y/D)`. -/
def theta (D y : ℝ) : ℝ := 2 * Real.arccos (1 - 2 * y / D)

/-- Flow area `D² (θ − sin θ) / 8`. -/
def area (D y : ℝ) : ℝ := D ^ 2 * (theta D y - Real.sin (theta D y)) / 8

/-- Wetted perimeter `D θ / 2`. -/
def perimeter (D y : ℝ) : ℝ := D * theta D y / 2

/-- Manning flow at depth `y`: `A R^(2/3) S^(1/2) / n`, `R = A / P`. -/
def manningFlow (p : PipeParams) (y : ℝ) : ℝ :=
  area p.D y * (area p.D y / perimeter p.D y) ^ ((2 : ℝ) / 3) * Real.sqrt p.S / p.n

/-- The depth `(2 + √3) D / 4 ≈ 0.933 D` up to which the flow is proved to increase. -/
def yMono (D : ℝ) : ℝ := (2 + Real.sqrt 3) * D / 4

/-- The A1D-001 pipes: `D = 1` m, `n = 0.013`, `S = 0.002`. -/
def a1d001 : PipeParams := ⟨1, 13 / 1000, 1 / 500⟩

end FloodLeanBenchmark1d2d.CircularPipe
