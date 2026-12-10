module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-! A1D-002 spec `Surcharge`: a chain of identical full circular pipes discharging to a fixed
outfall stage (Benchmark1D2D case `A1D-002_surcharged_pipe_grade_line`, reference
`references/drainage.py`, `surcharged_pipe`). No junction losses. Definitions only. Trusted;
provers never edit this file. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Surcharge

/-- Diameter `D`, Manning `n`, flow `Q`, pipe length `L`, bed slope `s`, outfall invert `zOut`,
outfall stage `HOut`. -/
structure ChainParams where
  D : ℝ
  n : ℝ
  Q : ℝ
  L : ℝ
  s : ℝ
  zOut : ℝ
  HOut : ℝ

/-- Validity bundle. -/
structure ChainParams.Valid (p : ChainParams) : Prop where
  hD : 0 < p.D
  hn : 0 < p.n
  hQ : 0 ≤ p.Q
  hL : 0 < p.L
  hs : 0 ≤ p.s

/-- Full-pipe area `π D² / 4`. -/
def fullArea (D : ℝ) : ℝ := Real.pi * D ^ 2 / 4

/-- Full-pipe hydraulic radius `D / 4`. -/
def fullRadius (D : ℝ) : ℝ := D / 4

/-- Grade-line fall along one pipe, `n² Q² L / (A² R^(4/3))`, as in `surcharged_pipe`. -/
def headLoss (p : ChainParams) : ℝ :=
  p.n ^ 2 * p.Q ^ 2 * p.L / (fullArea p.D ^ 2 * fullRadius p.D ^ ((4 : ℝ) / 3))

/-- Head at the node `k` pipes upstream of the outfall. -/
def head (p : ChainParams) (k : ℕ) : ℝ := p.HOut + k * headLoss p

/-- Crown of the pipe ends at that node (inverts rise by `s L` per pipe). -/
def crown (p : ChainParams) (k : ℕ) : ℝ := p.zOut + k * p.s * p.L + p.D

/-- The A1D-002 chain: `D = 0.6`, `n = 0.013`, `Q = 0.3`, `L = 100`, `s = 0.001`,
outfall invert 100 m, stage 101.5 m. -/
def a1d002 : ChainParams := ⟨3 / 5, 13 / 1000, 3 / 10, 100, 1 / 1000, 100, 203 / 2⟩

end FloodLeanBenchmark1d2d.Surcharge
