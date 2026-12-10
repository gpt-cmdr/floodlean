module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-! A1F-001 spec `MacDonald`: steady subcritical flow in a wide rectangular channel over a
manufactured bed (Benchmark1D2D case `A1F-001_macdonald_m1_backwater`, reference
`references/macdonald.py`, case 1.1.0). The depth is prescribed and the bed is built from it so
that the steady Saint-Venant equations with Manning friction hold exactly. Wide channel:
hydraulic radius = depth. Definitions only. Trusted; provers never edit this file. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.MacDonald

/-- Gravity `g`, reach length `L`, width `B`, discharge `Q`, Manning `n`, reference depth `href`,
bump amplitude `amp`, bump sharpness `k`. -/
structure Params where
  g : ℝ
  L : ℝ
  B : ℝ
  Q : ℝ
  n : ℝ
  href : ℝ
  amp : ℝ
  k : ℝ

/-- Validity bundle. -/
structure Params.Valid (p : Params) : Prop where
  hg : 0 < p.g
  hL : 0 < p.L
  hB : 0 < p.B
  hn : 0 ≤ p.n
  hhref : 0 < p.href
  hamp : 0 < p.amp
  hk : 0 ≤ p.k

/-- Prescribed depth `h(x) = href (1 + amp exp(-k (x/L - 1/2)^2))`. -/
def depth (p : Params) (x : ℝ) : ℝ :=
  p.href * (1 + p.amp * Real.exp (-p.k * (x / p.L - 1 / 2) ^ 2))

/-- Closed form of `h'(x)`, as in `_dh_dx_m1` of the reference. -/
def depthSlope (p : Params) (x : ℝ) : ℝ :=
  p.href * p.amp * Real.exp (-p.k * (x / p.L - 1 / 2) ^ 2) * (-(2 * p.k * (x / p.L - 1 / 2) / p.L))

/-- Squared Froude number `Q^2 / (g B^2 h^3)`. -/
def froudeSq (p : Params) (h : ℝ) : ℝ := p.Q ^ 2 / (p.g * p.B ^ 2 * h ^ 3)

/-- Wide-channel Manning friction slope with coefficient `n`: `n^2 Q^2 / (B^2 h^(10/3))`. -/
def friction (p : Params) (n h : ℝ) : ℝ := n ^ 2 * p.Q ^ 2 / (p.B ^ 2 * h ^ ((10 : ℝ) / 3))

/-- Manufactured bed slope `zb' = -(1 - Fr^2) h' - Sf`. -/
def bedSlope (p : Params) (x : ℝ) : ℝ :=
  -(1 - froudeSq p (depth p x)) * depthSlope p x - friction p p.n (depth p x)

/-- Manufactured bed, `zb(0) = 0`: the exact integral of `bedSlope`. (The reference integrates
the same slope by the trapezoid rule.) -/
def bed (p : Params) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, bedSlope p s

/-- The A1F-001 parameters: `g = 9.81`, `L = 1000`, `B = 10`, `Q = 2`, `n = 0.03`,
`href = (4/g)^(1/3)`, `amp = 1/2`, `k = 16`. -/
def m1 : Params where
  g := 981 / 100
  L := 1000
  B := 10
  Q := 2
  n := 3 / 100
  href := (4 / (981 / 100) : ℝ) ^ ((1 : ℝ) / 3)
  amp := 1 / 2
  k := 16

end FloodLeanBenchmark1d2d.MacDonald
