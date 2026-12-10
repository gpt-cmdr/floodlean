module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! A1F-020 spec `Belanger`: stationary hydraulic jump on a horizontal, frictionless,
rectangular channel (Benchmark1D2D case `A1F-020_hydraulic_jump_belanger`, reference
`references/belanger.py`). Quantities are per unit width. Definitions only. Trusted;
provers never edit this file. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Belanger

/-- Upstream (supercritical) state of the jump: gravity `g`, depth `h1`, Froude number `Fr1`. -/
structure JumpParams where
  g : ℝ
  h1 : ℝ
  Fr1 : ℝ

/-- Validity bundle: positive gravity and depth, and supercritical inflow `Fr1 > 1`. -/
structure JumpParams.Valid (p : JumpParams) : Prop where
  hg : 0 < p.g
  hh1 : 0 < p.h1
  hFr : 1 < p.Fr1

/-- Upstream velocity `u1 = Fr1 * sqrt(g h1)` (`belanger.py`: `u1 = Fr1 * np.sqrt(g * h1)`). -/
def JumpParams.u1 (p : JumpParams) : ℝ := p.Fr1 * Real.sqrt (p.g * p.h1)

/-- Unit discharge `q = u1 h1`, the same on both sides of the jump. -/
def JumpParams.q (p : JumpParams) : ℝ := p.u1 * p.h1

/-- Bélanger sequent-depth ratio `h2 / h1 = (sqrt(1 + 8 Fr1^2) - 1) / 2`. -/
def sequentRatio (Fr : ℝ) : ℝ := (Real.sqrt (1 + 8 * Fr ^ 2) - 1) / 2

/-- Downstream (sequent) depth `h2 = h1 * sequentRatio Fr1`. -/
def JumpParams.h2 (p : JumpParams) : ℝ := p.h1 * sequentRatio p.Fr1

/-- Momentum function (specific force per unit width divided by density):
`M(h) = q^2 / h + g h^2 / 2`. -/
def momentumFn (g q h : ℝ) : ℝ := q ^ 2 / h + g * h ^ 2 / 2

/-- Specific energy (head): `E(h) = h + q^2 / (2 g h^2)`. -/
def specificEnergy (g q h : ℝ) : ℝ := h + q ^ 2 / (2 * g * h ^ 2)

/-- Squared Froude number of the state `(h, q)`: `Fr^2 = q^2 / (g h^3)`. -/
def froudeSq (g q h : ℝ) : ℝ := q ^ 2 / (g * h ^ 3)

/-- The A1F-020 case parameters: `g = 9.81`, `h1 = 0.2` m, `Fr1 = 2.5`
(`manifest.json`, `reference.generator.parameters`). -/
def a1f020 : JumpParams := ⟨981 / 100, 1 / 5, 5 / 2⟩

end FloodLeanBenchmark1d2d.Belanger
