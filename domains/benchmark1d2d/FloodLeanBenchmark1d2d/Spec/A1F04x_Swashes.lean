module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! A1F-040..043 spec `Swashes`: steady flow and a lake at rest over the SWASHES bump in a
frictionless 25 m channel (Benchmark1D2D cases `A1F-040_swashes_bump_subcritical`,
`A1F-041_swashes_bump_transcritical`, `A1F-042_swashes_bump_shock`,
`A1F-043_swashes_lake_at_rest_emerged_bump`; reference `references/swashes.py`). In steady
flow the unit discharge `q` and the Bernoulli head `q^2/(2 g h^2) + h + z` are constant
between shocks. Definitions only. Trusted; provers never edit this file. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Swashes

/-- The SWASHES bump: `z = 0.2 - 0.05 (x - 10)^2` on `8 < x < 12`, zero elsewhere
(`swashes.py`, `bed`). -/
def bump (x : ℝ) : ℝ := if 8 < x ∧ x < 12 then 1 / 5 - 1 / 20 * (x - 10) ^ 2 else 0

/-- Bernoulli head above the bed, the specific energy: `E(h) = q^2 / (2 g h^2) + h`. -/
def headFn (g q h : ℝ) : ℝ := q ^ 2 / (2 * g * h ^ 2) + h

/-- Gravity `g` and unit discharge `q`. -/
structure FlowParams where
  g : ℝ
  q : ℝ

/-- Validity bundle: `g > 0` and `q > 0`. -/
structure FlowParams.Valid (p : FlowParams) : Prop where
  hg : 0 < p.g
  hq : 0 < p.q

/-- `hc` is the critical depth: `hc > 0` and `hc^3 = q^2 / g` (`swashes.py`:
`hc = (q q / g) ** (1/3)`). -/
def FlowParams.IsCritical (p : FlowParams) (hc : ℝ) : Prop := 0 < hc ∧ hc ^ 3 = p.q ^ 2 / p.g

/-- A1F-040 (subcritical): `g = 9.81`, `q = 4.42` m²/s, held at `h = 2` m downstream. -/
def a1f040 : FlowParams := ⟨981 / 100, 221 / 50⟩

/-- A1F-041 (transcritical): `g = 9.81`, `q = 1.53` m²/s, critical at the crest. -/
def a1f041 : FlowParams := ⟨981 / 100, 153 / 100⟩

end FloodLeanBenchmark1d2d.Swashes
