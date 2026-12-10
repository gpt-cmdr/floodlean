module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! A1F-011 spec `Stoker`: dam break onto a wet bed, `hl > hr > 0`, both at rest (Benchmark1D2D
case `A1F-011_stoker_wet_bed_dambreak`, reference `references/stoker.py`). The solution is a
left rarefaction, a constant star state `(h*, u*)` and a right-going shock into the still
water `hr`. 1D shallow-water equations per unit width. Definitions only. Trusted; provers
never edit this file. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Stoker

/-- Gravity `g`, left depth `hl`, right depth `hr`. -/
structure RiemannParams where
  g : ℝ
  hl : ℝ
  hr : ℝ

/-- Validity bundle: `g > 0` and `hl > hr > 0`. -/
structure RiemannParams.Valid (p : RiemannParams) : Prop where
  hg : 0 < p.g
  hr_pos : 0 < p.hr
  hr_lt : p.hr < p.hl

/-- Velocity behind a right-going shock of depth `h` into still water `hr`
(`stoker.py`: `u_from_shock = (h - hr) * sqrt(g (h + hr) / (2 h hr))`). -/
def shockVelocity (g hr h : ℝ) : ℝ := (h - hr) * Real.sqrt (g * (h + hr) / (2 * h * hr))

/-- Velocity at the foot of a left rarefaction from still water `hl` down to depth `h`
(`stoker.py`: `u_from_rarefaction = 2 (c_l - c_star)`). -/
def rarefactionVelocity (g hl h : ℝ) : ℝ := 2 * (Real.sqrt (g * hl) - Real.sqrt (g * h))

/-- The star-state residual that `stoker.py` hands to `brentq`. -/
def starResidual (p : RiemannParams) (h : ℝ) : ℝ :=
  rarefactionVelocity p.g p.hl h - shockVelocity p.g p.hr h

/-- Shock speed from mass conservation: `S = h u / (h - hr)` (`stoker.py`). -/
def shockSpeed (hr h u : ℝ) : ℝ := h * u / (h - hr)

/-- The A1F-011 case parameters: `g = 9.81`, `hl = 1` m, `hr = 0.1` m (`manifest.json`). -/
def a1f011 : RiemannParams := ⟨981 / 100, 1, 1 / 10⟩

end FloodLeanBenchmark1d2d.Stoker
