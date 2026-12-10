module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! A1F-010 spec `Ritter`: instantaneous dam break of still water of depth `h0` at `x0` onto a
dry, horizontal, frictionless bed (Benchmark1D2D case `A1F-010_ritter_dry_bed_dambreak`,
reference `references/ritter.py`). 1D shallow-water (Saint-Venant) equations per unit width.
Definitions only. Trusted; provers never edit this file. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Ritter

/-- Gravity `g`, upstream still-water depth `h0`, dam position `x0`. -/
structure DamParams where
  g : ℝ
  h0 : ℝ
  x0 : ℝ

/-- Validity bundle: positive gravity and upstream depth. -/
structure DamParams.Valid (p : DamParams) : Prop where
  hg : 0 < p.g
  hh0 : 0 < p.h0

/-- Upstream wave celerity `c0 = sqrt(g h0)`. -/
def DamParams.c0 (p : DamParams) : ℝ := Real.sqrt (p.g * p.h0)

/-- Depth in the rarefaction fan: `h = (2 c0 - (x - x0)/t)^2 / (9 g)` (`ritter.py`). -/
def fanDepth (p : DamParams) (t x : ℝ) : ℝ := (2 * p.c0 - (x - p.x0) / t) ^ 2 / (9 * p.g)

/-- Velocity in the rarefaction fan: `u = (2/3) ((x - x0)/t + c0)` (`ritter.py`). -/
def fanVelocity (p : DamParams) (t x : ℝ) : ℝ := 2 * ((x - p.x0) / t + p.c0) / 3

/-- The full Ritter depth for `t > 0`: still water left of the tail `x0 - c0 t`, the fan up to
the front `x0 + 2 c0 t`, dry beyond (`ritter.py`, `depth_velocity`). -/
def ritterDepth (p : DamParams) (t x : ℝ) : ℝ :=
  if x < p.x0 - p.c0 * t then p.h0
  else if x ≤ p.x0 + 2 * p.c0 * t then fanDepth p t x
  else 0

/-- The full Ritter velocity for `t > 0`. -/
def ritterVelocity (p : DamParams) (t x : ℝ) : ℝ :=
  if x < p.x0 - p.c0 * t then 0
  else if x ≤ p.x0 + 2 * p.c0 * t then fanVelocity p t x
  else 0

/-- The A1F-010 case parameters: `g = 9.81`, `h0 = 1` m, `x0 = 1000` m (`manifest.json`). -/
def a1f010 : DamParams := ⟨981 / 100, 1, 1000⟩

end FloodLeanBenchmark1d2d.Ritter
