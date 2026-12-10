module

public import FloodLeanBenchmark1d2d.Spec.A1F010_Ritter
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A1F-010 challenge `Ritter`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Ritter

/-- R1 [H] Mass: the fan satisfies `h_t + (h u)_x = 0` for every `t > 0` and `x`. -/
theorem fan_mass (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => fanDepth p s x) t +
      deriv (fun y => fanDepth p t y * fanVelocity p t y) x = 0 := sorry

/-- R2 [H] Momentum: the fan satisfies `(h u)_t + (h u^2 + g h^2 / 2)_x = 0` for every
`t > 0` and `x`. -/
theorem fan_momentum (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => fanDepth p s x * fanVelocity p s x) t +
      deriv (fun y => fanDepth p t y * fanVelocity p t y ^ 2 + p.g * fanDepth p t y ^ 2 / 2) x
        = 0 := sorry

/-- R3 [H] On the fan `[x0 - c0 t, x0 + 2 c0 t]` the Ritter solution is the fan. -/
theorem ritter_eq_fan (p : DamParams) (hp : p.Valid) {t x : ℝ} (ht : 0 < t)
    (hl : p.x0 - p.c0 * t ≤ x) (hr : x ≤ p.x0 + 2 * p.c0 * t) :
    ritterDepth p t x = fanDepth p t x ∧ ritterVelocity p t x = fanVelocity p t x := sorry

/-- R4 [H] Tail: the fan meets the still water continuously, `h = h0`, `u = 0` at `x0 - c0 t`. -/
theorem fan_tail (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) :
    fanDepth p t (p.x0 - p.c0 * t) = p.h0 ∧ fanVelocity p t (p.x0 - p.c0 * t) = 0 := sorry

/-- R5 [H] Front: at `x0 + 2 c0 t` the depth is zero and the water moves at `2 c0`, the front's
own speed. -/
theorem fan_front (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) :
    fanDepth p t (p.x0 + 2 * p.c0 * t) = 0 ∧
      fanVelocity p t (p.x0 + 2 * p.c0 * t) = 2 * p.c0 := sorry

/-- R6 [H] Riemann invariant: across the fan `u + 2 sqrt(g h) = 2 c0`. -/
theorem fan_riemann_invariant (p : DamParams) (hp : p.Valid) {t x : ℝ} (ht : 0 < t)
    (hr : x ≤ p.x0 + 2 * p.c0 * t) :
    fanVelocity p t x + 2 * Real.sqrt (p.g * fanDepth p t x) = 2 * p.c0 := sorry

/-- R7 [H] Volume beyond `x`: `∫_x^{x0 + 2 c0 t} h = t (2 c0 - (x - x0)/t)^3 / (27 g)`. -/
theorem fan_volume_beyond (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y in x..(p.x0 + 2 * p.c0 * t), fanDepth p t y =
      t * (2 * p.c0 - (x - p.x0) / t) ^ 3 / (27 * p.g) := sorry

/-- R8 [H] Volume front (the case's gating check): downstream of the dam lies
`8 t c0^3 / (27 g)` of water, and if `a^3 = f` the water beyond `x0 + 2 c0 t (1 - a)` is the
fraction `f` of it. -/
theorem fan_volume_front (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (∫ y in p.x0..(p.x0 + 2 * p.c0 * t), fanDepth p t y) = 8 * t * p.c0 ^ 3 / (27 * p.g) ∧
      ∫ y in (p.x0 + 2 * p.c0 * t * (1 - a))..(p.x0 + 2 * p.c0 * t), fanDepth p t y =
        a ^ 3 * (8 * t * p.c0 ^ 3 / (27 * p.g)) := sorry

/-- R9 The A1F-010 numbers at `t = 60` s: the front is at 1375.85–1375.86 m, and with
`a^3 = 1/20` (the 5 % volume front) the gating abscissa is at 1237.38–1237.39 m. -/
theorem a1f010_fronts :
    a1f010.Valid ∧
      13758500 / 10000 < a1f010.x0 + 2 * a1f010.c0 * 60 ∧
      a1f010.x0 + 2 * a1f010.c0 * 60 < 13758600 / 10000 ∧
      ∀ a : ℝ, 0 < a → a ^ 3 = 1 / 20 →
        12373800 / 10000 < a1f010.x0 + 2 * a1f010.c0 * 60 * (1 - a) ∧
        a1f010.x0 + 2 * a1f010.c0 * 60 * (1 - a) < 12373900 / 10000 := sorry

end FloodLeanBenchmark1d2d.Ritter
