module

public import FloodLeanBenchmark1d2d.Spec.A1F001_MacDonald
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A1F-001 challenge `MacDonald`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.MacDonald

/-- M1 [H] Steady momentum holds exactly at every `x`:
`d/dx (Q^2/(B h) + g B h^2/2) = -g B h (zb' + Sf)`. -/
theorem macdonald_momentum (p : Params) (hp : p.Valid) (x : ℝ) :
    deriv (fun x' => p.Q ^ 2 / (p.B * depth p x') + p.g * p.B * depth p x' ^ 2 / 2) x =
      -(p.g * p.B * depth p x * (deriv (bed p) x + friction p p.n (depth p x))) := sorry

/-- M2 [H] Gradually varied flow form: `(1 - Fr^2) h' = S0 - Sf` with `S0 = -zb'`. -/
theorem macdonald_gvf (p : Params) (hp : p.Valid) (x : ℝ) :
    (1 - froudeSq p (depth p x)) * deriv (depth p) x =
      -deriv (bed p) x - friction p p.n (depth p x) := sorry

/-- M3 [H] Depth bounds: `href < h(x) ≤ (1 + amp) href`. -/
theorem depth_bounds (p : Params) (hp : p.Valid) (x : ℝ) :
    p.href < depth p x ∧ depth p x ≤ p.href * (1 + p.amp) := sorry

/-- M4 [H] The bed is exact for one friction coefficient only: with `Q ≠ 0` and `n' ≥ 0`,
`n' ≠ n`, the GVF equation fails at every `x`. -/
theorem friction_mismatch_fails (p : Params) (hp : p.Valid) (hQ : p.Q ≠ 0) (n' : ℝ)
    (hn' : 0 ≤ n') (hne : n' ≠ p.n) (x : ℝ) :
    (1 - froudeSq p (depth p x)) * deriv (depth p) x ≠
      -deriv (bed p) x - friction p n' (depth p x) := sorry

/-- M5 The A1F-001 case is valid, `href^3 = 4/g`, and the flow is subcritical everywhere with
`Fr^2 < 1/100`. -/
theorem m1_subcritical :
    m1.Valid ∧ m1.href ^ 3 = 4 / m1.g ∧ ∀ x : ℝ, froudeSq m1 (depth m1 x) < 1 / 100 := sorry

/-- M6 The A1F-001 downstream depth `h(1000)` lies in `(0.7483235, 0.7483236)`, so it rounds to
the `0.748324` m stated in `inputs/params.json`. -/
theorem m1_downstream_depth :
    7483235 / 10000000 < depth m1 1000 ∧ depth m1 1000 < 7483236 / 10000000 := sorry

end FloodLeanBenchmark1d2d.MacDonald
