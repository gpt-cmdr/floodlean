module

public import FloodLeanBenchmark1d2d.Spec.A1F011_Stoker

/-! A1F-011 challenge `Stoker`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Stoker

/-- K1 [H] Rankine–Hugoniot: with `u = shockVelocity` and `S = shockSpeed`, mass
`S (h - hr) = h u - hr * 0` and momentum `S (h u - 0) = (h u^2 + g h^2/2) - (hr * 0 + g hr^2/2)`
balance across the shock, for every depth `h > hr`. -/
theorem shock_rankine_hugoniot (p : RiemannParams) (hp : p.Valid) {h : ℝ} (hh : p.hr < h) :
    shockSpeed p.hr h (shockVelocity p.g p.hr h) * (h - p.hr) = h * shockVelocity p.g p.hr h ∧
      shockSpeed p.hr h (shockVelocity p.g p.hr h) * (h * shockVelocity p.g p.hr h) =
        (h * shockVelocity p.g p.hr h ^ 2 + p.g * h ^ 2 / 2) - p.g * p.hr ^ 2 / 2 := sorry

/-- K2 [H] Lax entropy condition: the shock outruns the small waves ahead of it,
`sqrt(g hr) < S`, and is overtaken by those behind it, `S < u + sqrt(g h)`. -/
theorem shock_lax (p : RiemannParams) (hp : p.Valid) {h : ℝ} (hh : p.hr < h) :
    Real.sqrt (p.g * p.hr) < shockSpeed p.hr h (shockVelocity p.g p.hr h) ∧
      shockSpeed p.hr h (shockVelocity p.g p.hr h) <
        shockVelocity p.g p.hr h + Real.sqrt (p.g * h) := sorry

/-- K3 [H] The star residual is strictly decreasing on `[hr, hl]`. -/
theorem starResidual_strictAntiOn (p : RiemannParams) (hp : p.Valid) :
    StrictAntiOn (starResidual p) (Set.Icc p.hr p.hl) := sorry

/-- K4 [H] There is exactly one star depth: `∃! h ∈ (hr, hl)` with `starResidual h = 0`,
so the bracket `stoker.py` gives `brentq` always contains the solution, and only it. -/
theorem star_exists_unique (p : RiemannParams) (hp : p.Valid) :
    ∃! h, h ∈ Set.Ioo p.hr p.hl ∧ starResidual p h = 0 := sorry

/-- K5 [H] The rarefaction meets the star state continuously: at `ξ = u* - c*` the fan depth
`(2 c_l - ξ)^2 / (9 g)` is `h` and the fan velocity `2 (ξ + c_l) / 3` is `u*`. -/
theorem rarefaction_meets_star (p : RiemannParams) (hp : p.Valid) {h : ℝ} (hh : 0 < h) :
    (2 * Real.sqrt (p.g * p.hl) -
        (rarefactionVelocity p.g p.hl h - Real.sqrt (p.g * h))) ^ 2 / (9 * p.g) = h ∧
      2 * ((rarefactionVelocity p.g p.hl h - Real.sqrt (p.g * h)) + Real.sqrt (p.g * p.hl)) / 3 =
        rarefactionVelocity p.g p.hl h := sorry

/-- K6 The A1F-011 star depth: `a1f011` is valid and its star depth lies in
`(0.3961, 0.3962)` m (`stoker.py` gives 0.39617). -/
theorem a1f011_star_depth :
    a1f011.Valid ∧ ∀ h, h ∈ Set.Ioo a1f011.hr a1f011.hl → starResidual a1f011 h = 0 →
      3961 / 10000 < h ∧ h < 3962 / 10000 := sorry

end FloodLeanBenchmark1d2d.Stoker
