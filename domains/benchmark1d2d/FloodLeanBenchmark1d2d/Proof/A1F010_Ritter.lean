module

public import FloodLeanBenchmark1d2d.Spec.A1F010_Ritter
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! A1F-010 prover file for `Ritter`. Leaf lemmas first, then the frozen statements under their
frozen names. Derivatives are built as `HasDerivAt` facts in the similarity variable
`ξ = (x - x0)/t`; integrals use the antiderivative `-t (2 c0 - ξ)^3 / (27 g)`. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Ritter

-- ---- leaf lemmas

private lemma c0_sq (p : DamParams) (hp : p.Valid) : p.c0 ^ 2 = p.g * p.h0 := by
  unfold DamParams.c0
  rw [Real.sq_sqrt (mul_pos hp.hg hp.hh0).le]

private lemma c0_pos (p : DamParams) (hp : p.Valid) : 0 < p.c0 :=
  Real.sqrt_pos.mpr (mul_pos hp.hg hp.hh0)

/-- `x ↦ (x - x0)/t` has derivative `1/t`. -/
private lemma hasDerivAt_xi_x (x0 t x : ℝ) :
    HasDerivAt (fun y => (y - x0) / t) (1 / t) x := by
  simpa using ((hasDerivAt_id x).sub_const x0).div_const t

/-- `s ↦ (x - x0)/s` has derivative `-(x - x0)/t^2` at `t ≠ 0`. -/
private lemma hasDerivAt_xi_t (x0 x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s => (x - x0) / s) (-(x - x0) / t ^ 2) t := by
  have h := (hasDerivAt_inv ht).const_mul (x - x0)
  convert h using 1
  · ext s; simp [div_eq_mul_inv]
  · field_simp

private lemma hasDerivAt_depth_x (p : DamParams) (t x : ℝ) :
    HasDerivAt (fun y => fanDepth p t y)
      (2 * (2 * p.c0 - (x - p.x0) / t) * (-(1 / t)) / (9 * p.g)) x := by
  unfold fanDepth
  have h : HasDerivAt (fun y => (2 * p.c0 - (y - p.x0) / t) ^ 2 / (9 * p.g))
      ((2 : ℕ) * (2 * p.c0 - (x - p.x0) / t) ^ (2 - 1) * (-(1 / t)) / (9 * p.g)) x :=
    (((hasDerivAt_xi_x p.x0 t x).const_sub (2 * p.c0)).pow 2).div_const (9 * p.g)
  convert h using 1
  norm_num

private lemma hasDerivAt_vel_x (p : DamParams) (t x : ℝ) :
    HasDerivAt (fun y => fanVelocity p t y) (2 * (1 / t) / 3) x := by
  unfold fanVelocity
  exact (((hasDerivAt_xi_x p.x0 t x).add_const p.c0).const_mul 2).div_const 3

private lemma hasDerivAt_depth_t (p : DamParams) {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    HasDerivAt (fun s => fanDepth p s x)
      (2 * (2 * p.c0 - (x - p.x0) / t) * (-(-(x - p.x0) / t ^ 2)) / (9 * p.g)) t := by
  unfold fanDepth
  have h : HasDerivAt (fun s => (2 * p.c0 - (x - p.x0) / s) ^ 2 / (9 * p.g))
      ((2 : ℕ) * (2 * p.c0 - (x - p.x0) / t) ^ (2 - 1) * (-(-(x - p.x0) / t ^ 2)) / (9 * p.g)) t :=
    (((hasDerivAt_xi_t p.x0 x ht).const_sub (2 * p.c0)).pow 2).div_const (9 * p.g)
  convert h using 1
  norm_num

private lemma hasDerivAt_vel_t (p : DamParams) {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    HasDerivAt (fun s => fanVelocity p s x) (2 * (-(x - p.x0) / t ^ 2) / 3) t := by
  unfold fanVelocity
  exact (((hasDerivAt_xi_t p.x0 x ht).add_const p.c0).const_mul 2).div_const 3

/-- Antiderivative of the fan depth in `x`. -/
private lemma hasDerivAt_antideriv (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun z => -(t * (2 * p.c0 - (z - p.x0) / t) ^ 3 / (27 * p.g)))
      (fanDepth p t y) y := by
  have hg := hp.hg
  have ht0 : t ≠ 0 := ht.ne'
  have h : HasDerivAt (fun z => -(t * (2 * p.c0 - (z - p.x0) / t) ^ 3 / (27 * p.g)))
      (-(t * ((3 : ℕ) * (2 * p.c0 - (y - p.x0) / t) ^ (3 - 1) * (-(1 / t))) / (27 * p.g))) y :=
    (((((hasDerivAt_xi_x p.x0 t y).const_sub (2 * p.c0)).pow 3).const_mul t).div_const
      (27 * p.g)).neg
  convert h using 1
  unfold fanDepth
  norm_num
  field_simp
  ring

private lemma fan_integral (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    ∫ y in a..b, fanDepth p t y =
      (t * (2 * p.c0 - (a - p.x0) / t) ^ 3 / (27 * p.g)) -
        t * (2 * p.c0 - (b - p.x0) / t) ^ 3 / (27 * p.g) := by
  have hcont : Continuous (fun y => fanDepth p t y) := by
    unfold fanDepth; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hasDerivAt_antideriv p hp ht y) (hcont.intervalIntegrable a b)]
  ring

-- ---- frozen statements

theorem fan_mass (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => fanDepth p s x) t +
      deriv (fun y => fanDepth p t y * fanVelocity p t y) x = 0 := by
  have hg := hp.hg
  have ht0 : t ≠ 0 := ht.ne'
  have dX : HasDerivAt (fun y => fanDepth p t y * fanVelocity p t y)
      (2 * (2 * p.c0 - (x - p.x0) / t) * (-(1 / t)) / (9 * p.g) * fanVelocity p t x +
        fanDepth p t x * (2 * (1 / t) / 3)) x :=
    (hasDerivAt_depth_x p t x).mul (hasDerivAt_vel_x p t x)
  rw [(hasDerivAt_depth_t p ht0 x).deriv, dX.deriv]
  unfold fanDepth fanVelocity
  field_simp
  ring

theorem fan_momentum (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => fanDepth p s x * fanVelocity p s x) t +
      deriv (fun y => fanDepth p t y * fanVelocity p t y ^ 2 + p.g * fanDepth p t y ^ 2 / 2) x
        = 0 := by
  have hg := hp.hg
  have ht0 : t ≠ 0 := ht.ne'
  have dT : HasDerivAt (fun s => fanDepth p s x * fanVelocity p s x)
      (2 * (2 * p.c0 - (x - p.x0) / t) * (-(-(x - p.x0) / t ^ 2)) / (9 * p.g) *
          fanVelocity p t x + fanDepth p t x * (2 * (-(x - p.x0) / t ^ 2) / 3)) t :=
    (hasDerivAt_depth_t p ht0 x).mul (hasDerivAt_vel_t p ht0 x)
  have dV2 : HasDerivAt (fun y => fanVelocity p t y ^ 2)
      ((2 : ℕ) * fanVelocity p t x ^ (2 - 1) * (2 * (1 / t) / 3)) x :=
    (hasDerivAt_vel_x p t x).pow 2
  have dH2 : HasDerivAt (fun y => fanDepth p t y ^ 2)
      ((2 : ℕ) * fanDepth p t x ^ (2 - 1) *
        (2 * (2 * p.c0 - (x - p.x0) / t) * (-(1 / t)) / (9 * p.g))) x :=
    (hasDerivAt_depth_x p t x).pow 2
  have dX : HasDerivAt
      (fun y => fanDepth p t y * fanVelocity p t y ^ 2 + p.g * fanDepth p t y ^ 2 / 2)
      ((2 * (2 * p.c0 - (x - p.x0) / t) * (-(1 / t)) / (9 * p.g) * fanVelocity p t x ^ 2 +
          fanDepth p t x * ((2 : ℕ) * fanVelocity p t x ^ (2 - 1) * (2 * (1 / t) / 3))) +
        p.g * ((2 : ℕ) * fanDepth p t x ^ (2 - 1) *
          (2 * (2 * p.c0 - (x - p.x0) / t) * (-(1 / t)) / (9 * p.g))) / 2) x :=
    ((hasDerivAt_depth_x p t x).mul dV2).add ((dH2.const_mul p.g).div_const 2)
  rw [dT.deriv, dX.deriv]
  unfold fanDepth fanVelocity
  norm_num
  field_simp
  ring

theorem ritter_eq_fan (p : DamParams) (hp : p.Valid) {t x : ℝ} (ht : 0 < t)
    (hl : p.x0 - p.c0 * t ≤ x) (hr : x ≤ p.x0 + 2 * p.c0 * t) :
    ritterDepth p t x = fanDepth p t x ∧ ritterVelocity p t x = fanVelocity p t x := by
  unfold ritterDepth ritterVelocity
  have hnl : ¬ x < p.x0 - p.c0 * t := not_lt.mpr hl
  have _ := And.intro hp ht
  simp only [hnl, hr, ite_false, ite_true, and_self]

theorem fan_tail (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) :
    fanDepth p t (p.x0 - p.c0 * t) = p.h0 ∧ fanVelocity p t (p.x0 - p.c0 * t) = 0 := by
  have ht0 : t ≠ 0 := ht.ne'
  have hg := hp.hg
  have hc := c0_sq p hp
  unfold fanDepth fanVelocity
  constructor
  · field_simp
    nlinarith [hc]
  · field_simp
    ring

theorem fan_front (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) :
    fanDepth p t (p.x0 + 2 * p.c0 * t) = 0 ∧
      fanVelocity p t (p.x0 + 2 * p.c0 * t) = 2 * p.c0 := by
  have _ := hp
  have ht0 : t ≠ 0 := ht.ne'
  unfold fanDepth fanVelocity
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem fan_riemann_invariant (p : DamParams) (hp : p.Valid) {t x : ℝ} (ht : 0 < t)
    (hr : x ≤ p.x0 + 2 * p.c0 * t) :
    fanVelocity p t x + 2 * Real.sqrt (p.g * fanDepth p t x) = 2 * p.c0 := by
  have hg := hp.hg
  have hnn : 0 ≤ 2 * p.c0 - (x - p.x0) / t := by
    rw [sub_nonneg, div_le_iff₀ ht]; linarith
  have hsq : p.g * fanDepth p t x = ((2 * p.c0 - (x - p.x0) / t) / 3) ^ 2 := by
    unfold fanDepth; field_simp; ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  unfold fanVelocity
  ring

theorem fan_volume_beyond (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y in x..(p.x0 + 2 * p.c0 * t), fanDepth p t y =
      t * (2 * p.c0 - (x - p.x0) / t) ^ 3 / (27 * p.g) := by
  have ht0 : t ≠ 0 := ht.ne'
  rw [fan_integral p hp ht]
  have : 2 * p.c0 - (p.x0 + 2 * p.c0 * t - p.x0) / t = 0 := by field_simp; ring
  rw [this]
  ring

theorem fan_volume_front (p : DamParams) (hp : p.Valid) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (∫ y in p.x0..(p.x0 + 2 * p.c0 * t), fanDepth p t y) = 8 * t * p.c0 ^ 3 / (27 * p.g) ∧
      ∫ y in (p.x0 + 2 * p.c0 * t * (1 - a))..(p.x0 + 2 * p.c0 * t), fanDepth p t y =
        a ^ 3 * (8 * t * p.c0 ^ 3 / (27 * p.g)) := by
  have ht0 : t ≠ 0 := ht.ne'
  have hg := hp.hg
  constructor
  · rw [fan_volume_beyond p hp ht]
    field_simp
    ring
  · rw [fan_volume_beyond p hp ht]
    have : 2 * p.c0 - (p.x0 + 2 * p.c0 * t * (1 - a) - p.x0) / t = 2 * p.c0 * a := by
      field_simp; ring
    rw [this]
    field_simp
    ring

theorem a1f010_fronts :
    a1f010.Valid ∧
      13758500 / 10000 < a1f010.x0 + 2 * a1f010.c0 * 60 ∧
      a1f010.x0 + 2 * a1f010.c0 * 60 < 13758600 / 10000 ∧
      ∀ a : ℝ, 0 < a → a ^ 3 = 1 / 20 →
        12373800 / 10000 < a1f010.x0 + 2 * a1f010.c0 * 60 * (1 - a) ∧
        a1f010.x0 + 2 * a1f010.c0 * 60 * (1 - a) < 12373900 / 10000 := by
  have hc : a1f010.c0 = Real.sqrt (981 / 100) := by
    unfold DamParams.c0 a1f010; norm_num
  have lo : (3132091 : ℝ) / 1000000 < Real.sqrt (981 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hi : Real.sqrt (981 / 100) < 3132093 / 1000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hx0 : a1f010.x0 = 1000 := rfl
  refine ⟨⟨by norm_num [a1f010], by norm_num [a1f010]⟩, ?_, ?_, ?_⟩
  · rw [hc, hx0]; linarith
  · rw [hc, hx0]; linarith
  · intro a ha ha3
    -- 0.368403 < a < 0.368404, from the cube.
    have alo : (368403 : ℝ) / 1000000 < a := by
      by_contra h
      have h := not_lt.mp h
      have : a ^ 3 ≤ ((368403 : ℝ) / 1000000) ^ 3 := by
        apply pow_le_pow_left₀ ha.le h
      norm_num at this
      linarith
    have ahi : a < (368404 : ℝ) / 1000000 := by
      by_contra h
      have h := not_lt.mp h
      have : ((368404 : ℝ) / 1000000) ^ 3 ≤ a ^ 3 := by
        apply pow_le_pow_left₀ (by norm_num) h
      norm_num at this
      linarith
    rw [hc, hx0]
    constructor <;> nlinarith [mul_lt_mul_of_pos_left lo (show (0:ℝ) < 1 by norm_num)]

end FloodLeanBenchmark1d2d.Ritter
