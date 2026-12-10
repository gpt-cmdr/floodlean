module

public import FloodLeanBenchmark1d2d.Spec.A2A001_Thacker
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! A2A-001 prover file for `Thacker`. Leaf lemmas first, then the frozen statements under their
frozen names. Mass needs no relation between `ω` and the parameters; momentum needs
`ω^2 = 2 g h0 / L^2`. Every derivative is built as a `HasDerivAt` fact. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Thacker

-- ---- leaf lemmas

private lemma hd_cos (w t : ℝ) :
    HasDerivAt (fun s => Real.cos (w * s)) (-Real.sin (w * t) * w) t := by
  have h : HasDerivAt (fun s => Real.cos (w * s)) (-Real.sin (w * t) * (w * 1)) t :=
    (Real.hasDerivAt_cos (w * t)).comp t ((hasDerivAt_id t).const_mul w)
  simpa using h

private lemma hd_sin (w t : ℝ) :
    HasDerivAt (fun s => Real.sin (w * s)) (Real.cos (w * t) * w) t := by
  have h : HasDerivAt (fun s => Real.sin (w * s)) (Real.cos (w * t) * (w * 1)) t :=
    (Real.hasDerivAt_sin (w * t)).comp t ((hasDerivAt_id t).const_mul w)
  simpa using h

private lemma omega_pos (p : BowlParams) (hp : p.Valid) : 0 < p.omega := by
  unfold BowlParams.omega
  have := hp.hg; have := hp.hh0; have := hp.hL
  positivity

private lemma omega_sq (p : BowlParams) (hp : p.Valid) :
    p.omega ^ 2 = 2 * p.g * p.h0 / p.L ^ 2 := by
  unfold BowlParams.omega
  have := hp.hg; have := hp.hh0
  rw [div_pow, Real.sq_sqrt (by positivity)]

/-- Time derivative of the depth. -/
private lemma hd_depth_t (p : BowlParams) (t x y : ℝ) :
    HasDerivAt (fun s => depth p s x y)
      (p.eta * p.h0 / p.L ^ 2 * (2 * x * (-Real.sin (p.omega * t) * p.omega) -
        p.eta * (2 * Real.cos (p.omega * t) * (-Real.sin (p.omega * t) * p.omega)))) t := by
  have hc := hd_cos p.omega t
  have h : HasDerivAt (fun s => p.eta * p.h0 / p.L ^ 2 *
      (2 * x * Real.cos (p.omega * s) - p.eta * Real.cos (p.omega * s) ^ 2) - bed p x y)
      (p.eta * p.h0 / p.L ^ 2 * (2 * x * (-Real.sin (p.omega * t) * p.omega) -
        p.eta * ((2 : ℕ) * Real.cos (p.omega * t) ^ (2 - 1) *
          (-Real.sin (p.omega * t) * p.omega)))) t :=
    (((hc.const_mul (2 * x)).sub ((hc.pow 2).const_mul p.eta)).const_mul
      (p.eta * p.h0 / p.L ^ 2)).sub_const (bed p x y)
  unfold depth surface
  convert h using 1
  norm_num

/-- x-derivative of the depth. -/
private lemma hd_depth_x (p : BowlParams) (t x y : ℝ) :
    HasDerivAt (fun x' => depth p t x' y)
      (p.eta * p.h0 / p.L ^ 2 * (2 * Real.cos (p.omega * t)) - p.h0 * (2 * x / p.L ^ 2)) x := by
  have hx : HasDerivAt (fun x' : ℝ => x') 1 x := hasDerivAt_id x
  have h : HasDerivAt (fun x' => p.eta * p.h0 / p.L ^ 2 *
      (2 * x' * Real.cos (p.omega * t) - p.eta * Real.cos (p.omega * t) ^ 2) -
        p.h0 * ((x' ^ 2 + y ^ 2) / p.L ^ 2 - 1))
      (p.eta * p.h0 / p.L ^ 2 * ((2 * 1) * Real.cos (p.omega * t)) -
        p.h0 * ((2 : ℕ) * x ^ (2 - 1) * 1 / p.L ^ 2)) x :=
    ((((hx.const_mul 2).mul_const (Real.cos (p.omega * t))).sub_const
        (p.eta * Real.cos (p.omega * t) ^ 2)).const_mul (p.eta * p.h0 / p.L ^ 2)).sub
      ((((hx.pow 2).add_const (y ^ 2)).div_const (p.L ^ 2)).sub_const 1 |>.const_mul p.h0)
  unfold depth surface bed
  convert h using 1
  norm_num

/-- y-derivative of the depth. -/
private lemma hd_depth_y (p : BowlParams) (t x y : ℝ) :
    HasDerivAt (fun y' => depth p t x y') (-(p.h0 * (2 * y / p.L ^ 2))) y := by
  have hy : HasDerivAt (fun y' : ℝ => y') 1 y := hasDerivAt_id y
  have h : HasDerivAt (fun y' => surface p t x - p.h0 * ((x ^ 2 + y' ^ 2) / p.L ^ 2 - 1))
      (0 - p.h0 * ((2 : ℕ) * y ^ (2 - 1) * 1 / p.L ^ 2)) y :=
    (hasDerivAt_const y (surface p t x)).sub
      ((((hy.pow 2).const_add (x ^ 2)).div_const (p.L ^ 2)).sub_const 1 |>.const_mul p.h0)
  unfold depth bed
  convert h using 1
  norm_num

private lemma hd_bed_x (p : BowlParams) (x y : ℝ) :
    HasDerivAt (fun x' => bed p x' y) (p.h0 * (2 * x / p.L ^ 2)) x := by
  have hx : HasDerivAt (fun x' : ℝ => x') 1 x := hasDerivAt_id x
  have h : HasDerivAt (fun x' => p.h0 * ((x' ^ 2 + y ^ 2) / p.L ^ 2 - 1))
      (p.h0 * ((2 : ℕ) * x ^ (2 - 1) * 1 / p.L ^ 2)) x :=
    ((((hx.pow 2).add_const (y ^ 2)).div_const (p.L ^ 2)).sub_const 1).const_mul p.h0
  unfold bed
  convert h using 1
  norm_num

private lemma hd_bed_y (p : BowlParams) (x y : ℝ) :
    HasDerivAt (fun y' => bed p x y') (p.h0 * (2 * y / p.L ^ 2)) y := by
  have hy : HasDerivAt (fun y' : ℝ => y') 1 y := hasDerivAt_id y
  have h : HasDerivAt (fun y' => p.h0 * ((x ^ 2 + y' ^ 2) / p.L ^ 2 - 1))
      (p.h0 * ((2 : ℕ) * y ^ (2 - 1) * 1 / p.L ^ 2)) y :=
    ((((hy.pow 2).const_add (x ^ 2)).div_const (p.L ^ 2)).sub_const 1).const_mul p.h0
  unfold bed
  convert h using 1
  norm_num

private lemma hd_velocity (p : BowlParams) (t : ℝ) :
    HasDerivAt (fun s => velocity p s)
      (-p.eta * p.omega * (Real.cos (p.omega * t) * p.omega)) t := by
  unfold velocity
  exact (hd_sin p.omega t).const_mul (-p.eta * p.omega)

-- ---- frozen statements

theorem thacker_mass (p : BowlParams) (hp : p.Valid) (t x y : ℝ) :
    deriv (fun s => depth p s x y) t + deriv (fun x' => depth p t x' y * velocity p t) x = 0 := by
  have _ := hp
  rw [(hd_depth_t p t x y).deriv, ((hd_depth_x p t x y).mul_const (velocity p t)).deriv]
  unfold velocity
  ring

theorem thacker_momentum_x (p : BowlParams) (hp : p.Valid) (t x y : ℝ) :
    deriv (fun s => depth p s x y * velocity p s) t +
      deriv (fun x' => depth p t x' y * velocity p t ^ 2 + p.g * depth p t x' y ^ 2 / 2) x =
        -(p.g * depth p t x y * deriv (fun x' => bed p x' y) x) := by
  have hw := omega_sq p hp
  have dT : HasDerivAt (fun s => depth p s x y * velocity p s) _ t :=
    (hd_depth_t p t x y).mul (hd_velocity p t)
  have dH2 : HasDerivAt (fun x' => depth p t x' y ^ 2)
      (2 * depth p t x y * (p.eta * p.h0 / p.L ^ 2 * (2 * Real.cos (p.omega * t)) -
        p.h0 * (2 * x / p.L ^ 2))) x := by
    have := (hd_depth_x p t x y).pow 2
    convert this using 1; norm_num
  have dX : HasDerivAt
      (fun x' => depth p t x' y * velocity p t ^ 2 + p.g * depth p t x' y ^ 2 / 2) _ x :=
    ((hd_depth_x p t x y).mul_const (velocity p t ^ 2)).add ((dH2.const_mul p.g).div_const 2)
  rw [dT.deriv, dX.deriv, (hd_bed_x p x y).deriv]
  have i : p.eta * p.h0 / p.L ^ 2 * (2 * x * (-Real.sin (p.omega * t) * p.omega) -
        p.eta * (2 * Real.cos (p.omega * t) * (-Real.sin (p.omega * t) * p.omega))) +
      (p.eta * p.h0 / p.L ^ 2 * (2 * Real.cos (p.omega * t)) - p.h0 * (2 * x / p.L ^ 2)) *
        velocity p t = 0 := by
    unfold velocity; ring
  have ii : -p.eta * p.omega * (Real.cos (p.omega * t) * p.omega) +
      p.g * ((p.eta * p.h0 / p.L ^ 2 * (2 * Real.cos (p.omega * t)) - p.h0 * (2 * x / p.L ^ 2)) +
        p.h0 * (2 * x / p.L ^ 2)) = 0 := by
    linear_combination (-p.eta * Real.cos (p.omega * t)) * hw
  linear_combination (velocity p t) * i + (depth p t x y) * ii

theorem thacker_momentum_y (p : BowlParams) (hp : p.Valid) (t x y : ℝ) :
    deriv (fun y' => p.g * depth p t x y' ^ 2 / 2) y =
      -(p.g * depth p t x y * deriv (fun y' => bed p x y') y) := by
  have _ := hp
  have h : HasDerivAt (fun y' => p.g * depth p t x y' ^ 2 / 2)
      (p.g * ((2 : ℕ) * depth p t x y ^ (2 - 1) * (-(p.h0 * (2 * y / p.L ^ 2)))) / 2) y :=
    (((hd_depth_y p t x y).pow 2).const_mul p.g).div_const 2
  rw [h.deriv, (hd_bed_y p x y).deriv]
  norm_num
  ring

theorem thacker_wet_iff (p : BowlParams) (hp : p.Valid) (t x y : ℝ) :
    0 < depth p t x y ↔ (x - p.eta * Real.cos (p.omega * t)) ^ 2 + y ^ 2 < p.L ^ 2 := by
  have hL := hp.hL
  have hh := hp.hh0
  have e : depth p t x y =
      p.h0 / p.L ^ 2 * (p.L ^ 2 - ((x - p.eta * Real.cos (p.omega * t)) ^ 2 + y ^ 2)) := by
    unfold depth surface bed
    field_simp
    ring
  rw [e]
  have hk : 0 < p.h0 / p.L ^ 2 := by positivity
  constructor
  · intro h
    have := (pos_iff_pos_of_mul_pos h).mp hk
    linarith
  · intro h
    exact mul_pos hk (by linarith)

theorem thacker_periodic (p : BowlParams) (hp : p.Valid) (t x y : ℝ) :
    depth p (t + 2 * Real.pi / p.omega) x y = depth p t x y ∧
      velocity p (t + 2 * Real.pi / p.omega) = velocity p t := by
  have hw := (omega_pos p hp).ne'
  have e : p.omega * (t + 2 * Real.pi / p.omega) = p.omega * t + 2 * Real.pi := by
    field_simp
  unfold depth surface velocity
  rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact ⟨rfl, rfl⟩

theorem thackerV1_momentum (p : BowlParams) (hp : p.Valid) (t x : ℝ) :
    deriv (velocityV1 p) t + p.g * deriv (fun x' => surfaceV1 p t x') x = 0 := by
  have hw : p.omegaV1 ≠ 0 := by
    unfold BowlParams.omegaV1
    have := hp.hg; have := hp.hh0; have := hp.hL
    positivity
  have hL := hp.hL.ne'
  have dU : HasDerivAt (velocityV1 p)
      (-(p.g * p.eta / (p.omegaV1 * p.L)) * (Real.cos (p.omegaV1 * t) * p.omegaV1)) t := by
    unfold velocityV1
    exact (hd_sin p.omegaV1 t).const_mul _
  have dZ : HasDerivAt (fun x' => surfaceV1 p t x')
      (p.eta / p.L * 1 * Real.cos (p.omegaV1 * t)) x := by
    unfold surfaceV1
    exact (((hasDerivAt_id x).const_mul (p.eta / p.L)).mul_const (Real.cos (p.omegaV1 * t)))
  rw [dU.deriv, dZ.deriv]
  field_simp
  ring

theorem thackerV1_mass_fails (p : BowlParams) (hp : p.Valid) :
    ∃ t x y : ℝ, deriv (fun s => depthV1 p s x y) t +
      deriv (fun x' => depthV1 p t x' y * velocityV1 p t) x ≠ 0 := by
  have hg := hp.hg
  have hh := hp.hh0
  have hL := hp.hL
  have he := hp.heta
  have w0 : 0 < p.omegaV1 := by unfold BowlParams.omegaV1; positivity
  have wsq : p.omegaV1 ^ 2 = 8 * p.g * p.h0 / p.L ^ 2 := by
    unfold BowlParams.omegaV1; rw [div_pow, Real.sq_sqrt (by positivity)]
  refine ⟨Real.pi / 2 / p.omegaV1, p.L, 0, ?_⟩
  set t := Real.pi / 2 / p.omegaV1 with ht
  have wt : p.omegaV1 * t = Real.pi / 2 := by rw [ht]; field_simp
  have dT : HasDerivAt (fun s => depthV1 p s p.L 0)
      (p.eta / p.L * p.L * (-Real.sin (p.omegaV1 * t) * p.omegaV1)) t := by
    unfold depthV1 surfaceV1
    exact ((hd_cos p.omegaV1 t).const_mul (p.eta / p.L * p.L)).sub_const _
  have hx : HasDerivAt (fun x' : ℝ => x') 1 p.L := hasDerivAt_id p.L
  have dX : HasDerivAt (fun x' => depthV1 p t x' 0)
      (p.eta / p.L * 1 * Real.cos (p.omegaV1 * t) -
        p.h0 * ((2 : ℕ) * p.L ^ (2 - 1) * 1 / p.L ^ 2)) p.L := by
    unfold depthV1 surfaceV1 bed
    exact ((hx.const_mul (p.eta / p.L)).mul_const _).sub
      ((((hx.pow 2).add_const (0 ^ 2)).div_const (p.L ^ 2)).sub_const 1 |>.const_mul p.h0)
  rw [dT.deriv, (dX.mul_const (velocityV1 p t)).deriv]
  unfold velocityV1
  rw [wt, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num
  field_simp
  -- the residual is -6 g h0 eta / (L^2 ω1) ≠ 0
  intro h
  have : p.omegaV1 ^ 2 * p.L ^ 2 = 8 * p.g * p.h0 := by rw [wsq]; field_simp
  nlinarith [mul_pos (mul_pos hg hh) he, mul_pos w0 hL]

theorem a2a001_omega :
    a2a001.Valid ∧ 14007 / 10000 < a2a001.omega ∧ a2a001.omega < 14008 / 10000 := by
  have e : a2a001.omega = Real.sqrt (2 * (981 / 100) * (1 / 10)) := by
    unfold BowlParams.omega a2a001; simp
  refine ⟨⟨by norm_num [a2a001], by norm_num [a2a001], by norm_num [a2a001],
    by norm_num [a2a001]⟩, ?_, ?_⟩ <;> rw [e]
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end FloodLeanBenchmark1d2d.Thacker
