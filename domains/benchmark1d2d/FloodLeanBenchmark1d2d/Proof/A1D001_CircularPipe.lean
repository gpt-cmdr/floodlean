module

public import FloodLeanBenchmark1d2d.Spec.A1D001_CircularPipe
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.IntermediateValue

/-! A1D-001 prover file for `CircularPipe`. The cube of `A (A/P)^(2/3)` is `A^5/P^2`, a constant
times `G θ = (θ − sin θ)^5 / θ^2`, and `G' = (θ − sin θ)^4 f θ / θ^3` with
`f θ = 3θ − 5θ cos θ + 2 sin θ > 0` on `(0, 5π/3)`. Leaf lemmas first, then the frozen
statements under their frozen names. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.CircularPipe

open Real Set

-- ---- leaf lemmas: the angle function

/-- `f θ = 3θ − 5θ cos θ + 2 sin θ`. -/
def fcrit (x : ℝ) : ℝ := 3 * x - 5 * x * cos x + 2 * sin x

/-- `G θ = (θ − sin θ)^5 / θ^2`. -/
def G (x : ℝ) : ℝ := (x - sin x) ^ 5 / x ^ 2

theorem fcrit_hasDerivAt (x : ℝ) :
    HasDerivAt fcrit (3 - 3 * cos x + 5 * x * sin x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * x) 3 x := by
    simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => 5 * x * cos x) (5 * 1 * cos x + 5 * x * (-sin x)) x :=
    ((hasDerivAt_id x).const_mul (5 : ℝ)).mul (hasDerivAt_cos x)
  have h3 : HasDerivAt (fun x : ℝ => 2 * sin x) (2 * cos x) x := (hasDerivAt_sin x).const_mul 2
  have h := (h1.sub h2).add h3
  have e : 3 - 3 * cos x + 5 * x * sin x = 3 - (5 * 1 * cos x + 5 * x * (-sin x)) + 2 * cos x := by
    ring
  rw [e]
  exact h

theorem fcrit_pos_small (x : ℝ) (h0 : 0 < x) (h1 : x ≤ π) : 0 < fcrit x := by
  have hmono : StrictMonoOn fcrit (Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 π) ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x => (fcrit_hasDerivAt x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(fcrit_hasDerivAt x).deriv]
      have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
      have hc := cos_le_one x
      nlinarith [mul_pos hx.1 hs]
  have := hmono ⟨le_rfl, pi_pos.le⟩ ⟨h0.le, h1⟩ h0
  simpa [fcrit] using this

theorem fcrit_pos (x : ℝ) (h0 : 0 < x) (h1 : x < 5 * π / 3) : 0 < fcrit x := by
  have hp1 := pi_gt_three
  have hp2 := pi_lt_d2
  have hs := neg_one_le_sin x
  rcases le_or_gt x π with hx | hx
  · exact fcrit_pos_small x h0 hx
  rcases le_or_gt x (9 / 2) with hx2 | hx2
  · have hc : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    unfold fcrit
    nlinarith [mul_nonneg h0.le (neg_nonneg.mpr hc)]
  · have hc : cos x ≤ 1 / 2 := by
      rw [← cos_two_pi_sub, ← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    unfold fcrit
    nlinarith [mul_le_mul_of_nonneg_left hc h0.le]

theorem G_hasDerivAt (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt G ((x - sin x) ^ 4 * fcrit x / x ^ 3) x := by
  have hf : HasDerivAt (fun x : ℝ => x - sin x) (1 - cos x) x := (hasDerivAt_id x).sub (hasDerivAt_sin x)
  have hg : HasDerivAt (fun x : ℝ => x ^ 2) (↑2 * x ^ (2 - 1) * 1) x := (hasDerivAt_id x).pow 2
  have h := (hf.pow 5).div hg (pow_ne_zero 2 hx)
  have e : (x - sin x) ^ 4 * fcrit x / x ^ 3 =
      (↑5 * (x - sin x) ^ (5 - 1) * (1 - cos x) * x ^ 2 - (x - sin x) ^ 5 * (↑2 * x ^ (2 - 1) * 1)) /
        (x ^ 2) ^ 2 := by
    unfold fcrit; field_simp; ring
  rw [e]
  exact h

theorem G_strictMonoOn : StrictMonoOn G (Ioc 0 (5 * π / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 _) ?_ ?_
  · intro x hx
    exact (G_hasDerivAt x hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(G_hasDerivAt x hx.1.ne').deriv]
    have h1 := sin_lt hx.1
    have h2 := fcrit_pos x hx.1 hx.2
    have h3 : 0 < x - sin x := by linarith
    have h4 := hx.1
    positivity

-- ---- leaf lemmas: depth to angle

theorem yMono_lt (p : PipeParams) (hp : p.Valid) : yMono p.D < p.D := by
  have h3 : sqrt 3 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have := hp.hD
  unfold yMono; nlinarith

theorem yMono_pos (p : PipeParams) (hp : p.Valid) : 0 < yMono p.D := by
  have := hp.hD; unfold yMono; positivity

theorem theta_strictMonoOn (p : PipeParams) (hp : p.Valid) :
    StrictMonoOn (theta p.D) (Icc 0 p.D) := by
  have hD := hp.hD
  intro y₁ h₁ y₂ h₂ h12
  unfold theta
  have hm : ∀ y ∈ Icc 0 p.D, 1 - 2 * y / p.D ∈ Icc (-1 : ℝ) 1 := by
    intro y hy
    have : y / p.D ≤ 1 := (div_le_one hD).mpr hy.2
    have : 0 ≤ y / p.D := div_nonneg hy.1 hD.le
    constructor <;> [skip; skip] <;> rw [mul_div_assoc] <;> linarith
  have hlt : 1 - 2 * y₂ / p.D < 1 - 2 * y₁ / p.D := by
    have : y₁ / p.D < y₂ / p.D := div_lt_div_of_pos_right h12 hD
    rw [mul_div_assoc, mul_div_assoc]; linarith
  have := strictAntiOn_arccos (hm y₂ h₂) (hm y₁ h₁) hlt
  linarith

theorem theta_zero (D : ℝ) : theta D 0 = 0 := by simp [theta]

theorem theta_yMono' (p : PipeParams) (hp : p.Valid) : theta p.D (yMono p.D) = 5 * π / 3 := by
  have hD := hp.hD
  have e : 1 - 2 * yMono p.D / p.D = -(sqrt 3 / 2) := by
    unfold yMono; field_simp; ring
  unfold theta
  rw [e, arccos_neg, ← cos_pi_div_six, arccos_cos (by positivity) (by linarith [pi_pos])]
  ring

theorem theta_pos (p : PipeParams) (hp : p.Valid) (y : ℝ) (hy : y ∈ Ioc 0 (yMono p.D)) :
    0 < theta p.D y := by
  have hsub : Icc 0 (yMono p.D) ⊆ Icc 0 p.D := Icc_subset_Icc le_rfl (yMono_lt p hp).le
  have := theta_strictMonoOn p hp ⟨le_rfl, hp.hD.le⟩ (hsub ⟨hy.1.le, hy.2⟩) hy.1
  rwa [theta_zero] at this

theorem theta_le (p : PipeParams) (hp : p.Valid) (y : ℝ) (hy : y ∈ Icc 0 (yMono p.D)) :
    theta p.D y ≤ 5 * π / 3 := by
  have hsub : Icc 0 (yMono p.D) ⊆ Icc 0 p.D := Icc_subset_Icc le_rfl (yMono_lt p hp).le
  rw [← theta_yMono' p hp]
  exact (theta_strictMonoOn p hp).monotoneOn (hsub hy)
    (hsub ⟨(yMono_pos p hp).le, le_rfl⟩) hy.2

-- ---- leaf lemmas: the flow through its cube

theorem cube_eq (a q : ℝ) (ha : 0 ≤ a) (hq : 0 < q) :
    (a * (a / q) ^ ((2 : ℝ) / 3)) ^ 3 = a ^ 5 / q ^ 2 := by
  have h : ((a / q) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (a / q) ^ 2 := by
    rw [← Real.rpow_mul_natCast (div_nonneg ha hq.le)]; norm_num
  rw [mul_pow, h, div_pow]
  field_simp

/-- The flow as a function of the angle (without `√S / n`). -/
def phi (D x : ℝ) : ℝ :=
  D ^ 2 * (x - sin x) / 8 * ((D ^ 2 * (x - sin x) / 8) / (D * x / 2)) ^ ((2 : ℝ) / 3)

theorem flow_eq (p : PipeParams) (y : ℝ) :
    manningFlow p y = phi p.D (theta p.D y) * sqrt p.S / p.n := rfl

theorem phi_nonneg (D x : ℝ) (hD : 0 < D) (hx : 0 ≤ x) : 0 ≤ phi D x := by
  have : 0 ≤ x - sin x := by
    rcases hx.eq_or_lt with h | h
    · rw [← h]; simp
    · linarith [sin_lt h]
  unfold phi; positivity

theorem phi_cube (D x : ℝ) (hD : 0 < D) (hx : 0 < x) :
    phi D x ^ 3 = D ^ 8 / 8192 * G x := by
  have : 0 ≤ x - sin x := by linarith [sin_lt hx]
  unfold phi
  rw [cube_eq _ _ (by positivity) (by positivity), G]
  field_simp
  ring

theorem phi_strictMonoOn (D : ℝ) (hD : 0 < D) : StrictMonoOn (phi D) (Icc 0 (5 * π / 3)) := by
  intro x₁ h₁ x₂ h₂ h12
  have hx2 : 0 < x₂ := lt_of_le_of_lt h₁.1 h12
  have hn1 := phi_nonneg D x₁ hD h₁.1
  rcases h₁.1.eq_or_lt with h0 | h0
  · rw [← h0]
    have : phi D 0 = 0 := by simp [phi]
    rw [this]
    have hc : 0 < phi D x₂ ^ 3 := by
      rw [phi_cube D x₂ hD hx2, G]
      have := sin_lt hx2
      have : 0 < x₂ - sin x₂ := by linarith
      positivity
    by_contra h; push Not at h
    have : phi D x₂ = 0 := le_antisymm h (phi_nonneg D x₂ hD hx2.le)
    rw [this] at hc; norm_num at hc
  · have hG := G_strictMonoOn ⟨h0, h₁.2⟩ ⟨hx2, h₂.2⟩ h12
    have hc : phi D x₁ ^ 3 < phi D x₂ ^ 3 := by
      rw [phi_cube D x₁ hD h0, phi_cube D x₂ hD hx2]
      have : 0 < D ^ 8 / 8192 := by positivity
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 3 (phi_nonneg D x₂ hD hx2.le) hc

-- ---- frozen statements

theorem theta_yMono (p : PipeParams) (hp : p.Valid) : theta p.D (yMono p.D) = 5 * Real.pi / 3 :=
  theta_yMono' p hp

theorem flow_strictMonoOn (p : PipeParams) (hp : p.Valid) :
    StrictMonoOn (manningFlow p) (Set.Icc 0 (yMono p.D)) := by
  have hsub : Icc 0 (yMono p.D) ⊆ Icc 0 p.D := Icc_subset_Icc le_rfl (yMono_lt p hp).le
  intro y₁ h₁ y₂ h₂ h12
  have ht := theta_strictMonoOn p hp (hsub h₁) (hsub h₂) h12
  have ht1 : theta p.D y₁ ∈ Icc 0 (5 * π / 3) :=
    ⟨by unfold theta; have := arccos_nonneg (1 - 2 * y₁ / p.D); linarith, theta_le p hp y₁ h₁⟩
  have ht2 : theta p.D y₂ ∈ Icc 0 (5 * π / 3) :=
    ⟨by unfold theta; have := arccos_nonneg (1 - 2 * y₂ / p.D); linarith, theta_le p hp y₂ h₂⟩
  have hphi := phi_strictMonoOn p.D hp.hD ht1 ht2 ht
  rw [flow_eq, flow_eq]
  have : 0 < sqrt p.S / p.n := div_pos (sqrt_pos.mpr hp.hS) hp.hn
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_right hphi this

theorem normal_depth_unique (p : PipeParams) (hp : p.Valid) (y₁ y₂ : ℝ)
    (h₁ : y₁ ∈ Set.Icc 0 (yMono p.D)) (h₂ : y₂ ∈ Set.Icc 0 (yMono p.D))
    (h : manningFlow p y₁ = manningFlow p y₂) : y₁ = y₂ :=
  (flow_strictMonoOn p hp).injOn h₁ h₂ h

-- ---- the A1D-001 case

theorem a1d001_valid : a1d001.Valid := ⟨by norm_num [a1d001], by norm_num [a1d001],
  by norm_num [a1d001]⟩

/-- Sixth power of the flow, free of roots. -/
theorem flow_sixth (y : ℝ) (hx : 0 < theta 1 y) :
    manningFlow a1d001 y ^ 6 = (G (theta 1 y) / 8192) ^ 2 * (1 / 500) ^ 3 / (13 / 1000) ^ 6 := by
  rw [flow_eq]
  have hc := phi_cube 1 (theta 1 y) one_pos hx
  have hs : sqrt (1 / 500 : ℝ) ^ 6 = (1 / 500) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_sqrt (by norm_num)]
  simp only [a1d001]
  rw [div_pow, mul_pow, hs, show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hc]
  norm_num
  ring

theorem G_nonneg (x : ℝ) (hx : 0 < x) : 0 ≤ G x := by
  have := sin_lt hx
  have : 0 ≤ x - sin x := by linarith
  unfold G; positivity

theorem flow_nonneg (y : ℝ) (hx : 0 ≤ theta 1 y) : 0 ≤ manningFlow a1d001 y := by
  rw [flow_eq]
  have := phi_nonneg a1d001.D (theta 1 y) one_pos hx
  have : 0 < sqrt a1d001.S / a1d001.n := div_pos (sqrt_pos.mpr a1d001_valid.hS) a1d001_valid.hn
  rw [mul_div_assoc]; exact mul_nonneg (by assumption) this.le

theorem flow_lt_of (y c g0 : ℝ) (hx : 0 < theta 1 y) (hG : G (theta 1 y) ≤ g0) (hc : 0 < c)
    (hnum : (g0 / 8192) ^ 2 * (1 / 500) ^ 3 / (13 / 1000) ^ 6 < c ^ 6) :
    manningFlow a1d001 y < c := by
  apply lt_of_pow_lt_pow_left₀ 6 hc.le
  rw [flow_sixth y hx]
  have := G_nonneg _ hx
  calc (G (theta 1 y) / 8192) ^ 2 * (1 / 500) ^ 3 / (13 / 1000) ^ 6
      ≤ (g0 / 8192) ^ 2 * (1 / 500) ^ 3 / (13 / 1000) ^ 6 := by gcongr
    _ < c ^ 6 := hnum

theorem flow_gt_of (y c g0 : ℝ) (hx : 0 < theta 1 y) (hG : g0 ≤ G (theta 1 y)) (hg0 : 0 ≤ g0)
    (hnum : c ^ 6 < (g0 / 8192) ^ 2 * (1 / 500) ^ 3 / (13 / 1000) ^ 6) :
    c < manningFlow a1d001 y := by
  rcases lt_or_ge c 0 with hc | hc
  · exact lt_of_lt_of_le hc (flow_nonneg y hx.le)
  apply lt_of_pow_lt_pow_left₀ 6 (flow_nonneg y hx.le)
  rw [flow_sixth y hx]
  calc c ^ 6 < (g0 / 8192) ^ 2 * (1 / 500) ^ 3 / (13 / 1000) ^ 6 := hnum
    _ ≤ (G (theta 1 y) / 8192) ^ 2 * (1 / 500) ^ 3 / (13 / 1000) ^ 6 := by gcongr

theorem sqrt3_bounds : (17320 / 10000 : ℝ) < sqrt 3 ∧ sqrt 3 < 17321 / 10000 :=
  ⟨by rw [lt_sqrt (by norm_num)]; norm_num, by rw [sqrt_lt' (by norm_num)]; norm_num⟩

theorem arccos_half : arccos (1 / 2) = π / 3 := by
  rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]

theorem theta_quarter : theta 1 (1 / 4) = 2 * π / 3 := by
  unfold theta; norm_num [arccos_half]; ring

theorem theta_half : theta 1 (1 / 2) = π := by
  unfold theta; rw [show (1 : ℝ) - 2 * (1 / 2) / 1 = 0 by norm_num, arccos_zero]; ring

theorem theta_three_quarters : theta 1 (3 / 4) = 4 * π / 3 := by
  unfold theta
  rw [show (1 : ℝ) - 2 * (3 / 4) / 1 = -(1 / 2) by norm_num, arccos_neg, arccos_half]
  ring

theorem theta_yMono_one : theta 1 (yMono 1) = 5 * π / 3 := theta_yMono' a1d001 a1d001_valid

theorem flow_quarter_lt : manningFlow a1d001 (1 / 4) < 3 / 20 := by
  have hp := pi_gt_d4
  have hq := pi_lt_d4
  have hs := sqrt3_bounds
  have hsin : sin (2 * π / 3) = sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  refine flow_lt_of _ _ ((2 * 31416 / 30000 - 17320 / 20000) ^ 5 / (2 * 31415 / 30000) ^ 2)
    (by rw [theta_quarter]; positivity) ?_ (by norm_num) (by norm_num)
  rw [theta_quarter, G, hsin]
  exact div_le_div₀ (by norm_num) (pow_le_pow_left₀ (by nlinarith) (by linarith) 5)
    (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)

theorem flow_half_gt : 1 / 2 < manningFlow a1d001 (1 / 2) := by
  have hp := pi_gt_d4
  refine flow_gt_of _ _ ((31415 / 10000) ^ 3) (by rw [theta_half]; positivity) ?_ (by norm_num)
    (by norm_num)
  rw [theta_half, G, sin_pi, sub_zero, show π ^ 5 / π ^ 2 = π ^ 3 by field_simp]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) 3

theorem flow_three_quarters_lt : manningFlow a1d001 (3 / 4) < 1 := by
  have hp := pi_gt_d4
  have hq := pi_lt_d4
  have hs := sqrt3_bounds
  have hsin : sin (4 * π / 3) = -(sqrt 3 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]
  refine flow_lt_of _ _ ((4 * 31416 / 30000 + 17321 / 20000) ^ 5 / (4 * 31415 / 30000) ^ 2)
    (by rw [theta_three_quarters]; positivity) ?_ (by norm_num) (by norm_num)
  rw [theta_three_quarters, G, hsin]
  exact div_le_div₀ (by norm_num) (pow_le_pow_left₀ (by nlinarith) (by linarith) 5)
    (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)

theorem flow_yMono_gt : 1 < manningFlow a1d001 (yMono 1) := by
  have hp := pi_gt_d4
  have hq := pi_lt_d4
  have hs := sqrt3_bounds
  have hsin : sin (5 * π / 3) = -(sqrt 3 / 2) := by
    rw [show 5 * π / 3 = 2 * π - π / 3 by ring, sin_two_pi_sub, sin_pi_div_three]
  refine flow_gt_of _ _ ((5 * 31415 / 30000 + 17320 / 20000) ^ 5 / (5 * 31416 / 30000) ^ 2)
    (by rw [theta_yMono_one]; positivity) ?_ (by norm_num) (by norm_num)
  rw [theta_yMono_one, G, hsin]
  exact div_le_div₀ (pow_nonneg (by linarith [hs.1]) 5) (pow_le_pow_left₀ (by norm_num) (by linarith) 5)
    (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)

theorem flow_continuousOn (a b : ℝ) (ha : 0 < a) (hb : b ≤ yMono 1) :
    ContinuousOn (manningFlow a1d001) (Icc a b) := by
  have hth : Continuous (theta 1) := by unfold theta; fun_prop
  have hpos : ∀ y ∈ Icc a b, 0 < theta 1 y := fun y hy =>
    theta_pos a1d001 a1d001_valid y ⟨lt_of_lt_of_le ha hy.1, le_trans hy.2 hb⟩
  have hphi : ContinuousOn (fun y => phi 1 (theta 1 y)) (Icc a b) := by
    unfold phi
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.rpow_const ?_ fun _ _ => Or.inr (by norm_num))
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
    have := hpos y hy
    positivity
  have : manningFlow a1d001 = fun y => phi 1 (theta 1 y) * sqrt a1d001.S / a1d001.n := rfl
  rw [this]
  exact (hphi.mul continuousOn_const).div_const _

theorem bracket (a b Q : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ yMono 1)
    (hfa : manningFlow a1d001 a < Q) (hfb : Q < manningFlow a1d001 b) :
    ∃ y, a < y ∧ y < b ∧ manningFlow a1d001 y = Q ∧
      ∀ y' ∈ Set.Icc 0 (yMono 1), manningFlow a1d001 y' = Q → y' = y := by
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hab.le (flow_continuousOn a b ha hb) ⟨hfa.le, hfb.le⟩
  have hya : a ≠ y := by rintro rfl; linarith
  have hyb : y ≠ b := by rintro rfl; linarith
  refine ⟨y, lt_of_le_of_ne hy.1 hya, lt_of_le_of_ne hy.2 hyb, hfy, fun y' hy' hfy' => ?_⟩
  exact normal_depth_unique a1d001 a1d001_valid y' y hy'
    ⟨ha.le.trans hy.1, hy.2.trans hb⟩ (hfy'.trans hfy.symm)

theorem half_le_yMono : (1 / 2 : ℝ) ≤ yMono 1 := by
  unfold yMono; have := sqrt3_bounds.1; linarith

theorem a1d001_normal_depths :
    (∃ y, 1 / 4 < y ∧ y < 1 / 2 ∧ manningFlow a1d001 y = 3 / 20 ∧
      ∀ y' ∈ Set.Icc 0 (yMono 1), manningFlow a1d001 y' = 3 / 20 → y' = y) ∧
    (∃ y, 1 / 4 < y ∧ y < 1 / 2 ∧ manningFlow a1d001 y = 1 / 2 ∧
      ∀ y' ∈ Set.Icc 0 (yMono 1), manningFlow a1d001 y' = 1 / 2 → y' = y) ∧
    (∃ y, 3 / 4 < y ∧ y < yMono 1 ∧ manningFlow a1d001 y = 1 ∧
      ∀ y' ∈ Set.Icc 0 (yMono 1), manningFlow a1d001 y' = 1 → y' = y) := by
  have h1 := flow_quarter_lt
  have h2 := flow_half_gt
  have h3 := flow_three_quarters_lt
  have h4 := flow_yMono_gt
  have hy34 : (3 / 4 : ℝ) < yMono 1 := by unfold yMono; have := sqrt3_bounds.1; linarith
  refine ⟨bracket _ _ _ (by norm_num) (by norm_num) half_le_yMono h1 (by linarith),
    bracket _ _ _ (by norm_num) (by norm_num) half_le_yMono (by linarith) h2,
    bracket _ _ _ (by norm_num) hy34 le_rfl h3 h4⟩

end FloodLeanBenchmark1d2d.CircularPipe
