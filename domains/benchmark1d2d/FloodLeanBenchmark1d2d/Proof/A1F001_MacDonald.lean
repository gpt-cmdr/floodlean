module

public import FloodLeanBenchmark1d2d.Spec.A1F001_MacDonald
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A1F-001 prover file for `MacDonald`. Leaf lemmas first (the derivative of the depth, positivity,
continuity of the bed slope, the fundamental theorem of calculus for the bed), then the frozen
statements under their frozen names. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.MacDonald

-- ---- leaf lemmas

theorem depth_hasDerivAt (p : Params) (x : ℝ) :
    HasDerivAt (depth p) (depthSlope p x) x := by
  have hu : HasDerivAt (fun x' => -p.k * (x' / p.L - 1 / 2) ^ 2)
      (-p.k * (2 * (x / p.L - 1 / 2) ^ 1 * (1 / p.L))) x := by
    have h1 : HasDerivAt (fun x' : ℝ => x' / p.L - 1 / 2) (1 / p.L) x := by
      simpa using ((hasDerivAt_id x).div_const p.L).sub_const (1 / 2 : ℝ)
    exact (h1.pow 2).const_mul (-p.k)
  have h2 := ((hu.exp.const_mul p.amp).const_add 1).const_mul p.href
  have : depthSlope p x = p.href * (p.amp * (Real.exp (-p.k * (x / p.L - 1 / 2) ^ 2) *
      (-p.k * (2 * (x / p.L - 1 / 2) ^ 1 * (1 / p.L))))) := by
    unfold depthSlope; ring
  rw [this]
  exact h2

theorem deriv_depth (p : Params) (x : ℝ) : deriv (depth p) x = depthSlope p x :=
  (depth_hasDerivAt p x).deriv

theorem depth_pos (p : Params) (hp : p.Valid) (x : ℝ) : 0 < depth p x := by
  unfold depth
  have := Real.exp_pos (-p.k * (x / p.L - 1 / 2) ^ 2)
  have := hp.hamp
  have := hp.hhref
  positivity

theorem depth_continuous (p : Params) : Continuous (depth p) := by
  unfold depth; fun_prop

theorem bedSlope_continuous (p : Params) (hp : p.Valid) : Continuous (bedSlope p) := by
  have hd := depth_continuous p
  have hs : Continuous (depthSlope p) := by unfold depthSlope; fun_prop
  have hF : Continuous (fun x => froudeSq p (depth p x)) := by
    unfold froudeSq
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    have := depth_pos p hp x
    have := hp.hg
    have := hp.hB
    positivity
  have hS : Continuous (fun x => friction p p.n (depth p x)) := by
    unfold friction
    refine continuous_const.div ?_ (fun x => ?_)
    · exact continuous_const.mul (hd.rpow_const (fun _ => Or.inr (by norm_num)))
    · have := Real.rpow_pos_of_pos (depth_pos p hp x) ((10 : ℝ) / 3)
      have := hp.hB
      positivity
  unfold bedSlope
  exact ((continuous_const.sub hF).neg.mul hs).sub hS

theorem deriv_bed (p : Params) (hp : p.Valid) (x : ℝ) : deriv (bed p) x = bedSlope p x := by
  unfold bed
  exact (bedSlope_continuous p hp).deriv_integral (bedSlope p) 0 x

-- ---- frozen statements

theorem macdonald_gvf (p : Params) (hp : p.Valid) (x : ℝ) :
    (1 - froudeSq p (depth p x)) * deriv (depth p) x =
      -deriv (bed p) x - friction p p.n (depth p x) := by
  rw [deriv_depth, deriv_bed p hp, bedSlope]
  ring

theorem macdonald_momentum (p : Params) (hp : p.Valid) (x : ℝ) :
    deriv (fun x' => p.Q ^ 2 / (p.B * depth p x') + p.g * p.B * depth p x' ^ 2 / 2) x =
      -(p.g * p.B * depth p x * (deriv (bed p) x + friction p p.n (depth p x))) := by
  have hh := depth_pos p hp x
  have hB := hp.hB
  have hg := hp.hg
  have hd := depth_hasDerivAt p x
  have hBd : HasDerivAt (fun x' => p.B * depth p x') (p.B * depthSlope p x) x := hd.const_mul p.B
  have hne : p.B * depth p x ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x' => p.Q ^ 2 / (p.B * depth p x'))
      ((0 * (p.B * depth p x) - p.Q ^ 2 * (p.B * depthSlope p x)) / (p.B * depth p x) ^ 2) x :=
    (hasDerivAt_const x (p.Q ^ 2)).div hBd hne
  have h2 : HasDerivAt (fun x' => p.g * p.B * depth p x' ^ 2 / 2)
      (p.g * p.B * (↑2 * depth p x ^ (2 - 1) * depthSlope p x) / 2) x :=
    ((hd.pow 2).const_mul (p.g * p.B)).div_const 2
  have h3 : HasDerivAt (fun x' => p.Q ^ 2 / (p.B * depth p x') + p.g * p.B * depth p x' ^ 2 / 2)
      ((0 * (p.B * depth p x) - p.Q ^ 2 * (p.B * depthSlope p x)) / (p.B * depth p x) ^ 2 +
        p.g * p.B * (↑2 * depth p x ^ (2 - 1) * depthSlope p x) / 2) x := h1.add h2
  rw [h3.deriv, deriv_bed p hp, bedSlope, froudeSq]
  field_simp
  ring

theorem depth_bounds (p : Params) (hp : p.Valid) (x : ℝ) :
    p.href < depth p x ∧ depth p x ≤ p.href * (1 + p.amp) := by
  have he := Real.exp_pos (-p.k * (x / p.L - 1 / 2) ^ 2)
  have hle : Real.exp (-p.k * (x / p.L - 1 / 2) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := hp.hk
    have := sq_nonneg (x / p.L - 1 / 2)
    nlinarith
  have ha := hp.hamp
  have hr := hp.hhref
  unfold depth
  constructor
  · nlinarith [mul_pos ha he, mul_pos hr (mul_pos ha he)]
  · have : p.amp * Real.exp (-p.k * (x / p.L - 1 / 2) ^ 2) ≤ p.amp := by nlinarith
    nlinarith

theorem friction_mismatch_fails (p : Params) (hp : p.Valid) (hQ : p.Q ≠ 0) (n' : ℝ)
    (hn' : 0 ≤ n') (hne : n' ≠ p.n) (x : ℝ) :
    (1 - froudeSq p (depth p x)) * deriv (depth p) x ≠
      -deriv (bed p) x - friction p n' (depth p x) := by
  intro heq
  have hgvf := macdonald_gvf p hp x
  have hf : friction p p.n (depth p x) = friction p n' (depth p x) := by linarith
  unfold friction at hf
  have hden : p.B ^ 2 * depth p x ^ ((10 : ℝ) / 3) ≠ 0 := by
    have := Real.rpow_pos_of_pos (depth_pos p hp x) ((10 : ℝ) / 3)
    have := hp.hB
    positivity
  rw [div_left_inj₀ hden] at hf
  have hsq : p.n ^ 2 = n' ^ 2 := mul_right_cancel₀ (pow_ne_zero 2 hQ) hf
  exact hne ((sq_eq_sq₀ hp.hn hn').mp hsq).symm

theorem m1_href_pos : 0 < m1.href := Real.rpow_pos_of_pos (by norm_num) _

theorem m1_href_cube : m1.href ^ 3 = 4 / m1.g := by
  show ((4 / (981 / 100) : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 4 / (981 / 100)
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem m1_valid : m1.Valid :=
  ⟨by norm_num [m1], by norm_num [m1], by norm_num [m1], by norm_num [m1], m1_href_pos,
    by norm_num [m1], by norm_num [m1]⟩

theorem m1_subcritical :
    m1.Valid ∧ m1.href ^ 3 = 4 / m1.g ∧ ∀ x : ℝ, froudeSq m1 (depth m1 x) < 1 / 100 := by
  refine ⟨m1_valid, m1_href_cube, fun x => ?_⟩
  have hb := (depth_bounds m1 m1_valid x).1
  have h3 : m1.href ^ 3 < depth m1 x ^ 3 :=
    pow_lt_pow_left₀ hb m1_href_pos.le (by norm_num)
  rw [m1_href_cube] at h3
  have hg : m1.g = 981 / 100 := rfl
  have hQ : m1.Q = 2 := rfl
  have hB : m1.B = 10 := rfl
  have hpos : 0 < depth m1 x ^ 3 := pow_pos (depth_pos m1 m1_valid x) 3
  rw [hg] at h3
  unfold froudeSq
  rw [hg, hQ, hB, div_lt_iff₀ (by positivity)]
  nlinarith

theorem m1_downstream_depth :
    7483235 / 10000000 < depth m1 1000 ∧ depth m1 1000 < 7483236 / 10000000 := by
  have hd : depth m1 1000 = m1.href * (1 + 1 / 2 * (1 / Real.exp 1 ^ 4)) := by
    unfold depth
    congr 1
    rw [Real.exp_one_pow, one_div (Real.exp _), ← Real.exp_neg]
    norm_num [m1]
  have hc := m1_href_cube
  have hg : m1.g = 981 / 100 := rfl
  rw [hg] at hc
  have hr := m1_href_pos
  have hlo : (741532735 / 1000000000 : ℝ) < m1.href := by
    refine lt_of_pow_lt_pow_left₀ 3 hr.le ?_
    rw [hc]; norm_num
  have hhi : m1.href < (741532736 / 1000000000 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [hc]; norm_num
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hp1 : (2.7182818283 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  have hp2 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ he2 (by positivity) (by norm_num)
  have hq1 : 1 / (2.7182818286 : ℝ) ^ 4 < 1 / Real.exp 1 ^ 4 :=
    one_div_lt_one_div_of_lt (by positivity) hp2
  have hq2 : 1 / Real.exp 1 ^ 4 < 1 / (2.7182818283 : ℝ) ^ 4 :=
    one_div_lt_one_div_of_lt (by norm_num) hp1
  set E := 1 / Real.exp 1 ^ 4 with hE
  rw [hd]
  constructor
  · calc (7483235 / 10000000 : ℝ)
        < 741532735 / 1000000000 * (1 + 1 / 2 * (1 / (2.7182818286 : ℝ) ^ 4)) := by norm_num
      _ < m1.href * (1 + 1 / 2 * E) := by
          apply mul_lt_mul hlo (by linarith) (by norm_num) hr.le
  · calc m1.href * (1 + 1 / 2 * E)
        < 741532736 / 1000000000 * (1 + 1 / 2 * (1 / (2.7182818283 : ℝ) ^ 4)) := by
          apply mul_lt_mul hhi (by linarith) (by positivity) (by norm_num)
      _ < 7483236 / 10000000 := by norm_num

end FloodLeanBenchmark1d2d.MacDonald
