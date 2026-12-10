module

public import FloodLeanBenchmark1d2d.Spec.A1D004_Pump
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A1D-004 prover file for `Pump`. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Pump

theorem equilibrium_unique (h : ℝ) : pumpFlow (10 - h) = 1 / 10 ↔ h = 8 / 7 := by
  unfold pumpFlow
  split_ifs with h1 h2 h3 <;> constructor <;> intro hh <;> linarith

theorem depth_hasDerivAt (t : ℝ) :
    HasDerivAt depth (1 / 7 * (1 / tau) * Real.exp (-t / tau)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s / tau) (-1 / tau) t := by
    simpa using ((hasDerivAt_id t).neg).div_const tau
  have h2 := (h1.exp.const_mul (1 / 7 : ℝ)).const_sub (8 / 7 : ℝ)
  have e : 1 / 7 * (1 / tau) * Real.exp (-t / tau) = -(1 / 7 * (Real.exp (-t / tau) * (-1 / tau))) := by
    ring
  rw [e]
  exact h2

theorem transient_exact :
    depth 0 = 1 ∧ ∀ t : ℝ, 0 ≤ t → 20 * deriv depth t = 1 / 10 - pumpFlow (10 - depth t) := by
  refine ⟨by norm_num [depth], fun t ht => ?_⟩
  have he := Real.exp_pos (-t / tau)
  have hle : Real.exp (-t / tau) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < tau := by norm_num [tau]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) this.le
  rw [(depth_hasDerivAt t).deriv]
  have hb : pumpFlow (10 - depth t) = 8 / 100 + (10 - (10 - depth t)) * (7 / 100) / 4 := by
    unfold pumpFlow depth
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; nlinarith)
  rw [hb]
  unfold depth tau
  ring

theorem settled_after_six_hours : |depth 21600 - 8 / 7| < 1 / 10 ^ 8 := by
  have hx : -(21600 : ℝ) / tau = -(189 / 10) := by norm_num [tau]
  have hpos := Real.exp_pos (189 / 10 : ℝ)
  have hbig : (14300000 : ℝ) < Real.exp (189 / 10) := by
    have h18 : Real.exp 18 ≤ Real.exp (189 / 10) := Real.exp_le_exp.mpr (by norm_num)
    have he : Real.exp 18 = Real.exp 1 ^ 18 := by rw [Real.exp_one_pow]; norm_num
    have h1 := Real.exp_one_gt_d9
    have : (2.7 : ℝ) ^ 18 < Real.exp 1 ^ 18 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have : (14300000 : ℝ) < 2.7 ^ 18 := by norm_num
    linarith
  unfold depth
  rw [hx, Real.exp_neg]
  have hi : 0 < (Real.exp (189 / 10))⁻¹ := inv_pos.mpr hpos
  rw [show (8 / 7 : ℝ) - 1 / 7 * (Real.exp (189 / 10))⁻¹ - 8 / 7 = -(1 / 7 * (Real.exp (189 / 10))⁻¹) by ring,
    abs_neg, abs_of_pos (by positivity)]
  rw [← div_eq_mul_inv, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith
end FloodLeanBenchmark1d2d.Pump
