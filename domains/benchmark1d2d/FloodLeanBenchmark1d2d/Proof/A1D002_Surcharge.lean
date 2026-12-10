module

public import FloodLeanBenchmark1d2d.Spec.A1D002_Surcharge
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds

/-! A1D-002 prover file for `Surcharge`. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Surcharge

open Real

theorem rpow_four_thirds (R : ℝ) (hR : 0 ≤ R) :
    R ^ ((4 : ℝ) / 3) = (R ^ ((2 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_mul_natCast hR]; norm_num

theorem full_pipe_manning (p : ChainParams) (hp : p.Valid) :
    p.Q = fullArea p.D * fullRadius p.D ^ ((2 : ℝ) / 3) * Real.sqrt (headLoss p / p.L) / p.n := by
  have hD := hp.hD
  have hn := hp.hn
  have hL := hp.hL
  have hA : 0 < fullArea p.D := by unfold fullArea; positivity
  have hR : 0 < fullRadius p.D := by unfold fullRadius; positivity
  have hr : 0 < fullRadius p.D ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hR _
  have e : headLoss p / p.L = (p.n * p.Q / (fullArea p.D * fullRadius p.D ^ ((2 : ℝ) / 3))) ^ 2 := by
    unfold headLoss
    rw [rpow_four_thirds _ hR.le]
    field_simp
  rw [e, Real.sqrt_sq (by have := hp.hQ; positivity)]
  field_simp

theorem grade_line_above_crowns (p : ChainParams) (hp : p.Valid) (hf : p.s * p.L ≤ headLoss p)
    (hout : p.zOut + p.D ≤ p.HOut) (k : ℕ) : crown p k ≤ head p k := by
  have _ := hp
  unfold crown head
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left hf hk]

theorem a1d002_numbers :
    23871 / 100000 < headLoss a1d002 ∧ headLoss a1d002 < 23873 / 100000 ∧
      a1d002.s * a1d002.L ≤ headLoss a1d002 ∧ a1d002.zOut + a1d002.D ≤ a1d002.HOut ∧
      219355 / 100000 < head a1d002 5 - 201 / 2 ∧ head a1d002 5 - 201 / 2 < 219365 / 100000 := by
  set c : ℝ := (3 / 20 : ℝ) ^ ((1 : ℝ) / 3) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : c ^ 3 = 3 / 20 := by
    rw [hc, ← Real.rpow_mul_natCast (by norm_num)]; norm_num
  have hR : fullRadius (3 / 5) ^ ((4 : ℝ) / 3) = c ^ 4 := by
    rw [hc, ← Real.rpow_mul_natCast (by norm_num)]; norm_num [fullRadius]
  have hclo : (5313292 / 10000000 : ℝ) < c := by
    refine lt_of_pow_lt_pow_left₀ 3 hcpos.le ?_
    rw [hc3]; norm_num
  have hchi : c < 5313293 / 10000000 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [hc3]; norm_num
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d6
  have hH : headLoss a1d002 = (13 / 1000) ^ 2 * (3 / 10) ^ 2 * 100 / ((π * (3 / 5) ^ 2 / 4) ^ 2 * c ^ 4) := by
    unfold headLoss; rw [show a1d002.D = 3 / 5 from rfl, hR]; simp only [a1d002, fullArea]
  have hlo : 23871 / 100000 < headLoss a1d002 := by
    rw [hH, lt_div_iff₀ (by positivity)]
    have : (π * (3 / 5) ^ 2 / 4) ^ 2 * c ^ 4 < (3.141593 * (3 / 5) ^ 2 / 4) ^ 2 * (5313293 / 10000000) ^ 4 := by
      gcongr
    nlinarith
  have hhi : headLoss a1d002 < 23873 / 100000 := by
    rw [hH, div_lt_iff₀ (by positivity)]
    have : (3.141592 * (3 / 5) ^ 2 / 4) ^ 2 * (5313292 / 10000000) ^ 4 < (π * (3 / 5) ^ 2 / 4) ^ 2 * c ^ 4 := by
      gcongr
    nlinarith
  have hh5 : head a1d002 5 - 201 / 2 = 1 + 5 * headLoss a1d002 := by
    unfold head; simp only [a1d002]; push_cast; ring
  refine ⟨hlo, hhi, ?_, ?_, ?_, ?_⟩
  · show (1 / 1000 : ℝ) * 100 ≤ headLoss a1d002; linarith
  · simp only [a1d002]; norm_num
  · rw [hh5]; linarith
  · rw [hh5]; linarith

end FloodLeanBenchmark1d2d.Surcharge
