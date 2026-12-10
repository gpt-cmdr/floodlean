module

public import FloodLeanBenchmark1d2d.Spec.A1D003_Storage
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A1D-003 prover file for `Storage`. Leaf lemmas first, then the frozen statements under their
frozen names. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Storage

-- ---- leaf lemmas

theorem one_sub_b_pos (p : TankParams) (hp : p.Valid) : 0 < 1 - p.b := by
  have := hp.hb1; linarith

theorem remainder_eq (p : TankParams) (hp : p.Valid) (t : ℝ) :
    remainder p t = (1 - p.b) * p.C / p.A * (drainTime p - t) := by
  have := one_sub_b_pos p hp
  have := hp.hC
  have := hp.hA
  unfold remainder drainTime
  field_simp

theorem remainder_pos_iff (p : TankParams) (hp : p.Valid) (t : ℝ) :
    0 < remainder p t ↔ t < drainTime p := by
  have := one_sub_b_pos p hp
  have := hp.hC
  have := hp.hA
  have hk : 0 < (1 - p.b) * p.C / p.A := by positivity
  rw [remainder_eq p hp]
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; exact mul_pos hk (by linarith)

theorem remainder_hasDerivAt (p : TankParams) (t : ℝ) :
    HasDerivAt (remainder p) (-((1 - p.b) * p.C / p.A)) t := by
  have h : HasDerivAt (fun s => p.h0 ^ (1 - p.b) - (1 - p.b) * p.C * s / p.A)
      (0 - (1 - p.b) * p.C * 1 / p.A) t :=
    (hasDerivAt_const t _).sub (((hasDerivAt_id t).const_mul ((1 - p.b) * p.C)).div_const p.A)
  have e : -((1 - p.b) * p.C / p.A) = 0 - (1 - p.b) * p.C * 1 / p.A := by ring
  rw [e]
  exact h

theorem depth_of_pos (p : TankParams) (t : ℝ) (h : 0 < remainder p t) :
    depth p t = remainder p t ^ (1 / (1 - p.b)) := by
  unfold depth; rw [max_eq_left h.le]

-- ---- frozen statements

theorem storage_continuity (p : TankParams) (hp : p.Valid) (t : ℝ) (ht : t < drainTime p) :
    0 < depth p t ∧ p.A * deriv (depth p) t = -(p.C * depth p t ^ p.b) := by
  have hr := (remainder_pos_iff p hp t).mpr ht
  have hb := one_sub_b_pos p hp
  have hA := hp.hA
  refine ⟨by rw [depth_of_pos p t hr]; exact Real.rpow_pos_of_pos hr _, ?_⟩
  have hev : (fun s => remainder p s ^ (1 / (1 - p.b))) =ᶠ[nhds t] depth p := by
    have : ∀ᶠ s in nhds t, 0 < remainder p s :=
      (remainder_hasDerivAt p t).continuousAt.eventually (lt_mem_nhds hr)
    filter_upwards [this] with s hs
    rw [depth_of_pos p s hs]
  have hd := ((remainder_hasDerivAt p t).rpow_const (p := 1 / (1 - p.b)) (Or.inl hr.ne')).congr_of_eventuallyEq hev.symm
  rw [hd.deriv, depth_of_pos p t hr, ← Real.rpow_mul hr.le]
  have he : 1 / (1 - p.b) - 1 = 1 / (1 - p.b) * p.b := by field_simp; ring
  rw [he]
  field_simp

theorem storage_initial (p : TankParams) (hp : p.Valid) : depth p 0 = p.h0 := by
  have hb := one_sub_b_pos p hp
  unfold depth remainder
  rw [mul_zero, zero_div, sub_zero, max_eq_left (Real.rpow_pos_of_pos hp.hh0 _).le,
    ← Real.rpow_mul hp.hh0.le, mul_one_div_cancel hb.ne', Real.rpow_one]

theorem storage_empty (p : TankParams) (hp : p.Valid) (t : ℝ) (ht : drainTime p ≤ t) :
    depth p t = 0 := by
  have hb := one_sub_b_pos p hp
  have hle : remainder p t ≤ 0 := by
    by_contra h; push Not at h
    exact absurd ((remainder_pos_iff p hp t).mp h) (not_lt.mpr ht)
  unfold depth
  rw [max_eq_right hle, Real.zero_rpow (by positivity)]

theorem storage_strictAntiOn (p : TankParams) (hp : p.Valid) :
    StrictAntiOn (depth p) (Set.Icc 0 (drainTime p)) := by
  have hb := one_sub_b_pos p hp
  have hk : 0 < (1 - p.b) * p.C / p.A := by have := hp.hC; have := hp.hA; positivity
  intro t₁ h₁ t₂ h₂ h12
  have hr1 : 0 < remainder p t₁ := (remainder_pos_iff p hp t₁).mpr (lt_of_lt_of_le h12 h₂.2)
  have hlt : max (remainder p t₂) 0 < remainder p t₁ := by
    rw [remainder_eq p hp] at hr1 ⊢
    rw [remainder_eq p hp]
    apply max_lt _ hr1
    nlinarith
  unfold depth
  rw [max_eq_left hr1.le]
  exact Real.rpow_lt_rpow (le_max_right _ _) hlt (by positivity)

theorem a1d003_numbers :
    drainTime a1d003 = 400 * Real.sqrt 2 ∧
      44115 / 100000 < depth a1d003 300 ∧ depth a1d003 300 < 44125 / 100000 ∧
      33205 / 100000 < a1d003.C * depth a1d003 300 ^ a1d003.b ∧
      a1d003.C * depth a1d003 300 ^ a1d003.b < 33215 / 100000 := by
  have hs : (2 : ℝ) ^ (1 - (1 / 2 : ℝ)) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hlo : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < 141422 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hrem : remainder a1d003 300 = Real.sqrt 2 - 3 / 4 := by
    unfold remainder; simp only [a1d003]; rw [hs]; norm_num
  have hpos : 0 < Real.sqrt 2 - 3 / 4 := by linarith
  have hd : depth a1d003 300 = (Real.sqrt 2 - 3 / 4) ^ 2 := by
    unfold depth; rw [hrem, max_eq_left hpos.le]
    simp only [a1d003]; norm_num
  have hq : a1d003.C * depth a1d003 300 ^ a1d003.b = (Real.sqrt 2 - 3 / 4) / 2 := by
    rw [hd]; simp only [a1d003]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hpos.le]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold drainTime; simp only [a1d003]; rw [hs]; ring
  · rw [hd]; nlinarith
  · rw [hd]; nlinarith
  · rw [hq]; linarith
  · rw [hq]; linarith

end FloodLeanBenchmark1d2d.Storage
