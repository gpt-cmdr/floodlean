module

public import FloodLeanBenchmark1d2d.Spec.A1F020_Belanger

/-! A1F-020 prover file for `Belanger`. Leaf lemmas first, then the frozen statements under
their frozen names. Every identity is reduced to the variable `s = sqrt(1 + 8 Fr1^2)`, in
which `Fr1^2 = (s^2 - 1) / 8`, `q^2 = Fr1^2 g h1^3` and `h2 = h1 (s - 1) / 2`. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Belanger

-- ---- leaf lemmas

/-- The square root in the Bélanger ratio. -/
private def sRoot (p : JumpParams) : ℝ := Real.sqrt (1 + 8 * p.Fr1 ^ 2)

private lemma sRoot_sq (p : JumpParams) : sRoot p ^ 2 = 1 + 8 * p.Fr1 ^ 2 := by
  unfold sRoot
  rw [Real.sq_sqrt]
  positivity

private lemma sRoot_gt_three (p : JumpParams) (hp : p.Valid) : 3 < sRoot p := by
  unfold sRoot
  rw [Real.lt_sqrt (by norm_num)]
  nlinarith [hp.hFr]

private lemma fr_sq_eq (p : JumpParams) : p.Fr1 ^ 2 = (sRoot p ^ 2 - 1) / 8 := by
  rw [sRoot_sq]; ring

private lemma h2_eq (p : JumpParams) : p.h2 = p.h1 * (sRoot p - 1) / 2 := by
  unfold JumpParams.h2 sequentRatio sRoot; ring

private lemma q_sq_eq (p : JumpParams) (hp : p.Valid) :
    p.q ^ 2 = (sRoot p ^ 2 - 1) / 8 * p.g * p.h1 ^ 3 := by
  have hgh : 0 ≤ p.g * p.h1 := (mul_pos hp.hg hp.hh1).le
  unfold JumpParams.q JumpParams.u1
  rw [← fr_sq_eq]
  have : Real.sqrt (p.g * p.h1) ^ 2 = p.g * p.h1 := Real.sq_sqrt hgh
  calc (p.Fr1 * Real.sqrt (p.g * p.h1) * p.h1) ^ 2
      = p.Fr1 ^ 2 * Real.sqrt (p.g * p.h1) ^ 2 * p.h1 ^ 2 := by ring
    _ = p.Fr1 ^ 2 * p.g * p.h1 ^ 3 := by rw [this]; ring

private lemma h2_pos (p : JumpParams) (hp : p.Valid) : 0 < p.h2 := by
  rw [h2_eq]
  have := sRoot_gt_three p hp
  have := hp.hh1
  apply div_pos _ two_pos
  nlinarith

-- ---- frozen statements

theorem upstream_froude (p : JumpParams) (hp : p.Valid) :
    froudeSq p.g p.q p.h1 = p.Fr1 ^ 2 := by
  have hg := hp.hg
  have hh := hp.hh1
  unfold froudeSq
  rw [q_sq_eq p hp, fr_sq_eq]
  field_simp

theorem sequent_deeper (p : JumpParams) (hp : p.Valid) :
    p.h1 < p.h2 := by
  rw [h2_eq]
  have := sRoot_gt_three p hp
  have := hp.hh1
  nlinarith

theorem momentum_conserved (p : JumpParams) (hp : p.Valid) :
    momentumFn p.g p.q p.h1 = momentumFn p.g p.q p.h2 := by
  have hh := hp.hh1
  have hs := sRoot_gt_three p hp
  have hs1 : sRoot p - 1 ≠ 0 := by linarith
  unfold momentumFn
  rw [q_sq_eq p hp, h2_eq]
  field_simp
  ring

theorem head_loss_formula (p : JumpParams) (hp : p.Valid) :
    specificEnergy p.g p.q p.h1 - specificEnergy p.g p.q p.h2 =
      (p.h2 - p.h1) ^ 3 / (4 * p.h1 * p.h2) := by
  have hh := hp.hh1
  have hg := hp.hg
  have hs := sRoot_gt_three p hp
  have hs1 : sRoot p - 1 ≠ 0 := by linarith
  unfold specificEnergy
  rw [q_sq_eq p hp, h2_eq]
  field_simp
  ring

theorem dissipates_energy (p : JumpParams) (hp : p.Valid) :
    specificEnergy p.g p.q p.h2 < specificEnergy p.g p.q p.h1 := by
  have hloss := head_loss_formula p hp
  have h12 := sequent_deeper p hp
  have hh := hp.hh1
  have h2p := h2_pos p hp
  have : 0 < (p.h2 - p.h1) ^ 3 / (4 * p.h1 * p.h2) := by
    apply div_pos
    · exact pow_pos (by linarith) 3
    · positivity
  linarith

theorem downstream_subcritical (p : JumpParams) (hp : p.Valid) :
    froudeSq p.g p.q p.h2 < 1 := by
  have hh := hp.hh1
  have hg := hp.hg
  have hs := sRoot_gt_three p hp
  have hs1 : sRoot p - 1 ≠ 0 := by linarith
  have key : froudeSq p.g p.q p.h2 = (sRoot p + 1) / (sRoot p - 1) ^ 2 := by
    unfold froudeSq
    rw [q_sq_eq p hp, h2_eq]
    field_simp
    ring
  rw [key, div_lt_one (by positivity)]
  nlinarith

theorem momentum_conjugates_unique (p : JumpParams) (hp : p.Valid) (h : ℝ) (hpos : 0 < h)
    (hM : momentumFn p.g p.q h = momentumFn p.g p.q p.h1) :
    h = p.h1 ∨ h = p.h2 := by
  have hh := hp.hh1
  have hg := hp.hg
  have hs := sRoot_gt_three p hp
  have hs1 : sRoot p - 1 ≠ 0 := by linarith
  have h2p := h2_pos p hp
  -- `h (M(h) - M(h1)) = (g/2) (h - h1) (h - h2) (h + h1 + h2)`.
  have factor : h * (momentumFn p.g p.q h - momentumFn p.g p.q p.h1) =
      p.g / 2 * ((h - p.h1) * (h - p.h2) * (h + p.h1 + p.h2)) := by
    unfold momentumFn
    rw [q_sq_eq p hp, h2_eq]
    field_simp
    ring
  rw [hM, sub_self, mul_zero] at factor
  have hprod : (h - p.h1) * (h - p.h2) * (h + p.h1 + p.h2) = 0 := by
    have hg2 : p.g / 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp factor.symm).resolve_left hg2
  have hsum : h + p.h1 + p.h2 ≠ 0 := by positivity
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum) with h1' | h2'
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem sequentRatio_gt_one_iff {Fr : ℝ} (hFr : 0 ≤ Fr) :
    1 < sequentRatio Fr ↔ 1 < Fr := by
  unfold sequentRatio
  constructor
  · intro h
    have h3 : 3 < Real.sqrt (1 + 8 * Fr ^ 2) := by linarith
    rw [Real.lt_sqrt (by norm_num)] at h3
    nlinarith
  · intro h
    have h3 : 3 < Real.sqrt (1 + 8 * Fr ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    linarith

theorem a1f020_sequent_depth :
    a1f020.Valid ∧
      30707 / 10000 < sequentRatio a1f020.Fr1 ∧ sequentRatio a1f020.Fr1 < 30708 / 10000 ∧
      61414 / 100000 < a1f020.h2 ∧ a1f020.h2 < 61415 / 100000 := by
  have h51 : (1 : ℝ) + 8 * (5 / 2) ^ 2 = 51 := by norm_num
  have lo : (71414 : ℝ) / 10000 < Real.sqrt 51 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hi : Real.sqrt 51 < 71415 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨⟨by norm_num [a1f020], by norm_num [a1f020], by norm_num [a1f020]⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [JumpParams.h2, sequentRatio, a1f020, h51] <;> linarith

end FloodLeanBenchmark1d2d.Belanger
