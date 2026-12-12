module

public import FloodLeanSubgridHtabBias.Proof.Conveyance

/-! Non-vacuity witnesses for `Conveyance` (`T9`, `T9-F`, `T9-HE`). The scope guards `T9-lin` and
`T9-int` are themselves exact instances. -/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanSubgridHtabBias

theorem K_cube_rpow (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- W-T9 A strictly sub-additive pair: `(A, P) = (1, 1)` and `(8, 2)`
(`K(9, 3) = 3^(8/3) ≈ 18.7 < K(1,1) + K(8,2) = 1 + 32/2^(2/3) ≈ 21.2`). -/
theorem facePairValid_witness : ∃ (A₁ A₂ P₁ P₂ : ℝ), FacePairValid A₁ A₂ P₁ P₂ ∧
    K (A₁ + A₂) (P₁ + P₂) < K A₁ P₁ + K A₂ P₂ := by
  refine ⟨1, 8, 1, 2, ⟨one_pos, two_pos, zero_le_one, by norm_num⟩, ?_⟩
  set c : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 3) with hc
  set d : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) with hd
  have hc3 : c ^ 3 = 3 := K_cube_rpow 3 (by norm_num)
  have hd3 : d ^ 3 = 2 := K_cube_rpow 2 (by norm_num)
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hd0 : 0 < d := Real.rpow_pos_of_pos (by norm_num) _
  have hclt : c < 145 / 100 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [hc3]; norm_num
  have hdgt : 125 / 100 < d := by
    refine lt_of_pow_lt_pow_left₀ 3 hd0.le ?_
    rw [hd3]; norm_num
  have h9 : (9 : ℝ) ^ ((5 : ℝ) / 3) = 27 * c := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (5 / 3) = (3 : ℕ) + 1 / 3 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_natCast]
    norm_num [hc]
  have h3 : (3 : ℝ) ^ ((2 : ℝ) / 3) = c ^ 2 := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h8 : (8 : ℝ) ^ ((5 : ℝ) / 3) = 32 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (5 / 3) = (5 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) = d ^ 2 := by
    rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hL : K (1 + 8) (1 + 2) = 9 * c ^ 2 * c ^ 3 / c ^ 3 * 1 := by
    unfold K
    rw [show (1 : ℝ) + 8 = 9 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num, h9, h3]
    rw [hc3]
    field_simp
    nlinarith [hc3]
  have hK1 : K 1 1 = 1 := by
    unfold K
    simp
  have hK2 : K 8 2 = 16 * d := by
    unfold K
    rw [h8, h2, div_eq_iff (by positivity)]
    linear_combination (-16 : ℝ) * hd3
  have hL' : K (1 + 8) (1 + 2) = 9 * c ^ 2 := by
    rw [hL, hc3]; ring
  rw [hL', hK1, hK2]
  nlinarith

/-- Equality at equal hydraulic radius: `K(3, 3) = K(1, 1) + K(2, 2)`. -/
theorem conveyance_equality_equal_radius : K (1 + 2) (1 + 2) = K 1 1 + K 2 2 := by
  have hr : ∀ x : ℝ, 0 < x → K x x = x := by
    intro x hx
    unfold K
    rw [div_eq_iff (Real.rpow_pos_of_pos hx _).ne',
      show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num, Real.rpow_add hx, Real.rpow_one]
  rw [show (1 : ℝ) + 2 = 3 by norm_num, hr 3 (by norm_num), hr 1 one_pos, hr 2 two_pos]
  norm_num

/-- W-T9F The dry-sub-face bundle is inhabited with a genuinely dry member (`P 1 = 0`). -/
theorem drySubfacesValid_witness : ∃ (s : Finset (Fin 2)) (A P : Fin 2 → ℝ),
    DrySubfacesValid s A P ∧ (∃ i ∈ s, P i = 0) ∧ 0 < K (∑ i ∈ s, A i) (∑ i ∈ s, P i) := by
  refine ⟨Finset.univ, ![1, 0], ![1, 0], ⟨?_, ?_, ?_⟩, ⟨1, Finset.mem_univ _, by simp⟩, ?_⟩
  · intro i _; fin_cases i <;> simp
  · intro i _; fin_cases i <;> simp
  · intro i _ hi; fin_cases i <;> simp_all
  · have : K 1 1 = 1 := by unfold K; simp
    simp [Fin.sum_univ_two, this]

/-- W-T9HE The Horton–Einstein bundle is inhabited by sub-faces with **different** roughness
(the data of the `T9-lin` witness, for which `n_HE` keeps the inequality). -/
theorem hortonEinsteinValid_witness : ∃ (s : Finset (Fin 2)) (A P n : Fin 2 → ℝ),
    HortonEinsteinValid s A P n ∧ n 0 ≠ n 1 := by
  refine ⟨Finset.univ, ![10, 1], ![1, 10], ![1 / 10, 1 / 100],
    ⟨Finset.univ_nonempty, ?_, ?_, ?_⟩, ?_⟩
  · intro i _; fin_cases i <;> norm_num
  · intro i _; fin_cases i <;> norm_num
  · intro i _; fin_cases i <;> norm_num
  · norm_num

end FloodLeanSubgridHtabBias
