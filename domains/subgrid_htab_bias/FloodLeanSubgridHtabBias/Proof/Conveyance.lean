module

public import FloodLeanSubgridHtabBias.Spec.Conveyance
public import Mathlib.Analysis.MeanInequalities

/-!
Proof plan — D05-T9 / T9-F / T9-HE / T9-lin / T9-int
Strategy: `T9-HE` first. With `u = Kn A P n`, `w = P · n^(3/2)` one has `A = u^(3/5) w^(2/5)`, so
Hölder (`p = 5/3`, `q = 5/2`) gives `(ΣA)^(5/3) ≤ (Σu)(Σw)^(2/3)` with `n_HE (ΣP)^(2/3) = (Σw)^(2/3)`.
`T9-F` is `T9-HE` with `n ≡ 1` on the sub-faces with `P > 0` (dry terms are `K 0 0 = 0`); `T9` is
`T9-F` on two faces; `T9-lin` / `T9-int` are exact witnesses. (Weighted Jensen on `x^(5/3)` would
also give the uniform case; it is not used here.)
Lemmas: `rpow_split` (proved) · `conveyance_subadditive_HE` (proved) · `K_eq_Kn_one` (proved) ·
  `conveyance_subadditive_finset` (proved) · `conveyance_subadditive` (proved) ·
  `conveyance_not_subadditive_linear_nP` (proved) ·
  `conveyance_not_subadditive_interior_perimeter` (proved)
Paired model-level (L1) probes: `probe_conveyance_subadditivity`, `probe_conveyance_dichotomy`,
  `probe_interior_perimeter`, `probe_dry_subface_convention`, `probe_engine_radius_gap`
first_unjustified_step: that a solver's face table evaluates the **exact-section** conveyance
`A^(5/3) / (n P^(2/3))` at equal WSE. Engines that interpolate hydraulic radius, `n` or perimeter
independently (ledger rows 9 and 15) are not covered; linear `n_P` weighting is shown **not** to be
covered (`T9-lin`).
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanSubgridHtabBias

/-- The Hölder factorisation `A = u^(3/5) w^(2/5)` with `u = Kn A P n`, `w = P n^(3/2)`. -/
theorem rpow_split {A P n : ℝ} (hA : 0 ≤ A) (hP : 0 < P) (hn : 0 < n) :
    Kn A P n ^ ((3 : ℝ) / 5) * (P * n ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 5) = A := by
  unfold Kn
  have hPr : 0 < P ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hP _
  have hnr : 0 < n ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn _
  have e1 : (A ^ ((5 : ℝ) / 3)) ^ ((3 : ℝ) / 5) = A := by
    rw [← Real.rpow_mul hA]
    norm_num
  have e2 : (n * P ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 5) = n ^ ((3 : ℝ) / 5) * P ^ ((2 : ℝ) / 5) := by
    rw [Real.mul_rpow hn.le hPr.le, ← Real.rpow_mul hP.le]
    norm_num
  have e3 : (P * n ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 5) = P ^ ((2 : ℝ) / 5) * n ^ ((3 : ℝ) / 5) := by
    rw [Real.mul_rpow hP.le hnr.le, ← Real.rpow_mul hn.le]
    norm_num
  rw [Real.div_rpow (Real.rpow_nonneg hA _) (mul_pos hn hPr).le, e1, e2, e3]
  have h1 : 0 < n ^ ((3 : ℝ) / 5) := Real.rpow_pos_of_pos hn _
  have h2 : 0 < P ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hP _
  field_simp

/-- T9-HE Sub-additivity under the Horton–Einstein composite roughness of the coarse face. -/
theorem conveyance_subadditive_HE {ι : Type*} (s : Finset ι) (A P n : ι → ℝ)
    (h : HortonEinsteinValid s A P n) :
    Kn (∑ i ∈ s, A i) (∑ i ∈ s, P i) (nHE s P n) ≤ ∑ i ∈ s, Kn (A i) (P i) (n i) := by
  obtain ⟨hs, hA, hP, hn⟩ := h
  set u : ι → ℝ := fun i => Kn (A i) (P i) (n i) with hu
  set w : ι → ℝ := fun i => P i * n i ^ ((3 : ℝ) / 2) with hw
  have hu0 : ∀ i ∈ s, 0 ≤ u i := fun i hi => by
    simp only [hu, Kn]
    exact div_nonneg (Real.rpow_nonneg (hA i hi) _)
      (mul_nonneg (hn i hi).le (Real.rpow_nonneg (hP i hi).le _))
  have hwpos : ∀ i ∈ s, 0 < w i := fun i hi =>
    mul_pos (hP i hi) (Real.rpow_pos_of_pos (hn i hi) _)
  have hW : 0 < ∑ i ∈ s, w i := sum_pos hwpos hs
  have hPt : 0 < ∑ i ∈ s, P i := sum_pos hP hs
  have hSu : 0 ≤ ∑ i ∈ s, u i := sum_nonneg hu0
  have hSA : 0 ≤ ∑ i ∈ s, A i := sum_nonneg hA
  have hpq : Real.HolderConjugate ((5 : ℝ) / 3) ((5 : ℝ) / 2) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun i => u i ^ ((3 : ℝ) / 5))
    (g := fun i => w i ^ ((2 : ℝ) / 5)) hpq (fun i hi => Real.rpow_nonneg (hu0 i hi) _)
    (fun i hi => Real.rpow_nonneg (hwpos i hi).le _)
  have e1 : ∑ i ∈ s, u i ^ ((3 : ℝ) / 5) * w i ^ ((2 : ℝ) / 5) = ∑ i ∈ s, A i :=
    sum_congr rfl fun i hi => rpow_split (hA i hi) (hP i hi) (hn i hi)
  have e2 : ∑ i ∈ s, (u i ^ ((3 : ℝ) / 5)) ^ ((5 : ℝ) / 3) = ∑ i ∈ s, u i :=
    sum_congr rfl fun i hi => by
      rw [← Real.rpow_mul (hu0 i hi)]
      norm_num
  have e3 : ∑ i ∈ s, (w i ^ ((2 : ℝ) / 5)) ^ ((5 : ℝ) / 2) = ∑ i ∈ s, w i :=
    sum_congr rfl fun i hi => by
      rw [← Real.rpow_mul (hwpos i hi).le]
      norm_num
  rw [e1, e2, e3] at hH
  have h53 : (∑ i ∈ s, A i) ^ ((5 : ℝ) / 3)
      ≤ (∑ i ∈ s, u i) * (∑ i ∈ s, w i) ^ ((2 : ℝ) / 3) := by
    refine (Real.rpow_le_rpow hSA hH (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hSu _) (Real.rpow_nonneg hW.le _),
      ← Real.rpow_mul hSu, ← Real.rpow_mul hW.le]
    norm_num
  have hden : nHE s P n * (∑ i ∈ s, P i) ^ ((2 : ℝ) / 3) = (∑ i ∈ s, w i) ^ ((2 : ℝ) / 3) := by
    unfold nHE
    rw [Real.div_rpow hW.le hPt.le]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hPt _).ne'
  have hWr : 0 < (∑ i ∈ s, w i) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hW _
  show Kn (∑ i ∈ s, A i) (∑ i ∈ s, P i) (nHE s P n) ≤ ∑ i ∈ s, u i
  unfold Kn
  rw [hden, div_le_iff₀ hWr]
  exact h53

theorem K_eq_Kn_one (A P : ℝ) : K A P = Kn A P 1 := by
  unfold K Kn
  rw [one_mul]

theorem K_zero_zero : K 0 0 = 0 := by
  unfold K
  rw [Real.zero_rpow (by norm_num), zero_div]

/-- T9-F Finite-family form allowing dry sub-faces (`P i = 0 → A i = 0`, `K 0 0 = 0`). -/
theorem conveyance_subadditive_finset {ι : Type*} (s : Finset ι) (A P : ι → ℝ)
    (h : DrySubfacesValid s A P) :
    K (∑ i ∈ s, A i) (∑ i ∈ s, P i) ≤ ∑ i ∈ s, K (A i) (P i) := by
  obtain ⟨hA, hP, hdry⟩ := h
  classical
  set t := s.filter (fun i => P i ≠ 0) with ht
  have hAt : ∑ i ∈ t, A i = ∑ i ∈ s, A i :=
    sum_filter_of_ne fun i hi hne hPi => hne (hdry i hi hPi)
  have hPt : ∑ i ∈ t, P i = ∑ i ∈ s, P i := sum_filter_of_ne fun i _ hne => hne
  have hKt : ∑ i ∈ t, K (A i) (P i) = ∑ i ∈ s, K (A i) (P i) :=
    sum_filter_of_ne fun i hi hne hPi => hne (by rw [hdry i hi hPi, hPi, K_zero_zero])
  rw [← hAt, ← hPt, ← hKt]
  rcases t.eq_empty_or_nonempty with h0 | hne
  · rw [h0]
    simp [K_zero_zero]
  · have hmem : ∀ i ∈ t, i ∈ s ∧ P i ≠ 0 := fun i hi => mem_filter.1 hi
    have hpos : ∀ i ∈ t, 0 < P i := fun i hi =>
      lt_of_le_of_ne (hP i (hmem i hi).1) (hmem i hi).2.symm
    have hHE := conveyance_subadditive_HE t A P (fun _ => 1)
      ⟨hne, fun i hi => hA i (hmem i hi).1, hpos, fun _ _ => one_pos⟩
    have hn1 : nHE t P (fun _ => (1 : ℝ)) = 1 := by
      unfold nHE
      simp only [Real.one_rpow, mul_one]
      rw [div_self (sum_pos hpos hne).ne', Real.one_rpow]
    rw [hn1] at hHE
    simpa only [K_eq_Kn_one] using hHE

/-- T9 Binary sub-additivity of uniform-`n` conveyance under an equal-WSE split with no interior
interface perimeter: `K(A₁ + A₂, P₁ + P₂) ≤ K(A₁, P₁) + K(A₂, P₂)`. -/
theorem conveyance_subadditive {A₁ A₂ P₁ P₂ : ℝ} (h : FacePairValid A₁ A₂ P₁ P₂) :
    K (A₁ + A₂) (P₁ + P₂) ≤ K A₁ P₁ + K A₂ P₂ := by
  obtain ⟨hP1, hP2, hA1, hA2⟩ := h
  have := conveyance_subadditive_finset (Finset.univ : Finset (Fin 2)) ![A₁, A₂] ![P₁, P₂]
    ⟨by intro i _; fin_cases i <;> simpa,
     by intro i _; fin_cases i
        · exact hP1.le
        · exact hP2.le,
     by intro i _ hi; fin_cases i
        · exact absurd hi hP1.ne'
        · exact absurd hi hP2.ne'⟩
  simpa [Fin.sum_univ_two] using this

/-- T9-lin Scope guard: under **linear** wetted-perimeter-weighted roughness the inequality is
false. Sub-faces `(A, P, n) = (10, 1, 1/10)` and `(1, 10, 1/100)` give `n_P = 1/55` and a coarse
conveyance of exactly `605`, which exceeds the sum of the sub-face conveyances. -/
theorem conveyance_not_subadditive_linear_nP :
    nLin Finset.univ ![(1 : ℝ), 10] ![1 / 10, 1 / 100] = 1 / 55 ∧
      Kn (∑ i : Fin 2, ![(10 : ℝ), 1] i) (∑ i : Fin 2, ![(1 : ℝ), 10] i)
        (nLin Finset.univ ![(1 : ℝ), 10] ![1 / 10, 1 / 100]) = 605 ∧
      ∑ i : Fin 2, Kn (![(10 : ℝ), 1] i) (![(1 : ℝ), 10] i) (![(1 / 10 : ℝ), 1 / 100] i) < 605 := by
  have hn : nLin Finset.univ ![(1 : ℝ), 10] ![1 / 10, 1 / 100] = 1 / 55 := by
    unfold nLin
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  set c : ℝ := (10 : ℝ) ^ ((1 : ℝ) / 3) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hpow : ∀ k : ℕ, c ^ k = (10 : ℝ) ^ ((k : ℝ) / 3) := by
    intro k
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hc3 : c ^ 3 = 10 := by
    rw [hpow 3, show ((3 : ℕ) : ℝ) / 3 = 1 by norm_num, Real.rpow_one]
  have hclt : c < 216 / 100 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [hc3]
    norm_num
  refine ⟨hn, ?_, ?_⟩
  · rw [hn]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (10 : ℝ) + 1 = 11 by norm_num, show (1 : ℝ) + 10 = 11 by norm_num]
    unfold Kn
    have h11 : (11 : ℝ) ^ ((5 : ℝ) / 3) = 11 * (11 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    have hpos : 0 < (11 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    rw [h11]
    field_simp
    norm_num
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold Kn
    have h53 : (10 : ℝ) ^ ((5 : ℝ) / 3) = c ^ 5 := by rw [hpow 5]; norm_num
    have h23 : (10 : ℝ) ^ ((2 : ℝ) / 3) = c ^ 2 := by rw [hpow 2]; norm_num
    rw [h53, h23, Real.one_rpow, Real.one_rpow]
    have hcpos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
    have e1 : c ^ 5 / (1 / 10 * 1) = 100 * c ^ 2 := by
      have : c ^ 5 = 10 * c ^ 2 := by
        rw [show c ^ 5 = c ^ 3 * c ^ 2 by ring, hc3]
      rw [this]; ring
    have e2 : (1 : ℝ) / (1 / 100 * c ^ 2) = 10 * c := by
      rw [div_eq_iff (by positivity)]
      linear_combination (-(1 : ℝ) / 10) * hc3
    rw [e1, e2]
    nlinarith

/-- T9-int Scope guard: if the two sub-faces share an interior interface so that the coarse
perimeter is **less** than `P₁ + P₂`, sub-additivity fails
(`A₁ = A₂ = P₁ = P₂ = 1`, coarse `P = 1`: `ΣK = 2 < K(2, 1) = 2^(5/3)`). -/
theorem conveyance_not_subadditive_interior_perimeter :
    K 1 1 + K 1 1 < K (1 + 1) 1 := by
  unfold K
  rw [Real.one_rpow, Real.one_rpow, div_one, div_one, show (1 : ℝ) + 1 = 2 by norm_num]
  have h := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (y := 1) (z := (5 : ℝ) / 3)
    (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h
  exact h

end FloodLeanSubgridHtabBias
