module

public import FloodLeanSubdomainInterface.Spec.OneWaySubdomainMonotonicity

/-!
Proof plan — `OneWaySubdomainMonotonicity` (`OW.1`–`OW.10`)
Strategy: Discrete maximum principle at an extremal cell: at a minimiser `i` of `x`, the Z-sign
structure gives `(A x) i ≤ (∑ j, A i j) * x i`, at a maximiser the reverse; strictly positive row
sums `≥ γ` then force `A x ≥ 0 → x ≥ 0` and `|x i| ≤ M / γ`. Comparison, perturbation bounds,
uniqueness, and zero-backwater decoupling follow by linearity of `matVec` applied to differences.
Lemmas: `matVec_sub` (proved) · `matVec_le_at_min` (proved) · `matVec_ge_at_max` (proved) ·
  `monotone_operator_nonneg` (proved) · `monotone_operator_sup_bound` (proved) ·
  `monotone_operator_injective` (proved) · `breakout_comparison` (proved) ·
  `breakout_perturbation_bound` (proved) · `breakout_solution_unique` (proved) ·
  `zero_backwater_decoupling` (proved) · `supercritical_backwater_zero` (proved) ·
  `supercritical_one_way_exact` (proved) · `subcritical_backwater_active` (proved)
Paired sign/magnitude probes (standalone L1 model probes; compiled-engine L2 pending):
  `probe_ow_mmatrix_comparison_exact` (sign), `probe_ow_perturbation_magnitude_bound` (magnitude),
  `probe_ow_nonmonotone_operator_falsifier`, `probe_ow_froude_threshold_sweep`,
  `probe_c5_flow_reversal_backwater_counterexample`
first_unjustified_step: The interior operator `A` is a frozen-coefficient monotone Z-matrix with row sums `≥ γ > 0` and the backwater coupling is exactly `κ * max 0 (c - u)`; nonlinear conveyance updates, non-orthogonal-mesh corrections that break the Z-sign pattern, and the actual engine interface condition are not source-anchored here.
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanSubdomainInterface.OneWaySubdomainMonotonicity

-- ---- leaf lemmas

private lemma matVec_sub {n m : Type*} [Fintype m] (A : n → m → ℝ) (x y : m → ℝ) (i : n) :
    matVec A (fun j => x j - y j) i = matVec A x i - matVec A y i := by
  unfold matVec
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private lemma matVec_le_at_min {n : Type*} [Fintype n] (A : n → n → ℝ)
    (hOff : ∀ i j, i ≠ j → A i j ≤ 0) (x : n → ℝ) (i : n) (hmin : ∀ j, x i ≤ x j) :
    matVec A x i ≤ (∑ j, A i j) * x i := by
  unfold matVec
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst hij
    exact le_refl _
  · exact mul_le_mul_of_nonpos_left (hmin j) (hOff i j hij)

private lemma matVec_ge_at_max {n : Type*} [Fintype n] (A : n → n → ℝ)
    (hOff : ∀ i j, i ≠ j → A i j ≤ 0) (x : n → ℝ) (i : n) (hmax : ∀ j, x j ≤ x i) :
    (∑ j, A i j) * x i ≤ matVec A x i := by
  unfold matVec
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst hij
    exact le_refl _
  · exact mul_le_mul_of_nonpos_left (hmax j) (hOff i j hij)

/-- OW.1 Discrete maximum principle: a monotone subgrid operator is inverse-positive,
`A x ≥ 0 → x ≥ 0`. -/
theorem monotone_operator_nonneg {n : Type*} [Fintype n] (A : n → n → ℝ) (γ : ℝ)
    (h : MonotoneSubgridOperator A γ) (x : n → ℝ) (hx : ∀ i, 0 ≤ matVec A x i) :
    ∀ i, 0 ≤ x i := by
  intro i₀
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ x ⟨i₀, Finset.mem_univ i₀⟩
  have hmin : ∀ j, x i ≤ x j := fun j => hi j (Finset.mem_univ j)
  by_contra hneg
  rw [not_le] at hneg
  have hxi : x i < 0 := lt_of_le_of_lt (hmin i₀) hneg
  have h1 := matVec_le_at_min A h.hOffDiag x i hmin
  have h2 := hx i
  have hr := h.hRowSum i
  have hg := h.hGammaPos
  have hrs : 0 < ∑ j, A i j := lt_of_lt_of_le hg hr
  have : (∑ j, A i j) * x i < 0 := mul_neg_of_pos_of_neg hrs hxi
  linarith

/-- OW.2 `l_inf` stability: `|(A x) i| ≤ M` for all `i` implies `|x i| ≤ M / γ`. -/
theorem monotone_operator_sup_bound {n : Type*} [Fintype n] (A : n → n → ℝ) (γ : ℝ)
    (h : MonotoneSubgridOperator A γ) (x : n → ℝ) (M : ℝ)
    (hx : ∀ i, |matVec A x i| ≤ M) :
    ∀ i, |x i| ≤ M / γ := by
  intro i₀
  have hg := h.hGammaPos
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hx i₀)
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ x ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ x ⟨i₀, Finset.mem_univ i₀⟩
  have hmax : ∀ j, x j ≤ x imax := fun j => himax j (Finset.mem_univ j)
  have hmin : ∀ j, x imin ≤ x j := fun j => himin j (Finset.mem_univ j)
  -- upper bound at the maximiser
  have hup : x imax * γ ≤ M := by
    by_cases hpos : 0 ≤ x imax
    · have h1 := matVec_ge_at_max A h.hOffDiag x imax hmax
      have h2 := (abs_le.mp (hx imax)).2
      have hr := h.hRowSum imax
      have : γ * x imax ≤ (∑ j, A imax j) * x imax := mul_le_mul_of_nonneg_right hr hpos
      linarith
    · rw [not_le] at hpos
      have : x imax * γ < 0 := mul_neg_of_neg_of_pos hpos hg
      linarith
  have hlo : -M ≤ x imin * γ := by
    by_cases hneg : x imin ≤ 0
    · have h1 := matVec_le_at_min A h.hOffDiag x imin hmin
      have h2 := (abs_le.mp (hx imin)).1
      have hr := h.hRowSum imin
      have : (∑ j, A imin j) * x imin ≤ γ * x imin := mul_le_mul_of_nonpos_right hr hneg
      linarith
    · rw [not_le] at hneg
      have : 0 < x imin * γ := mul_pos hneg hg
      linarith
  have hu : x i₀ ≤ M / γ := by
    rw [le_div_iff₀ hg]
    have := hmax i₀
    nlinarith
  have hl : -M / γ ≤ x i₀ := by
    rw [div_le_iff₀ hg]
    have := hmin i₀
    nlinarith
  rw [abs_le]
  exact ⟨by rw [← neg_div]; exact hl, hu⟩

/-- OW.3 Uniqueness: a monotone subgrid operator is injective. -/
theorem monotone_operator_injective {n : Type*} [Fintype n] (A : n → n → ℝ) (γ : ℝ)
    (h : MonotoneSubgridOperator A γ) (x y : n → ℝ)
    (hxy : ∀ i, matVec A x i = matVec A y i) : x = y := by
  have h1 := monotone_operator_nonneg A γ h (fun j => x j - y j)
    (fun i => by rw [matVec_sub, hxy i, sub_self])
  have h2 := monotone_operator_nonneg A γ h (fun j => y j - x j)
    (fun i => by rw [matVec_sub, hxy i, sub_self])
  funext i
  have a := h1 i
  have b := h2 i
  linarith

/-- OW.4 Comparison principle for one-way breakout: raising the interface stage
(`hΓ₁ ≤ hΓ₂`, i.e. `δhΓ ≥ 0`) can only raise every interior stage (`h₁ ≤ h₂`). -/
theorem breakout_comparison {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (B : n → m → ℝ) (γ β : ℝ) (h : OneWayBreakoutValid A B γ β)
    (r : n → ℝ) (hΓ₁ hΓ₂ : m → ℝ) (h₁ h₂ : n → ℝ)
    (hs₁ : IsSubdomainSolution A B r hΓ₁ h₁) (hs₂ : IsSubdomainSolution A B r hΓ₂ h₂)
    (hle : ∀ k, hΓ₁ k ≤ hΓ₂ k) :
    ∀ i, h₁ i ≤ h₂ i := by
  have hd := monotone_operator_nonneg A γ h.hMono (fun j => h₂ j - h₁ j) (fun i => by
    rw [matVec_sub, hs₁ i, hs₂ i]
    have : 0 ≤ matVec B (fun k => hΓ₂ k - hΓ₁ k) i := by
      unfold matVec
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (h.hBNonneg i k) (by linarith [hle k]))
    rw [matVec_sub] at this
    linarith)
  intro i
  have := hd i
  linarith

/-- OW.5 Exact perturbation bound: an interface stage rise `0 ≤ δhΓ ≤ δ` produces an interior
rise `0 ≤ δh ≤ β δ / γ` (paired magnitude bound for the OW.4 sign result). -/
theorem breakout_perturbation_bound {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (B : n → m → ℝ) (γ β : ℝ) (h : OneWayBreakoutValid A B γ β)
    (r : n → ℝ) (hΓ₁ hΓ₂ : m → ℝ) (h₁ h₂ : n → ℝ)
    (hs₁ : IsSubdomainSolution A B r hΓ₁ h₁) (hs₂ : IsSubdomainSolution A B r hΓ₂ h₂)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ k, hΓ₁ k ≤ hΓ₂ k ∧ hΓ₂ k - hΓ₁ k ≤ δ) :
    ∀ i, 0 ≤ h₂ i - h₁ i ∧ h₂ i - h₁ i ≤ β * δ / γ := by
  have hdiff : ∀ i, matVec A (fun j => h₂ j - h₁ j) i =
      matVec B (fun k => hΓ₂ k - hΓ₁ k) i := by
    intro i
    rw [matVec_sub, matVec_sub, hs₁ i, hs₂ i]
    ring
  have hBbound : ∀ i, |matVec B (fun k => hΓ₂ k - hΓ₁ k) i| ≤ β * δ := by
    intro i
    have hnn : 0 ≤ matVec B (fun k => hΓ₂ k - hΓ₁ k) i := by
      unfold matVec
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (h.hBNonneg i k) (by linarith [(hδ k).1]))
    rw [abs_of_nonneg hnn]
    have hle : matVec B (fun k => hΓ₂ k - hΓ₁ k) i ≤ (∑ k, B i k) * δ := by
      unfold matVec
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hδ k).2 (h.hBNonneg i k))
    have := mul_le_mul_of_nonneg_right (h.hBRow i) hδ0
    linarith
  have hsup := monotone_operator_sup_bound A γ h.hMono (fun j => h₂ j - h₁ j) (β * δ)
    (fun i => by rw [hdiff i]; exact hBbound i)
  have hcmp := breakout_comparison A B γ β h r hΓ₁ hΓ₂ h₁ h₂ hs₁ hs₂ (fun k => (hδ k).1)
  intro i
  refine ⟨by linarith [hcmp i], ?_⟩
  have := hsup i
  exact le_trans (le_abs_self _) this

/-- OW.6 Determinism: for fixed data, the one-way breakout interior solve is unique. -/
theorem breakout_solution_unique {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (B : n → m → ℝ) (γ β : ℝ) (h : OneWayBreakoutValid A B γ β)
    (r : n → ℝ) (hΓ : m → ℝ) (h₁ h₂ : n → ℝ)
    (hs₁ : IsSubdomainSolution A B r hΓ h₁) (hs₂ : IsSubdomainSolution A B r hΓ h₂) :
    h₁ = h₂ :=
  monotone_operator_injective A γ h.hMono h₁ h₂ (fun i => by rw [hs₁ i, hs₂ i])

/-- OW.7 Exact one-way decoupling: if the downstream-to-upstream (backwater) coupling vanishes,
the upstream subdomain solution is independent of the downstream stage. -/
theorem zero_backwater_decoupling {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (γ : ℝ) (h : MonotoneSubgridOperator A γ) (B : n → m → ℝ) (hB0 : ∀ i k, B i k = 0)
    (r : n → ℝ) (hD₁ hD₂ : m → ℝ) (h₁ h₂ : n → ℝ)
    (hs₁ : IsSubdomainSolution A B r hD₁ h₁) (hs₂ : IsSubdomainSolution A B r hD₂ h₂) :
    h₁ = h₂ := by
  have hz : ∀ (hD : m → ℝ) i, matVec B hD i = 0 := by
    intro hD i
    unfold matVec
    exact Finset.sum_eq_zero (fun k _ => by rw [hB0 i k, zero_mul])
  exact monotone_operator_injective A γ h h₁ h₂ (fun i => by rw [hs₁ i, hs₂ i, hz, hz])

/-- OW.8 Supercritical interface outflow (`c ≤ u`): both characteristic speeds point out of
the upstream subdomain (`u - c ≥ 0`, `u + c > 0`) and the backwater coupling vanishes. -/
theorem supercritical_backwater_zero (κ u c : ℝ) (h : SupercriticalOutflow κ u c) :
    backwaterCoupling κ u c = 0 ∧ 0 ≤ u - c ∧ 0 < u + c := by
  have hc := h.hCelerityPos
  have hf := h.hFroude
  refine ⟨?_, by linarith, by linarith⟩
  unfold backwaterCoupling
  rw [max_eq_left (by linarith), mul_zero]

/-- OW.9 Exact one-way breakout validity at supercritical interfaces: when every interface
face is supercritical, the upstream interior solve with backwater coupling
`κ * max 0 (c - u)` is independent of the downstream stage. -/
theorem supercritical_one_way_exact {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (γ : ℝ) (hA : MonotoneSubgridOperator A γ) (κ : n → m → ℝ) (u c : m → ℝ)
    (hsup : ∀ i k, SupercriticalOutflow (κ i k) (u k) (c k))
    (r : n → ℝ) (hD₁ hD₂ : m → ℝ) (h₁ h₂ : n → ℝ)
    (hs₁ : IsSubdomainSolution A (fun i k => backwaterCoupling (κ i k) (u k) (c k)) r hD₁ h₁)
    (hs₂ : IsSubdomainSolution A (fun i k => backwaterCoupling (κ i k) (u k) (c k)) r hD₂ h₂) :
    h₁ = h₂ :=
  zero_backwater_decoupling A γ hA _ (fun i k => (supercritical_backwater_zero _ _ _ (hsup i k)).1)
    r hD₁ hD₂ h₁ h₂ hs₁ hs₂

/-- OW.10 Subcritical interface (`u < c`) with `κ > 0`: the backwater coupling is strictly
positive, so the one-way decoupling hypothesis of OW.7 genuinely fails. -/
theorem subcritical_backwater_active (κ u c : ℝ) (hκ : 0 < κ) (hsub : u < c) :
    0 < backwaterCoupling κ u c := by
  unfold backwaterCoupling
  rw [max_eq_right (by linarith)]
  exact mul_pos hκ (by linarith)

end FloodLeanSubdomainInterface.OneWaySubdomainMonotonicity
