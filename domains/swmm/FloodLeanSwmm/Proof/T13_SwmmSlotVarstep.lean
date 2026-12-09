module

public import FloodLeanSwmm.Spec.T13_SwmmSlotVarstep
public import FloodLeanSwmm.Core.GraphEnergy

/-! T13 prover file for `SwmmSlotVarstep`: leaf lemmas first, then the frozen statements
under their frozen names. Do not change a statement copied from Challenge. -/

@[expose] public section

open Finset Matrix FloodLeanSwmm.Core
namespace FloodLeanSwmm.SwmmSlotVarstep

-- ---- leaf lemmas

private lemma foldl_min_le_init {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (init : ℝ), l.foldl (fun acc x => min acc (f x)) init ≤ init
  | [], _ => le_refl _
  | x :: xs, init => (foldl_min_le_init f xs (min init (f x))).trans (min_le_left _ _)

private lemma foldl_min_le_mem {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (init : ℝ) {x : α}, x ∈ l →
      l.foldl (fun acc y => min acc (f y)) init ≤ f x
  | [], _, _, h => by cases h
  | y :: xs, init, x, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hx
    · exact (foldl_min_le_init f xs (min init (f x))).trans (min_le_right _ _)
    · exact foldl_min_le_mem f xs (min init (f y)) hx

private lemma foldl_min_nonneg {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (init : ℝ), 0 ≤ init → (∀ x ∈ l, 0 ≤ f x) →
      0 ≤ l.foldl (fun acc x => min acc (f x)) init
  | [], _, h0, _ => h0
  | x :: xs, init, h0, hf => by
    simp only [List.foldl_cons]
    exact foldl_min_nonneg f xs (min init (f x))
      (le_min h0 (hf x (List.mem_cons_self ..)))
      (fun y hy => hf y (List.mem_cons_of_mem _ hy))

private lemma foldl_min_eq_init {α : Type*} (f : α → ℝ) :
    ∀ (l : List α) (init : ℝ), (∀ x ∈ l, init ≤ f x) →
      l.foldl (fun acc x => min acc (f x)) init = init
  | [], _, _ => rfl
  | x :: xs, init, hf => by
    simp only [List.foldl_cons]
    rw [min_eq_left (hf x (List.mem_cons_self ..))]
    exact foldl_min_eq_init f xs init (fun y hy => hf y (List.mem_cons_of_mem _ hy))

private lemma quad_root_complex_norm_eq {b c : ℝ} (hdisc : b ^ 2 ≤ 4 * c) {z : ℂ}
    (hz : z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0) :
    ‖z‖ ^ 2 = c := by
  have hre : z.re ^ 2 - z.im ^ 2 - b * z.re + c = 0 := by
    have h0 := congrArg Complex.re hz
    simp [sq, Complex.mul_re] at h0
    linarith
  have him : z.im * (2 * z.re - b) = 0 := by
    have h0 := congrArg Complex.im hz
    simp [sq, Complex.mul_im] at h0
    linarith
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rcases mul_eq_zero.mp him with him0 | hre2
  · have hquad : (2 * z.re - b) ^ 2 = b ^ 2 - 4 * c := by
      rw [him0] at hre
      nlinarith
    have hsq : (2 * z.re - b) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.re - b)]
    have hreb : 2 * z.re = b := by nlinarith
    rw [hnorm, him0]
    nlinarith
  · rw [hnorm]
    have hb : b = 2 * z.re := by linarith
    rw [hb] at hre
    linarith

private lemma quad_root_real_of_disc_pos {b c : ℝ} (hdisc : 0 < b ^ 2 - 4 * c) {z : ℂ}
    (hz : z ^ 2 - (b : ℂ) * z + (c : ℂ) = 0) :
    z.im = 0 ∧ (z.re = (b - Real.sqrt (b ^ 2 - 4 * c)) / 2 ∨
      z.re = (b + Real.sqrt (b ^ 2 - 4 * c)) / 2) := by
  have hre : z.re ^ 2 - z.im ^ 2 - b * z.re + c = 0 := by
    have h0 := congrArg Complex.re hz
    simp [sq, Complex.mul_re] at h0
    linarith
  have him : z.im * (2 * z.re - b) = 0 := by
    have h0 := congrArg Complex.im hz
    simp [sq, Complex.mul_im] at h0
    linarith
  have him0 : z.im = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact h
    · exfalso
      have hsq : 4 * z.im ^ 2 = -(b ^ 2 - 4 * c) := by nlinarith
      nlinarith [sq_nonneg z.im]
  refine ⟨him0, ?_⟩
  have hsq : (2 * z.re - b) ^ 2 = (Real.sqrt (b ^ 2 - 4 * c)) ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hdisc)]
    rw [him0] at hre
    nlinarith
  have hfac : (2 * z.re - b - Real.sqrt (b ^ 2 - 4 * c)) *
      (2 * z.re - b + Real.sqrt (b ^ 2 - 4 * c)) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · right; linarith
  · left; linarith

private lemma passPoly_real_root_le_neg_one {ω μ : ℝ} (hω : 0 < ω) (_hω1 : ω ≤ 1)
    (hge : picardThreshold ω ≤ μ) :
    ∃ r : ℝ, passPoly ω μ (r : ℂ) = 0 ∧ r ≤ -1 := by
  set b : ℝ := 2 * (1 - ω) - ω ^ 2 * μ / 2
  set c : ℝ := (1 - ω) ^ 2
  have h1bc : 1 + b + c ≤ 0 := by
    have hmul : 2 * (2 - ω) ^ 2 ≤ ω ^ 2 * μ := by
      unfold picardThreshold at hge
      rw [div_pow] at hge
      have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
      have := (mul_le_mul_iff_of_pos_right hω2).mpr hge
      field_simp at this
      linarith
    dsimp only [b, c]
    linarith
  have hdisc_nonneg : 0 ≤ b ^ 2 - 4 * c := by
    have hrel : b ^ 2 - 4 * c = (b + 2) ^ 2 - 4 * (1 + b + c) := by ring
    nlinarith [sq_nonneg (b + 2)]
  set r : ℝ := (b - Real.sqrt (b ^ 2 - 4 * c)) / 2
  refine ⟨r, ?_, ?_⟩
  · unfold passPoly
    have hreal : r ^ 2 - b * r + c = 0 := by
      have hsq : (Real.sqrt (b ^ 2 - 4 * c)) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc_nonneg
      dsimp only [r]
      nlinarith
    have hcast : ((r ^ 2 - b * r + c : ℝ) : ℂ) = 0 := by exact_mod_cast hreal
    simpa [b, c] using hcast
  · have hsqrt : b + 2 ≤ Real.sqrt (b ^ 2 - 4 * c) := by
      by_cases hb2 : b + 2 ≤ 0
      · exact hb2.trans (Real.sqrt_nonneg _)
      · push Not at hb2
        have hsq_le : (b + 2) ^ 2 ≤ b ^ 2 - 4 * c := by nlinarith
        calc b + 2 = Real.sqrt ((b + 2) ^ 2) := (Real.sqrt_sq (le_of_lt hb2)).symm
          _ ≤ Real.sqrt (b ^ 2 - 4 * c) := Real.sqrt_le_sqrt hsq_le
    dsimp only [r]
    linarith

private lemma passPoly_norm_eq_one_sub_omega {ω μ : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1)
    (hμ : 0 ≤ μ) (hμ_le : ω ^ 2 * μ ≤ 8 * (1 - ω)) {z : ℂ} (hz : passPoly ω μ z = 0) :
    ‖z‖ = 1 - ω := by
  set b : ℝ := 2 * (1 - ω) - ω ^ 2 * μ / 2
  set c : ℝ := (1 - ω) ^ 2
  have hdisc : b ^ 2 ≤ 4 * c := by
    have hfac : b ^ 2 - 4 * c = (ω ^ 2 * μ / 4) * (ω ^ 2 * μ - 8 * (1 - ω)) := by
      dsimp only [b, c]; ring
    have h1 : 0 ≤ ω ^ 2 * μ / 4 := by positivity
    nlinarith
  have hnsq : ‖z‖ ^ 2 = (1 - ω) ^ 2 := quad_root_complex_norm_eq hdisc hz
  have hnn1 : 0 ≤ ‖z‖ := norm_nonneg z
  have hnn2 : 0 ≤ 1 - ω := by linarith
  nlinarith

private lemma matrix_fin2_exists_mulVec_zero_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M *ᵥ v = 0) ↔ M.det = 0 := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have hdet : M.det = a * d - b * c := by
    simp [Matrix.det_fin_two, a, b, c, d]
  rw [hdet]
  constructor
  · rintro ⟨v, hv_ne, hMv⟩
    have h0 : a * v 0 + b * v 1 = 0 := by
      have := congrFun hMv 0
      simpa [mulVec, dotProduct, Fin.sum_univ_two, a, b] using this
    have h1 : c * v 0 + d * v 1 = 0 := by
      have := congrFun hMv 1
      simpa [mulVec, dotProduct, Fin.sum_univ_two, c, d] using this
    have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv_ne
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hv_or with hv0 | hv1
    · have hprod : (a * d - b * c) * v 0 = 0 := by
        calc (a * d - b * c) * v 0
            = d * (a * v 0 + b * v 1) - b * (c * v 0 + d * v 1) := by ring
          _ = 0 := by rw [h0, h1]; ring
      exact (mul_eq_zero.mp hprod).resolve_right hv0
    · have hprod : (a * d - b * c) * v 1 = 0 := by
        calc (a * d - b * c) * v 1
            = a * (c * v 0 + d * v 1) - c * (a * v 0 + b * v 1) := by ring
          _ = 0 := by rw [h0, h1]; ring
      exact (mul_eq_zero.mp hprod).resolve_right hv1
  · intro hdet0
    by_cases hab : a = 0 ∧ b = 0
    · by_cases hcd : c = 0 ∧ d = 0
      · refine ⟨![1, 0], ?_, ?_⟩
        · intro h
          have := congrFun h 0
          simp at this
        · funext i
          fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, a, b, c, d, hab.1, hab.2, hcd.1, hcd.2]
      · refine ⟨![-d, c], ?_, ?_⟩
        · intro h
          apply hcd
          have h0 := congrFun h 0
          have h1 := congrFun h 1
          simp at h0 h1
          exact ⟨h1, h0⟩
        · funext i
          fin_cases i
          · simp [mulVec, dotProduct, Fin.sum_univ_two, a, b, hab.1, hab.2]
          · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Pi.zero_apply]
            change c * (-d) + d * c = 0
            ring
    · refine ⟨![-b, a], ?_, ?_⟩
      · intro h
        apply hab
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp at h0 h1
        exact ⟨h1, h0⟩
      · funext i
        fin_cases i
        · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.zero_apply]
          change a * (-b) + b * a = 0
          ring
        · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.zero_apply]
          change c * (-b) + d * a = 0
          linear_combination hdet0

private lemma picardModeMatrix_det_eq_passPoly (ω μ : ℝ) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (picardModeMatrix ω μ).map Complex.ofReal) = passPoly ω μ z := by
  simp [Matrix.det_fin_two, picardModeMatrix, passPoly]
  ring

private lemma isModeEigenvalue_iff_passPoly (ω μ : ℝ) (z : ℂ) :
    IsModeEigenvalue ω μ z ↔ passPoly ω μ z = 0 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (picardModeMatrix ω μ).map Complex.ofReal
  have heq : IsModeEigenvalue ω μ z ↔ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M *ᵥ v = 0 := by
    unfold IsModeEigenvalue
    refine exists_congr fun v => and_congr_right fun _ => ?_
    have hMv : M *ᵥ v = z • v - (picardModeMatrix ω μ).map Complex.ofReal *ᵥ v := by
      simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hMv, sub_eq_zero, eq_comm]
  rw [heq, matrix_fin2_exists_mulVec_zero_iff, picardModeMatrix_det_eq_passPoly]

private lemma offSum_scale {n : Type*} [Fintype n] [DecidableEq n]
    (K : n → n → ℝ) (s : ℝ) (i : n) :
    offSum (fun a b => s * K a b) i = s * offSum K i := by
  unfold offSum
  rw [Finset.mul_sum]

private lemma sum_weighted_sq_pos {n : Type*} [Fintype n] {m v : n → ℝ}
    (hm : ∀ i, 0 < m i) (hv : v ≠ 0) :
    0 < ∑ i, m i * v i ^ 2 := by
  have hex : ∃ i₀ : n, v i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hterm : 0 < m i₀ * v i₀ ^ 2 := mul_pos (hm i₀) (sq_pos_of_ne_zero hi₀)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hm i)) (sq_nonneg (v i)))
    ⟨i₀, Finset.mem_univ i₀, hterm⟩

-- ---- frozen statements (must match Challenge/T13_SwmmSlotVarstep.lean exactly)

/-- T13.1a [H] Elementary helper: for any valid Preissmann-slot pipe (`g, A_full, T_slot, L > 0`),
the slot gravity-wave celerity `c_slot = sqrt(g * A_full / T_slot)` is strictly positive and
squares to `g * A_full / T_slot`. -/
theorem slot_wave_speed_pos {p : SlotPipeParams} (hp : p.Valid) :
    0 < slotWaveSpeed p ∧ (slotWaveSpeed p) ^ 2 = p.g * p.A_full / p.T_slot := by
  have harg : 0 < p.g * p.A_full / p.T_slot :=
    div_pos (mul_pos hp.hg hp.hA) hp.hT
  exact ⟨Real.sqrt_pos.mpr harg, Real.sq_sqrt (le_of_lt harg)⟩

/-- T13.1b [H] Elementary helper: for any valid Preissmann-slot pipe, the Courant step
`dt_cfl = L / (|v| + c_slot)` is strictly positive, bounded above by `L / c_slot`, and
satisfies `dt_cfl * (|v| + c_slot) = L`. -/
theorem slot_courant_bound {p : SlotPipeParams} (hp : p.Valid) :
    0 < slotCourantStep p ∧
    slotCourantStep p ≤ p.L / slotWaveSpeed p ∧
    slotCourantStep p * (|p.v| + slotWaveSpeed p) = p.L := by
  have hc : 0 < slotWaveSpeed p := (slot_wave_speed_pos hp).1
  have hden : 0 < |p.v| + slotWaveSpeed p := by linarith [abs_nonneg p.v]
  refine ⟨div_pos hp.hL hden, ?_, div_mul_cancel₀ p.L (ne_of_gt hden)⟩
  exact div_le_div_of_nonneg_left (le_of_lt hp.hL) hc (by linarith [abs_nonneg p.v])

/-- T13.2a [H] Whenever all conduits satisfy the `getLinkStep` skip flag (`isSurcharged = true`)
and all nodes are outfalls or at/above crown, unpatched `getVariableStep` skips every element
and returns `maxStep` unchanged. -/
theorem unpatched_varstep_returns_maxStep_when_all_surcharged
    {maxStep : ℝ} {links : List LinkStepState} {nodes : List NodeStepState}
    (hlinks : ∀ lk ∈ links, lk.isSurcharged = true)
    (hnodes : ∀ nd ∈ nodes, nd.isOutfall = true ∨ nd.crownDepth ≤ nd.depth + nd.fudge) :
    unpatchedVariableStep maxStep links nodes = maxStep := by
  unfold unpatchedVariableStep
  have h1 : links.foldl (fun acc lk => min acc (linkStepContrib maxStep lk)) maxStep = maxStep := by
    apply foldl_min_eq_init
    intro lk hlk
    simp [linkStepContrib, hlinks lk hlk]
  rw [h1]
  apply foldl_min_eq_init
  intro nd hnd
  simp [nodeStepContrib, hnodes nd hnd]

/-- T13.2b [H] Unpatched `getVariableStep` bypass is unbounded on a coupled 1-pipe surcharged
network in the abstract `SlotPipeParams.Valid` parameter space: for any `maxStep > 0` and
target threshold `M > 0`, there exist valid pipe parameters `p`, a 1-link list `[lk]` with
`lk.freeStep = slotCourantStep p`, and a 1-node list `[nd]` with `nd.surfArea = p.T_slot * p.L / 2`
and `nd.conductanceRate = p.g * p.A_full / p.L` such that on THAT SAME network:
(i) unpatched `getVariableStep` returns `maxStep`,
(ii) the coupled 1-node mode stiffness `μ` at `dt = maxStep` equals
`2 * (slotWaveSpeed p * maxStep / p.L)²`,
(iii) both `μ` and `maxStep / slotCourantStep p` strictly exceed `M`, and
(iv) `picardModeMatrix (1 / 2) μ` has an explicit real unstable eigenvalue `r ≤ -1`.
(Note: in SWMM `getSlotWidth` enforces a Sjöberg floor `T_slot ≥ 0.01 * wMax` rather than
allowing `T_slot → 0`; concrete pipes such as #247 still exceed `μ = 18`.) -/
theorem unpatched_varstep_bypass_unbounded {maxStep M : ℝ}
    (hmax : 0 < maxStep) (hM : 0 < M) :
    ∃ (p : SlotPipeParams) (lk : LinkStepState) (nd : NodeStepState),
      p.Valid ∧
      lk.isSurcharged = true ∧
      lk.freeStep = slotCourantStep p ∧
      nd.IsSurcharged ∧
      nd.surfArea = p.T_slot * p.L / 2 ∧
      nd.conductanceRate = p.g * p.A_full / p.L ∧
      unpatchedVariableStep maxStep [lk] [nd] = maxStep ∧
      let κ_rate : Fin 1 → ℝ := fun _ => nd.conductanceRate
      let m : Fin 1 → ℝ := fun _ => nd.surfArea
      let μ : ℝ :=
        maxStep * edgeEnergy (fun _ _ => (0 : ℝ)) (fun i => maxStep * κ_rate i) (fun _ => 1) /
          ∑ i : Fin 1, m i * (1 : ℝ) ^ 2
      μ = 2 * (slotWaveSpeed p * maxStep / p.L) ^ 2 ∧
      M < μ ∧
      M < maxStep / slotCourantStep p ∧
      (∃ r : ℝ, IsModeEigenvalue (1 / 2) μ (r : ℂ) ∧ r ≤ -1) := by
  set B : ℝ := max M 18
  have hB_pos : 0 < B := lt_of_lt_of_le hM (le_max_left M 18)
  have hM_le_B : M ≤ B := le_max_left M 18
  have h18_le_B : (18 : ℝ) ≤ B := le_max_right M 18
  set T : ℝ := maxStep ^ 2 / (B + 1) ^ 2
  have hT_pos : 0 < T := div_pos (sq_pos_of_pos hmax) (sq_pos_of_pos (by linarith))
  let p : SlotPipeParams := ⟨1, 1, T, 1, 0⟩
  have hp : p.Valid := ⟨by norm_num, by norm_num, hT_pos, by norm_num⟩
  let lk : LinkStepState := ⟨true, slotCourantStep p⟩
  let nd : NodeStepState := ⟨false, false, 2, 1, 1 / 10000, 0, p.T_slot * p.L / 2, p.g * p.A_full / p.L⟩
  refine ⟨p, lk, nd, hp, rfl, rfl, ⟨rfl, by norm_num, by norm_num⟩, rfl, rfl, ?_, ?_⟩
  · exact unpatched_varstep_returns_maxStep_when_all_surcharged
      (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; rfl)
      (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; right; norm_num)
  · dsimp only
    have hc_sq : (slotWaveSpeed p) ^ 2 = (B + 1) ^ 2 / maxStep ^ 2 := by
      have h := (slot_wave_speed_pos hp).2
      simp only [p, one_mul, T] at h
      rw [h]
      field_simp
    have hμ_eq :
        maxStep * edgeEnergy (fun _ _ => (0 : ℝ)) (fun _ : Fin 1 => maxStep * nd.conductanceRate) (fun _ => 1) /
          ∑ _ : Fin 1, nd.surfArea * (1 : ℝ) ^ 2 =
        2 * (slotWaveSpeed p * maxStep / p.L) ^ 2 := by
      have hcsq : (slotWaveSpeed p) ^ 2 = p.g * p.A_full / p.T_slot := (slot_wave_speed_pos hp).2
      have hTne : p.T_slot ≠ 0 := ne_of_gt hp.hT
      have hLne : p.L ≠ 0 := ne_of_gt hp.hL
      simp only [edgeEnergy, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, one_pow, mul_one, nd]
      rw [div_pow, mul_pow, hcsq]
      field_simp
    have hμ_val : 2 * (slotWaveSpeed p * maxStep / p.L) ^ 2 = 2 * (B + 1) ^ 2 := by
      have hL : p.L = 1 := rfl
      rw [hL, div_one, mul_pow, hc_sq]
      field_simp
    have hμ_gt_B : B < 2 * (B + 1) ^ 2 := by nlinarith
    have hμ_gt_M : M < maxStep * edgeEnergy (fun _ _ => (0 : ℝ)) (fun _ : Fin 1 => maxStep * nd.conductanceRate) (fun _ => 1) /
        ∑ _ : Fin 1, nd.surfArea * (1 : ℝ) ^ 2 := by
      rw [hμ_eq, hμ_val]
      linarith
    have hμ_ge_18 : (18 : ℝ) ≤ maxStep * edgeEnergy (fun _ _ => (0 : ℝ)) (fun _ : Fin 1 => maxStep * nd.conductanceRate) (fun _ => 1) /
        ∑ _ : Fin 1, nd.surfArea * (1 : ℝ) ^ 2 := by
      rw [hμ_eq, hμ_val]
      linarith
    have hc : slotWaveSpeed p = (B + 1) / maxStep := by
      have hc_pos : 0 < slotWaveSpeed p := (slot_wave_speed_pos hp).1
      have hc_sq2 : (slotWaveSpeed p) ^ 2 = ((B + 1) / maxStep) ^ 2 := by
        rw [div_pow, hc_sq]
      have hrhs_nn : 0 ≤ (B + 1) / maxStep := le_of_lt (div_pos (by linarith) hmax)
      nlinarith
    have hdt : maxStep / slotCourantStep p = B + 1 := by
      unfold slotCourantStep
      have hv : p.v = 0 := rfl
      have hL : p.L = 1 := rfl
      rw [hv, hL, abs_zero, zero_add, hc]
      field_simp
    refine ⟨hμ_eq, hμ_gt_M, by linarith, ?_⟩
    have hthr : picardThreshold (1 / 2) = 18 := by unfold picardThreshold; norm_num
    have hge_thr : picardThreshold (1 / 2) ≤
        maxStep * edgeEnergy (fun _ _ => (0 : ℝ)) (fun _ : Fin 1 => maxStep * nd.conductanceRate) (fun _ => 1) /
          ∑ _ : Fin 1, nd.surfArea * (1 : ℝ) ^ 2 := by
      rw [hthr]; exact hμ_ge_18
    rcases passPoly_real_root_le_neg_one (ω := 1 / 2) (by norm_num) (by norm_num) hge_thr with ⟨r, hroot, hr⟩
    exact ⟨r, (isModeEigenvalue_iff_passPoly _ _ _).mpr hroot, hr⟩

/-- T13.3a [H] Exact coupled Picard stability threshold: for under-relaxation `ω ∈ (0, 1]`
and mode parameter `μ = dt * λ_k ≥ 0`, every eigenvalue of `picardModeMatrix ω μ`
(equivalently every root of `passPoly ω μ`) lies strictly inside the unit disk iff
`μ < 2 * ((2 - ω) / ω)²`; whenever `μ ≥ 2 * ((2 - ω) / ω)²`, an explicit real root
`r ≤ -1` witnesses divergence. -/
theorem slot_picard_stability_threshold {ω μ : ℝ}
    (hω : 0 < ω) (hω1 : ω ≤ 1) (hμ : 0 ≤ μ) :
    ((∀ z : ℂ, passPoly ω μ z = 0 → ‖z‖ < 1) ↔ μ < picardThreshold ω) ∧
    (picardThreshold ω ≤ μ → ∃ r : ℝ, passPoly ω μ (r : ℂ) = 0 ∧ r ≤ -1) := by
  refine ⟨⟨?_, ?_⟩, fun hge => passPoly_real_root_le_neg_one hω hω1 hge⟩
  · intro hall
    by_contra hlt
    push Not at hlt
    rcases passPoly_real_root_le_neg_one hω hω1 hlt with ⟨r, hroot, hr⟩
    have hnorm := hall (r : ℂ) hroot
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    have habs : 1 ≤ |r| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith
  · intro hlt z hz
    set b : ℝ := 2 * (1 - ω) - ω ^ 2 * μ / 2
    set c : ℝ := (1 - ω) ^ 2
    by_cases hdisc : b ^ 2 ≤ 4 * c
    · have hnsq : ‖z‖ ^ 2 = (1 - ω) ^ 2 := quad_root_complex_norm_eq hdisc hz
      have hnn : 0 ≤ ‖z‖ := norm_nonneg z
      have h1ω : 0 ≤ 1 - ω := by linarith
      have heq : ‖z‖ = 1 - ω := by nlinarith
      linarith
    · push Not at hdisc
      have hdisc_pos : 0 < b ^ 2 - 4 * c := by linarith
      rcases quad_root_real_of_disc_pos hdisc_pos hz with ⟨him0, hre⟩
      have h1bc : 0 < 1 + b + c := by
        have hmul : ω ^ 2 * μ < 2 * (2 - ω) ^ 2 := by
          unfold picardThreshold at hlt
          rw [div_pow] at hlt
          have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
          have := (mul_lt_mul_iff_of_pos_right hω2).mpr hlt
          field_simp at this
          linarith
        dsimp only [b, c]
        linarith
      have hb2_pos : 0 < b + 2 := by
        have hmul : ω ^ 2 * μ < 2 * (2 - ω) ^ 2 := by
          unfold picardThreshold at hlt
          rw [div_pow] at hlt
          have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
          have := (mul_lt_mul_iff_of_pos_right hω2).mpr hlt
          field_simp at this
          linarith
        have hpos : 0 < ω * (2 - ω) := mul_pos hω (by linarith)
        dsimp only [b]
        nlinarith
      have hb_neg : b < -2 * (1 - ω) := by
        have hfac : b ^ 2 - 4 * c = (ω ^ 2 * μ / 4) * (ω ^ 2 * μ - 8 * (1 - ω)) := by
          dsimp only [b, c]; ring
        have hω2μ_gt : 8 * (1 - ω) < ω ^ 2 * μ := by
          by_contra hle
          push Not at hle
          have h1 : 0 ≤ ω ^ 2 * μ / 4 := by positivity
          nlinarith
        dsimp only [b]
        linarith
      have hsqrt_lt : Real.sqrt (b ^ 2 - 4 * c) < b + 2 := by
        have hsq : b ^ 2 - 4 * c < (b + 2) ^ 2 := by nlinarith
        calc Real.sqrt (b ^ 2 - 4 * c) < Real.sqrt ((b + 2) ^ 2) :=
              Real.sqrt_lt_sqrt (le_of_lt hdisc_pos) hsq
          _ = b + 2 := Real.sqrt_sq (le_of_lt hb2_pos)
      have hsqrt_le_neg_b : Real.sqrt (b ^ 2 - 4 * c) ≤ -b := by
        have hcn : 0 ≤ c := sq_nonneg (1 - ω)
        have hsq : b ^ 2 - 4 * c ≤ (-b) ^ 2 := by nlinarith
        calc Real.sqrt (b ^ 2 - 4 * c) ≤ Real.sqrt ((-b) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = -b := Real.sqrt_sq (by linarith)
      have hnorm : ‖z‖ = |z.re| := by
        have hnsq : ‖z‖ ^ 2 = z.re ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, him0]
          ring
        have habs : |z.re| ^ 2 = z.re ^ 2 := sq_abs z.re
        nlinarith [norm_nonneg z, abs_nonneg z.re]
      rw [hnorm, abs_lt]
      rcases hre with hr | hr
      · rw [hr]
        constructor <;> linarith [Real.sqrt_nonneg (b ^ 2 - 4 * c)]
      · rw [hr]
        constructor <;> linarith [Real.sqrt_nonneg (b ^ 2 - 4 * c)]

/-- T13.3b [H] SWMM default under-relaxation `ω = 1 / 2`: the exact stability threshold is
`μ < 18`; for every `μ ∈ [0, 16]`, every root of `passPoly (1 / 2) μ` (every eigenvalue
of `picardModeMatrix (1 / 2) μ`) has modulus identically `1 / 2` (spectral radius `1 / 2`;
note that at `μ = 16` the mode matrix has a defective double eigenvalue `-1 / 2`, so this
is a spectral-radius bound rather than a single-pass operator norm contraction); and for
every `μ ≥ 18`, an explicit real root `r ≤ -1` witnesses divergence. -/
theorem slot_picard_omega_half_radius :
    picardThreshold (1 / 2) = 18 ∧
    (∀ μ : ℝ, 0 ≤ μ → μ ≤ 16 → ∀ z : ℂ, passPoly (1 / 2) μ z = 0 → ‖z‖ = 1 / 2) ∧
    (∀ μ : ℝ, 18 ≤ μ → ∃ r : ℝ, passPoly (1 / 2) μ (r : ℂ) = 0 ∧ r ≤ -1) := by
  have hthr : picardThreshold (1 / 2) = 18 := by
    unfold picardThreshold
    norm_num
  refine ⟨hthr, ?_, ?_⟩
  · intro μ h0 h16 z hz
    have h := passPoly_norm_eq_one_sub_omega (ω := 1 / 2) (μ := μ)
      (by norm_num) (by norm_num) h0 (by linarith) hz
    linarith
  · intro μ h18
    exact passPoly_real_root_le_neg_one (ω := 1 / 2) (μ := μ)
      (by norm_num) (by norm_num) (by rw [hthr]; exact h18)

/-- T13.3a0 [H] Explicit 2×2 Picard operator, characteristic polynomial, and spectrum:
the linearized link-then-node relaxed pass `picardPass ω μ` is represented by
`picardModeMatrix ω μ`, whose characteristic polynomial `det(z I - picardModeMatrix ω μ)`
is identically `passPoly ω μ z`; complex eigenvalues of `picardModeMatrix ω μ` are
precisely the roots of `passPoly ω μ`; for `0 < ω ≤ 1` and `μ ≥ 0`, every eigenvalue lies
strictly inside the unit disk iff `μ < picardThreshold ω`; and at `ω = 1 / 2`, every
eigenvalue has modulus exactly `1 / 2` for all `μ ∈ [0, 16]`. -/
theorem picard_operator_charpoly_and_spectrum :
    (∀ ω μ r y : ℝ,
      (picardModeMatrix ω μ *ᵥ ![r, y]) 0 = (picardPass ω μ (r, y)).1 ∧
      (picardModeMatrix ω μ *ᵥ ![r, y]) 1 = (picardPass ω μ (r, y)).2) ∧
    (∀ ω μ : ℝ, ∀ z : ℂ,
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (picardModeMatrix ω μ).map Complex.ofReal) = passPoly ω μ z) ∧
    (∀ ω μ : ℝ, ∀ z : ℂ, IsModeEigenvalue ω μ z ↔ passPoly ω μ z = 0) ∧
    (∀ ω μ : ℝ, 0 < ω → ω ≤ 1 → 0 ≤ μ →
      ((∀ z : ℂ, IsModeEigenvalue ω μ z → ‖z‖ < 1) ↔ μ < picardThreshold ω)) ∧
    (∀ μ : ℝ, 0 ≤ μ → μ ≤ 16 →
      ∀ z : ℂ, IsModeEigenvalue (1 / 2) μ z → ‖z‖ = 1 / 2) := by
  refine ⟨?_, picardModeMatrix_det_eq_passPoly, isModeEigenvalue_iff_passPoly, ?_, ?_⟩
  · intro ω μ r y
    constructor <;>
    · simp only [picardModeMatrix, picardPass, picardLinkStep, picardNodeStep,
        mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  · intro ω μ hω hω1 hμ
    have hiff := (slot_picard_stability_threshold hω hω1 hμ).1
    constructor
    · intro hall
      exact hiff.mp fun z hz => hall z ((isModeEigenvalue_iff_passPoly ω μ z).mpr hz)
    · intro hlt z hz
      exact hiff.mpr hlt z ((isModeEigenvalue_iff_passPoly ω μ z).mp hz)
  · intro μ h0 h16 z hz
    exact slot_picard_omega_half_radius.2.1 μ h0 h16 z ((isModeEigenvalue_iff_passPoly _ _ _).mp hz)

/-- T13.3a1 [H] Coupled `n`-node frozen-coefficient Picard mode reduction: on any
generalized eigenvector `v ≠ 0` satisfying `assemble K κ *ᵥ v = lam • (fun i => m i * v i)`
(with `EdgeData K` and `m > 0`), the invariant 2D subspace `(a • v, b • v)` evolves under
`networkPicardPass ω dt K κ m` identically as `picardPass ω (dt * lam) (a, b)`, where
`dt * lam` equals the Rayleigh quotient `dt * edgeEnergy K κ v / ∑ i, m i * v i ^ 2`. -/
theorem network_picard_mode_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {K : n → n → ℝ} {κ m v : n → ℝ} {ω dt lam : ℝ}
    (hK : EdgeData K) (hm : ∀ i, 0 < m i) (hv : v ≠ 0)
    (heig : assemble K κ *ᵥ v = lam • (fun i => m i * v i)) :
    dt * lam = dt * edgeEnergy K κ v / ∑ i, m i * v i ^ 2 ∧
    ∀ a b : ℝ,
      networkPicardPass ω dt K κ m (a • v, b • v) =
        ((picardPass ω (dt * lam) (a, b)).1 • v,
         (picardPass ω (dt * lam) (a, b)).2 • v) := by
  constructor
  · have hden_pos : 0 < ∑ i, m i * v i ^ 2 := sum_weighted_sq_pos hm hv
    have hqf : v ⬝ᵥ (assemble K κ *ᵥ v) = edgeEnergy K κ v :=
      assemble_quadratic_form K κ v hK
    have hdot : v ⬝ᵥ (assemble K κ *ᵥ v) = lam * ∑ i, m i * v i ^ 2 := by
      rw [heig]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hE : edgeEnergy K κ v = lam * ∑ i, m i * v i ^ 2 := hqf.symm.trans hdot
    rw [hE]
    have hden_ne : ∑ i, m i * v i ^ 2 ≠ 0 := ne_of_gt hden_pos
    field_simp
  · intro a b
    have hmul : assemble K κ *ᵥ (b • v) = (b * lam) • (fun i => m i * v i) := by
      rw [Matrix.mulVec_smul, heig, smul_smul]
    have hr : ∀ i : n,
        (1 - ω) * (a * v i) + ω * (dt / 2) * ((assemble K κ *ᵥ (b • v)) i / m i) =
          ((1 - ω) * a + ω * (dt * lam / 2) * b) * v i := by
      intro i
      rw [hmul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hmi : m i ≠ 0 := ne_of_gt (hm i)
      field_simp
    ext i
    · simpa [networkPicardPass, picardPass, picardLinkStep, picardNodeStep,
        Pi.smul_apply, smul_eq_mul] using hr i
    · simp only [networkPicardPass, picardPass, picardLinkStep, picardNodeStep,
        Pi.smul_apply, smul_eq_mul]
      rw [hr i]
      ring

/-- T13.3c [H] Scalar comparison baseline (uncoupled 1-field damped nodal iteration,
distinct from the coupled 2-field Gauss-Seidel pass): for `ω ∈ (0, 1]`, `dt ≥ 0`, `lam ≥ 0`,
`|1 - ω * (1 + dt * lam)| < 1` holds iff `dt * lam < 2 / ω - 1` (`= 3` at `ω = 1 / 2`),
and whenever `2 / ω - 1 ≤ dt * lam`, the factor satisfies `≤ -1`. -/
theorem damped_scalar_contraction_iff {ω dt lam : ℝ}
    (hω : 0 < ω) (hω1 : ω ≤ 1) (hdt : 0 ≤ dt) (hlam : 0 ≤ lam) :
    (|dampedScalarFactor ω dt lam| < 1 ↔ dt * lam < 2 / ω - 1) ∧
    (2 / ω - 1 ≤ dt * lam → dampedScalarFactor ω dt lam ≤ -1) := by
  have _ : ω ≤ 1 := hω1
  have hprod_nn : 0 ≤ dt * lam := mul_nonneg hdt hlam
  have hupper : dampedScalarFactor ω dt lam < 1 := by
    unfold dampedScalarFactor
    nlinarith
  have hdiv : ∀ x : ℝ, (x < 2 / ω - 1) ↔ (ω * (1 + x) < 2) := by
    intro x
    have h1 : x < 2 / ω - 1 ↔ 1 + x < 2 / ω := by constructor <;> intro h <;> linarith
    rw [h1, lt_div_iff₀ hω]
    ring_nf
  constructor
  · rw [abs_lt]
    constructor
    · intro ⟨hlo, _⟩
      rw [hdiv]
      unfold dampedScalarFactor at hlo
      linarith
    · intro hlt
      refine ⟨?_, hupper⟩
      rw [hdiv] at hlt
      unfold dampedScalarFactor
      linarith
  · intro hge
    have hmul : 2 ≤ ω * (1 + dt * lam) := by
      have h1 : 2 / ω ≤ 1 + dt * lam := by linarith
      have := (mul_le_mul_iff_of_pos_left hω).mpr h1
      field_simp at this
      linarith
    unfold dampedScalarFactor
    linarith

/-- T13.4a [H] Gershgorin quadratic-form bound: for any symmetric non-negative edge weights `K`
and non-negative boundary conductances `κ`, `edgeEnergy K κ v ≤ 2 * ∑ i, (offSum K i + κ i) * v i ^ 2`. -/
theorem edgeEnergy_le_two_diag {n : Type*} [Fintype n] [DecidableEq n]
    {K : n → n → ℝ} {κ : n → ℝ} (hK : EdgeData K) (hκ : ∀ i, 0 ≤ κ i) (v : n → ℝ) :
    edgeEnergy K κ v ≤ 2 * ∑ i, (offSum K i + κ i) * v i ^ 2 := by
  have hpair : ∀ i j : n, K i j * (v i - v j) ^ 2 ≤ K i j * (2 * v i ^ 2 + 2 * v j ^ 2) := by
    intro i j
    have hsq : (v i - v j) ^ 2 ≤ 2 * v i ^ 2 + 2 * v j ^ 2 := by
      nlinarith [sq_nonneg (v i + v j)]
    exact mul_le_mul_of_nonneg_left hsq (hK.nonneg i j)
  have hdiag_erase : ∀ i : n,
      ∑ j : n, K i j * (v i - v j) ^ 2 = ∑ j ∈ univ.erase i, K i j * (v i - v j) ^ 2 := by
    intro i
    exact (Finset.sum_erase _ (by simp)).symm
  have hsum_le : ∑ i : n, ∑ j : n, K i j * (v i - v j) ^ 2 ≤
      4 * ∑ i : n, offSum K i * v i ^ 2 := by
    have h1 : ∑ i : n, ∑ j ∈ univ.erase i, K i j * (v i - v j) ^ 2 ≤
        ∑ i : n, ∑ j ∈ univ.erase i, K i j * (2 * v i ^ 2 + 2 * v j ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    have hsplit : ∑ i : n, ∑ j ∈ univ.erase i, K i j * (2 * v i ^ 2 + 2 * v j ^ 2) =
        2 * (∑ i : n, ∑ j ∈ univ.erase i, K i j * v i ^ 2) +
        2 * (∑ i : n, ∑ j ∈ univ.erase i, K i j * v j ^ 2) := by
      have hinner : ∀ i : n,
          ∑ j ∈ univ.erase i, K i j * (2 * v i ^ 2 + 2 * v j ^ 2) =
            2 * ∑ j ∈ univ.erase i, K i j * v i ^ 2 +
            2 * ∑ j ∈ univ.erase i, K i j * v j ^ 2 := by
        intro i
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfirst : ∑ i : n, ∑ j ∈ univ.erase i, K i j * v i ^ 2 =
        ∑ i : n, offSum K i * v i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [offSum, Finset.sum_mul]
    have hsecond : ∑ i : n, ∑ j ∈ univ.erase i, K i j * v j ^ 2 =
        ∑ i : n, offSum K i * v i ^ 2 := by
      have hite : ∀ i : n, ∑ j ∈ univ.erase i, K i j * v j ^ 2 =
          ∑ j : n, if i = j then 0 else K i j * v j ^ 2 := by
        intro i
        rw [← Finset.add_sum_erase univ (fun j => if i = j then 0 else K i j * v j ^ 2) (Finset.mem_univ i)]
        simp only [ite_true, zero_add]
        exact Finset.sum_congr rfl fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm]
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hite2 : ∑ i : n, (if i = j then (0 : ℝ) else K i j * v j ^ 2) =
          ∑ i ∈ univ.erase j, K j i * v j ^ 2 := by
        rw [← Finset.add_sum_erase univ (fun i => if i = j then (0 : ℝ) else K i j * v j ^ 2) (Finset.mem_univ j)]
        simp only [ite_true, zero_add]
        exact Finset.sum_congr rfl fun i hi => by
          simp [Finset.ne_of_mem_erase hi, hK.symm i j]
      rw [hite2, offSum, Finset.sum_mul]
    have hrewrite : ∑ i : n, ∑ j : n, K i j * (v i - v j) ^ 2 =
        ∑ i : n, ∑ j ∈ univ.erase i, K i j * (v i - v j) ^ 2 :=
      Finset.sum_congr rfl fun i _ => hdiag_erase i
    rw [hrewrite]
    linarith
  have hκ_nn : 0 ≤ ∑ i : n, κ i * v i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hκ i) (sq_nonneg (v i))
  have hrhs : 2 * ∑ i : n, (offSum K i + κ i) * v i ^ 2 =
      2 * ∑ i : n, offSum K i * v i ^ 2 + 2 * ∑ i : n, κ i * v i ^ 2 := by
    have : ∑ i : n, (offSum K i + κ i) * v i ^ 2 =
        ∑ i : n, offSum K i * v i ^ 2 + ∑ i : n, κ i * v i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  unfold edgeEnergy
  linarith

/-- T13.4b [H] Local sufficient step for `ω = 1 / 2`: if `dt * (offSum K i + κ i) ≤ 8 * m i`
at every node, then `dt * edgeEnergy K κ v ≤ 16 * ∑ i, m i * v i ^ 2` for every head vector `v`. -/
theorem local_step_sufficient {n : Type*} [Fintype n] [DecidableEq n]
    {K : n → n → ℝ} {κ m : n → ℝ} {dt : ℝ}
    (hK : EdgeData K) (hκ : ∀ i, 0 ≤ κ i) (hdt : 0 ≤ dt)
    (hloc : ∀ i, dt * (offSum K i + κ i) ≤ 8 * m i) (v : n → ℝ) :
    dt * edgeEnergy K κ v ≤ 16 * ∑ i, m i * v i ^ 2 := by
  have h1 : dt * edgeEnergy K κ v ≤ 2 * (dt * ∑ i, (offSum K i + κ i) * v i ^ 2) := by
    have := mul_le_mul_of_nonneg_left (edgeEnergy_le_two_diag hK hκ v) hdt
    linarith
  have h2 : dt * ∑ i, (offSum K i + κ i) * v i ^ 2 ≤ 8 * ∑ i, m i * v i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := mul_le_mul_of_nonneg_right (hloc i) (sq_nonneg (v i))
    linarith
  linarith

/-- T13.4c [H] Mixed-network frozen-conductance spectral-radius bound for the 1-pass SLOT
limiter: for the frozen-coefficient, frictionless linearization of SWMM's link-then-node
pass (`ω = 1 / 2`) on any network with surcharged subset `S : Finset n` and any positive
`CourantFactor` `α > 0` (capped internally to `αEff = min α (3 / 4)`), `dt = patchedVariableStep
.slot α maxStep links nodes` satisfies `0 ≤ dt ≤ maxStep`, enforces the per-node bound
`dt² * (offSum K_rate i + κ_rate i) ≤ 8 * αEff² * m i` on every `i ∈ S`, bounds the
Rayleigh quotient `μ(v)` of every nonzero head perturbation `v` supported on `S`
(unsurcharged nodes held fixed; recovers all-surcharged networks when `S = univ`) by
`16 * αEff² ≤ 9 < 16 < 18`, and places every eigenvalue of `picardModeMatrix (1 / 2) (μ(v))`
at modulus `1 / 2`. Moreover, whenever `minStep ≤ dt`, the `MinRouteStep`-floored step
`patchedVariableStepFloored .slot α minStep maxStep links nodes` equals `dt` (whereas
`dt < minStep` lets `MinRouteStep` override the limiter). -/
theorem one_pass_surcharged_clamp_restores_contraction {n : Type*} [Fintype n] [DecidableEq n]
    {S : Finset n} {K_rate : n → n → ℝ} {κ_rate m : n → ℝ} {α minStep maxStep : ℝ}
    {links : List LinkStepState} {nodes : List NodeStepState}
    (hnet : SurchargedNetworkValid S K_rate κ_rate m α maxStep links nodes) :
    let dt := patchedVariableStep .slot α maxStep links nodes
    let αEff := min α (3 / 4)
    0 ≤ dt ∧ dt ≤ maxStep ∧
    (minStep ≤ dt → patchedVariableStepFloored .slot α minStep maxStep links nodes = dt) ∧
    (∀ i ∈ S, dt * (dt * (offSum K_rate i + κ_rate i)) ≤ 8 * αEff ^ 2 * m i) ∧
    (∀ v : n → ℝ, (∀ i, i ∉ S → v i = 0) →
      dt * edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v ≤
        16 * αEff ^ 2 * ∑ i, m i * v i ^ 2) ∧
    (∀ v : n → ℝ, v ≠ 0 → (∀ i, i ∉ S → v i = 0) →
      let μ :=
        dt * edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v /
          ∑ i, m i * v i ^ 2
      0 ≤ μ ∧ μ ≤ 16 * αEff ^ 2 ∧ μ ≤ 9 ∧
      ∀ z : ℂ, IsModeEigenvalue (1 / 2) μ z → ‖z‖ = 1 / 2) := by
  intro dt αEff
  have hαEff_pos : 0 < αEff := lt_min hnet.hα_pos (by norm_num)
  have hαEff_le : αEff ≤ 3 / 4 := min_le_right α (3 / 4)
  set tUnp : ℝ := unpatchedVariableStep maxStep links nodes
  have htUnp_le : tUnp ≤ maxStep := by
    unfold tUnp unpatchedVariableStep
    exact (foldl_min_le_init _ nodes _).trans (foldl_min_le_init _ links maxStep)
  have htUnp_nn : 0 ≤ tUnp := by
    unfold tUnp unpatchedVariableStep
    have hlinks_nn : 0 ≤ links.foldl (fun acc lk => min acc (linkStepContrib maxStep lk)) maxStep := by
      apply foldl_min_nonneg
      · exact le_of_lt hnet.hmax_pos
      · intro lk hlk
        unfold linkStepContrib
        split_ifs
        · exact le_of_lt hnet.hmax_pos
        · exact le_min (le_of_lt hnet.hmax_pos) (hnet.hlinks_nonneg lk hlk)
    apply foldl_min_nonneg
    · exact hlinks_nn
    · intro nd hnd
      unfold nodeStepContrib
      split_ifs
      · exact le_of_lt hnet.hmax_pos
      · exact le_min (le_of_lt hnet.hmax_pos) (hnet.hnodes_nonneg nd hnd).1
  have hdt_le_tUnp : dt ≤ tUnp := by
    dsimp only [dt, patchedVariableStep]
    exact foldl_min_le_init _ nodes tUnp
  have hdt_le : dt ≤ maxStep := hdt_le_tUnp.trans htUnp_le
  have hdt_nn : 0 ≤ dt := by
    dsimp only [dt, patchedVariableStep]
    apply foldl_min_nonneg
    · exact htUnp_nn
    · intro nd hnd
      unfold pressureNodeStep
      split_ifs
      · exact le_min htUnp_nn (mul_nonneg (le_of_lt hαEff_pos) (Real.sqrt_nonneg _))
      · exact htUnp_nn
  have hfloor : minStep ≤ dt → patchedVariableStepFloored .slot α minStep maxStep links nodes = dt := by
    intro hmin
    unfold patchedVariableStepFloored
    exact max_eq_right hmin
  have hnode_bound : ∀ i ∈ S, dt * (dt * (offSum K_rate i + κ_rate i)) ≤ 8 * αEff ^ 2 * m i := by
    intro i hiS
    rcases hnet.hcover i hiS with ⟨nd, hnd_mem, hnd_surch, hnd_area, hnd_cond⟩
    set C : ℝ := offSum K_rate i + κ_rate i
    have hC_nn : 0 ≤ C := by
      have hoff : 0 ≤ offSum K_rate i :=
        Finset.sum_nonneg fun j _ => hnet.hK.nonneg i j
      exact add_nonneg hoff (hnet.hκ i)
    by_cases hC0 : C = 0
    · rw [hC0, mul_zero, mul_zero]
      have := hnet.hm i
      positivity
    · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      have hdt_le_nd : dt ≤ pressureNodeStep α tUnp nd := by
        dsimp only [dt, patchedVariableStep]
        exact foldl_min_le_mem (pressureNodeStep α tUnp) nodes tUnp hnd_mem
      have hpress : pressureNodeStep α tUnp nd = min tUnp (αEff * Real.sqrt (8 * m i / C)) := by
        unfold pressureNodeStep
        rw [hnd_area, hnd_cond]
        split_ifs with hcond
        · rfl
        · exfalso; exact hcond ⟨hnd_surch, hC_pos⟩
      have hdt_le_sqrt : dt ≤ αEff * Real.sqrt (8 * m i / C) := by
        rw [hpress] at hdt_le_nd
        exact hdt_le_nd.trans (min_le_right _ _)
      have hsq : dt ^ 2 ≤ (αEff * Real.sqrt (8 * m i / C)) ^ 2 := by
        nlinarith [hdt_nn, mul_nonneg (le_of_lt hαEff_pos) (Real.sqrt_nonneg (8 * m i / C))]
      have harg_nn : 0 ≤ 8 * m i / C :=
        div_nonneg (by linarith [hnet.hm i]) (le_of_lt hC_pos)
      rw [mul_pow, Real.sq_sqrt harg_nn] at hsq
      have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt hC_pos)
      have hcancel : αEff ^ 2 * (8 * m i / C) * C = 8 * αEff ^ 2 * m i := by
        field_simp
      rw [hcancel] at hmul
      nlinarith
  have henergy_bound : ∀ v : n → ℝ, (∀ i, i ∉ S → v i = 0) →
      dt * edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v ≤
        16 * αEff ^ 2 * ∑ i, m i * v i ^ 2 := by
    intro v hv_supp
    have hKdt : EdgeData (fun i j => dt * K_rate i j) :=
      ⟨fun i j => by rw [hnet.hK.symm i j], fun i j => mul_nonneg hdt_nn (hnet.hK.nonneg i j)⟩
    have hκdt : ∀ i, 0 ≤ dt * κ_rate i := fun i => mul_nonneg hdt_nn (hnet.hκ i)
    have h1 : dt * edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v ≤
        2 * (dt * ∑ i, (offSum (fun a b => dt * K_rate a b) i + dt * κ_rate i) * v i ^ 2) := by
      have := mul_le_mul_of_nonneg_left (edgeEnergy_le_two_diag hKdt hκdt v) hdt_nn
      linarith
    have h2 : dt * ∑ i, (offSum (fun a b => dt * K_rate a b) i + dt * κ_rate i) * v i ^ 2 ≤
        8 * αEff ^ 2 * ∑ i, m i * v i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hiS : i ∈ S
      · rw [offSum_scale]
        have hi := hnode_bound i hiS
        have hmul := mul_le_mul_of_nonneg_right hi (sq_nonneg (v i))
        linarith
      · have hvi : v i = 0 := hv_supp i hiS
        rw [hvi]
        simp
    linarith
  refine ⟨hdt_nn, hdt_le, hfloor, hnode_bound, henergy_bound, ?_⟩
  intro v hv hv_supp
  set den : ℝ := ∑ i, m i * v i ^ 2
  have hden_pos : 0 < den := sum_weighted_sq_pos hnet.hm hv
  have hKdt : EdgeData (fun i j => dt * K_rate i j) :=
    ⟨fun i j => by rw [hnet.hK.symm i j], fun i j => mul_nonneg hdt_nn (hnet.hK.nonneg i j)⟩
  have hκdt : ∀ i, 0 ≤ dt * κ_rate i := fun i => mul_nonneg hdt_nn (hnet.hκ i)
  have hE_nn : 0 ≤ edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v :=
    edgeEnergy_nonneg _ _ v hKdt hκdt
  have hμ_nn : 0 ≤ dt * edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v / den :=
    div_nonneg (mul_nonneg hdt_nn hE_nn) (le_of_lt hden_pos)
  have hμ_le : dt * edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v / den ≤
      16 * αEff ^ 2 := by
    rw [div_le_iff₀ hden_pos]
    exact henergy_bound v hv_supp
  have hα2_le : αEff ^ 2 ≤ 9 / 16 := by nlinarith [hαEff_pos, hαEff_le]
  have hμ_le9 : dt * edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v / den ≤ 9 := by
    linarith
  have hμ_le16 : dt * edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v / den ≤ 16 := by
    linarith
  refine ⟨hμ_nn, hμ_le, hμ_le9, fun z hz => ?_⟩
  exact picard_operator_charpoly_and_spectrum.2.2.2.2 _ hμ_nn hμ_le16 z hz

/-- T13.4e [H] Friction- and regulator-aware two-branch nodal step bound (remediated
`dynwave.c:getPressureStep` v3): for any node with `k` friction-damped conduits
(`dqdh_j(t) = c_j * t / (1 + f_j * t)`), `dt`-independent regulator/inlet-control
conductance `dReg ≥ 0`, positive `area`, positive `tLast`, and ANY `CourantFactor` `α > 0`
(including `α ∈ (3 / 4, 2]`), `t = twoBranchPressureStep α area tLast (conduitConductance c f tLast) dReg`
is strictly positive and satisfies the exact local Picard budget
`t * (conduitConductance c f t + dReg) ≤ 8 * (min α (3 / 4))² * area ≤ (9 / 2) * area`
unconditionally for both shrinking (`t ≤ tLast`) and growing (`t > tLast`) steps and all
friction levels `f_j ≥ 0`. -/
theorem two_branch_pressure_step_safe {k : ℕ}
    {c f : Fin k → ℝ} {α area tLast dReg : ℝ}
    (hv : TwoBranchNodeValid c f α area tLast dReg) :
    let t := twoBranchPressureStep α area tLast (conduitConductance c f tLast) dReg
    0 < t ∧
    t * (conduitConductance c f t + dReg) ≤ 8 * (min α (3 / 4)) ^ 2 * area ∧
    8 * (min α (3 / 4)) ^ 2 * area ≤ (9 / 2) * area := by
  intro t
  set αEff : ℝ := min α (3 / 4)
  set budget : ℝ := 8 * αEff ^ 2 * area
  set dCond : ℝ := conduitConductance c f tLast
  set dTotal : ℝ := dCond + dReg
  have hαEff_pos : 0 < αEff := lt_min hv.hα_pos (by norm_num)
  have hαEff_le : αEff ≤ 3 / 4 := min_le_right α (3 / 4)
  have hbudget_pos : 0 < budget := by
    dsimp only [budget]
    have := hv.harea_pos
    positivity
  have hbudget_le : budget ≤ (9 / 2) * area := by
    have hsq : αEff ^ 2 ≤ 9 / 16 := by nlinarith
    dsimp only [budget]
    nlinarith [hv.harea_pos]
  have hdCond_nn : 0 ≤ dCond := by
    unfold dCond conduitConductance
    refine Finset.sum_nonneg fun j _ => ?_
    exact div_nonneg (mul_nonneg (hv.hc j) (le_of_lt hv.htLast_pos))
      (by nlinarith [hv.hf j, hv.htLast_pos])
  have hdTotal_pos : 0 < dTotal := hv.hdTotal_pos
  by_cases hbranch : budget ≤ tLast * dTotal
  · have ht_eq : t = budget / dTotal := by
      dsimp only [t, twoBranchPressureStep]
      exact ite_eq_left_iff.mpr fun h => absurd hbranch h
    have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos hbudget_pos hdTotal_pos
    have ht_le : t ≤ tLast := by
      rw [ht_eq, div_le_iff₀ hdTotal_pos]
      linarith
    have hcond_le : conduitConductance c f t ≤ dCond := by
      unfold dCond conduitConductance
      refine Finset.sum_le_sum fun j _ => ?_
      have hden1 : 0 < 1 + f j * t := by nlinarith [hv.hf j, ht_pos]
      have hden2 : 0 < 1 + f j * tLast := by nlinarith [hv.hf j, hv.htLast_pos]
      rw [div_le_div_iff₀ hden1 hden2]
      have hmul : c j * t ≤ c j * tLast := mul_le_mul_of_nonneg_left ht_le (hv.hc j)
      nlinarith
    have hprod : t * (conduitConductance c f t + dReg) ≤ budget := by
      calc t * (conduitConductance c f t + dReg)
          ≤ t * dTotal := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
        _ = budget := by rw [ht_eq]; exact div_mul_cancel₀ budget (ne_of_gt hdTotal_pos)
    exact ⟨ht_pos, hprod, hbudget_le⟩
  · push Not at hbranch
    set a : ℝ := dCond / tLast
    set disc : ℝ := dReg ^ 2 + 4 * a * budget
    have ha_nn : 0 ≤ a := div_nonneg hdCond_nn (le_of_lt hv.htLast_pos)
    have hdisc_pos : 0 < disc := by
      dsimp only [disc]
      by_cases hreg : 0 < dReg
      · have h1 : 0 < dReg ^ 2 := sq_pos_of_pos hreg
        have h2 : 0 ≤ 4 * a * budget := by positivity
        linarith
      · push Not at hreg
        have hreg0 : dReg = 0 := le_antisymm hreg hv.hdReg_nonneg
        have hdCond_pos : 0 < dCond := by linarith
        have ha_pos : 0 < a := div_pos hdCond_pos hv.htLast_pos
        have h2 : 0 < 4 * a * budget := by positivity
        nlinarith [sq_nonneg dReg]
    set den : ℝ := dReg + Real.sqrt disc
    have hden_pos : 0 < den := by
      have := Real.sqrt_pos.mpr hdisc_pos
      linarith [hv.hdReg_nonneg]
    have ht_eq : t = 2 * budget / den := by
      dsimp only [t, twoBranchPressureStep]
      exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hbranch)
    have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos (by linarith) hden_pos
    have hquad : a * t ^ 2 + dReg * t = budget := by
      have hsq_disc : (Real.sqrt disc) ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc_pos)
      have hden_sq : den ^ 2 = 2 * dReg * den + 4 * a * budget := by
        dsimp only [den, disc] at hsq_disc ⊢
        nlinarith
      have hden_ne : den ≠ 0 := ne_of_gt hden_pos
      rw [ht_eq]
      field_simp
      nlinarith
    have htLast_lt : tLast < t := by
      by_contra hle
      push Not at hle
      have h1 : a * t ^ 2 ≤ a * tLast ^ 2 := by
        have hsq : t ^ 2 ≤ tLast ^ 2 := by nlinarith [ht_pos, hv.htLast_pos]
        exact mul_le_mul_of_nonneg_left hsq ha_nn
      have h2 : dReg * t ≤ dReg * tLast := mul_le_mul_of_nonneg_left hle hv.hdReg_nonneg
      have ha_tLast : a * tLast ^ 2 = dCond * tLast := by
        dsimp only [a]
        have htne : tLast ≠ 0 := ne_of_gt hv.htLast_pos
        field_simp
      linarith
    have hcond_le : conduitConductance c f t ≤ a * t := by
      have ha_t : a * t = (t / tLast) * dCond := by
        dsimp only [a]
        ring
      rw [ha_t]
      unfold dCond conduitConductance
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hden1 : 0 < 1 + f j * tLast := by nlinarith [hv.hf j, hv.htLast_pos]
      have hden_le : 1 + f j * tLast ≤ 1 + f j * t := by
        have := mul_le_mul_of_nonneg_left (le_of_lt htLast_lt) (hv.hf j)
        linarith
      have hrhs : t / tLast * (c j * tLast / (1 + f j * tLast)) = c j * t / (1 + f j * tLast) := by
        have htne : tLast ≠ 0 := ne_of_gt hv.htLast_pos
        field_simp
      rw [hrhs]
      exact div_le_div_of_nonneg_left (mul_nonneg (hv.hc j) (le_of_lt ht_pos)) hden1 hden_le
    have hprod : t * (conduitConductance c f t + dReg) ≤ budget := by
      calc t * (conduitConductance c f t + dReg)
          ≤ t * (a * t + dReg) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
        _ = a * t ^ 2 + dReg * t := by ring
        _ = budget := hquad
    exact ⟨ht_pos, hprod, hbudget_le⟩

/-- T13.4f [H] Monotonicity of the nodal Picard budget and frictionless domination
: for any valid two-branch node:
(i) any global step `dt` with `0 ≤ dt ≤ twoBranchPressureStep ...` keeps the node within its
exact local Picard budget `dt * (conduitConductance c f dt + dReg) ≤ 8 * (min α (3 / 4))² * area ≤ (9 / 2) * area`;
(ii) in the frictionless, conduit-only case (`f = 0`, `dReg = 0`), the two-branch C step
never exceeds the square-root step `min α (3 / 4) * sqrt(8 * area / ∑ j, c j)`. -/
theorem two_branch_pressure_step_mono_and_le_sqrt {k : ℕ}
    {c f : Fin k → ℝ} {α area tLast dReg : ℝ}
    (hv : TwoBranchNodeValid c f α area tLast dReg) :
    let tNode := twoBranchPressureStep α area tLast (conduitConductance c f tLast) dReg
    let αEff := min α (3 / 4)
    (∀ dt : ℝ, 0 ≤ dt → dt ≤ tNode →
      dt * (conduitConductance c f dt + dReg) ≤ 8 * αEff ^ 2 * area ∧
      8 * αEff ^ 2 * area ≤ (9 / 2) * area) ∧
    ((∀ j, f j = 0) → dReg = 0 →
      tNode ≤ αEff * Real.sqrt (8 * area / ∑ j : Fin k, c j)) := by
  intro tNode αEff
  rcases two_branch_pressure_step_safe hv with ⟨htNode_pos, hnode_budget, hbudget_le⟩
  refine ⟨?_, ?_⟩
  · intro dt hdt_nn hdt_le
    have hcond_le : conduitConductance c f dt ≤ conduitConductance c f tNode := by
      unfold conduitConductance
      refine Finset.sum_le_sum fun j _ => ?_
      have hden1 : 0 < 1 + f j * dt := by nlinarith [hv.hf j, hdt_nn]
      have hden2 : 0 < 1 + f j * tNode := by nlinarith [hv.hf j, htNode_pos]
      rw [div_le_div_iff₀ hden1 hden2]
      have hmul : c j * dt ≤ c j * tNode := mul_le_mul_of_nonneg_left hdt_le (hv.hc j)
      nlinarith
    have hcond_nn : 0 ≤ conduitConductance c f dt := by
      unfold conduitConductance
      refine Finset.sum_nonneg fun j _ =>
        div_nonneg (mul_nonneg (hv.hc j) hdt_nn) (by nlinarith [hv.hf j, hdt_nn])
    have hprod_le : dt * (conduitConductance c f dt + dReg) ≤
        tNode * (conduitConductance c f tNode + dReg) := by
      nlinarith [hv.hdReg_nonneg]
    exact ⟨hprod_le.trans hnode_budget, hbudget_le⟩
  · intro hf0 hdReg0
    set C : ℝ := ∑ j : Fin k, c j
    have hcond_eq : ∀ t : ℝ, conduitConductance c f t = C * t := fun t => by
      unfold conduitConductance
      simp_rw [hf0, zero_mul, add_zero, div_one]
      rw [← Finset.sum_mul]
    have hC_pos : 0 < C := by
      have hdT := hv.hdTotal_pos
      rw [hcond_eq tLast, hdReg0, add_zero] at hdT
      nlinarith [hv.htLast_pos]
    have hαEff_pos : 0 < αEff := lt_min hv.hα_pos (by norm_num)
    have harg_nn : 0 ≤ 8 * area / C := div_nonneg (by linarith [hv.harea_pos]) (le_of_lt hC_pos)
    have hprod : tNode * (C * tNode) ≤ 8 * αEff ^ 2 * area := by
      have h1 : conduitConductance c f tNode + dReg = C * tNode := by
        rw [hcond_eq tNode, hdReg0, add_zero]
      rwa [h1] at hnode_budget
    have hsq : tNode ^ 2 ≤ (αEff * Real.sqrt (8 * area / C)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt harg_nn]
      have hdiv : tNode ^ 2 ≤ 8 * αEff ^ 2 * area / C :=
        (le_div_iff₀ hC_pos).mpr (by linarith)
      have hrew : 8 * αEff ^ 2 * area / C = αEff ^ 2 * (8 * area / C) := by ring
      linarith
    nlinarith [htNode_pos, mul_nonneg (le_of_lt hαEff_pos) (Real.sqrt_nonneg (8 * area / C))]

private lemma nodeCondSum_as_fin {n : Type*} [Fintype n] [DecidableEq n]
    (K_c K_f : n → n → ℝ) (κ_c κ_f : n → ℝ) (i : n) :
    let e := Fintype.equivFin n
    let c : Fin (Fintype.card n) → ℝ := fun idx =>
      let j := e.symm idx; if j = i then κ_c i else K_c i j
    let f : Fin (Fintype.card n) → ℝ := fun idx =>
      let j := e.symm idx; if j = i then κ_f i else K_f i j
    ∀ t : ℝ, conduitConductance c f t = nodeCondSum K_c K_f κ_c κ_f t i := by
  intro e c f t
  unfold conduitConductance nodeCondSum
  have h1 : (∑ idx : Fin (Fintype.card n), c idx * t / (1 + f idx * t)) =
      ∑ j : n, (if j = i then κ_c i else K_c i j) * t /
        (1 + (if j = i then κ_f i else K_f i j) * t) :=
    Equiv.sum_comp e.symm (fun j =>
      (if j = i then κ_c i else K_c i j) * t /
        (1 + (if j = i then κ_f i else K_f i j) * t))
  rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hself : (if i = i then κ_c i else K_c i i) * t /
      (1 + (if i = i then κ_f i else K_f i i) * t) = κ_c i * t / (1 + κ_f i * t) := by simp
  have hrest : (∑ j ∈ Finset.univ.erase i,
      (if j = i then κ_c i else K_c i j) * t /
        (1 + (if j = i then κ_f i else K_f i j) * t)) =
      ∑ j ∈ Finset.univ.erase i, K_c i j * t / (1 + K_f i j * t) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hne]
  rw [hself, hrest]
  ring

/-- T13.4g [H] Coupled network spectral-radius bound for the friction- and regulator-aware
two-branch `dynwave.c` v3 limiter: taking the network
minimum `dt = twoBranchNetworkStep ...` over all nodes in `nodeList` (covering `S`) and
`tUnpatched` enforces the exact friction- and regulator-aware per-node Picard budget on every
`i ∈ S`, bounds the Rayleigh quotient `μ` of every nonzero perturbation `v` supported on `S`
(unsurcharged nodes held fixed) by `16 * (min α (3 / 4))² ≤ 9 < 16 < 18`, and places every
eigenvalue of `picardModeMatrix (1 / 2) μ` at modulus `1 / 2`. -/
theorem two_branch_network_spectral_bound {n : Type*} [Fintype n] [DecidableEq n]
    {S : Finset n} {K_c K_f K_reg : n → n → ℝ} {κ_c κ_f κ_reg m : n → ℝ}
    {α tLast minStep tUnpatched : ℝ} {nodeList : List n}
    (hnet : TwoBranchNetworkValid S K_c K_f K_reg κ_c κ_f κ_reg m α tLast tUnpatched nodeList) :
    let dt := twoBranchNetworkStep S K_c K_f K_reg κ_c κ_f κ_reg m α tLast tUnpatched nodeList
    let αEff := min α (3 / 4)
    let K_eff := effEdgeConductance K_c K_f K_reg dt
    let κ_eff := effBdryConductance κ_c κ_f κ_reg dt
    0 ≤ dt ∧ dt ≤ tUnpatched ∧
    (minStep ≤ dt → max minStep dt = dt) ∧
    (∀ i ∈ S, dt * (offSum K_eff i + κ_eff i) ≤ 8 * αEff ^ 2 * m i ∧
      8 * αEff ^ 2 * m i ≤ (9 / 2) * m i) ∧
    (∀ v : n → ℝ, (∀ i, i ∉ S → v i = 0) →
      dt * edgeEnergy K_eff κ_eff v ≤ 16 * αEff ^ 2 * ∑ i, m i * v i ^ 2) ∧
    (∀ v : n → ℝ, v ≠ 0 → (∀ i, i ∉ S → v i = 0) →
      let μ := dt * edgeEnergy K_eff κ_eff v / ∑ i, m i * v i ^ 2
      0 ≤ μ ∧ μ ≤ 16 * αEff ^ 2 ∧ μ ≤ 9 ∧
      ∀ z : ℂ, IsModeEigenvalue (1 / 2) μ z → ‖z‖ = 1 / 2) := by
  intro dt αEff K_eff κ_eff
  have hαEff_pos : 0 < αEff := lt_min hnet.hα_pos (by norm_num)
  have hαEff_le : αEff ≤ 3 / 4 := min_le_right α (3 / 4)
  have hα2_le : αEff ^ 2 ≤ 9 / 16 := by nlinarith
  have mkValid : ∀ i : n, 0 < nodeCondSum K_c K_f κ_c κ_f tLast i + nodeRegSum K_reg κ_reg i →
      let e := Fintype.equivFin n
      let c : Fin (Fintype.card n) → ℝ := fun idx =>
        let j := e.symm idx; if j = i then κ_c i else K_c i j
      let f : Fin (Fintype.card n) → ℝ := fun idx =>
        let j := e.symm idx; if j = i then κ_f i else K_f i j
      TwoBranchNodeValid c f α (m i) tLast (nodeRegSum K_reg κ_reg i) := by
    intro i hdpos
    refine
      { hc := fun idx => by
          dsimp
          split_ifs
          · exact hnet.hκc i
          · exact hnet.hKc.nonneg i _
        hf := fun idx => by
          dsimp
          split_ifs
          · exact hnet.hκf i
          · exact hnet.hKf.nonneg i _
        hα_pos := hnet.hα_pos
        harea_pos := hnet.hm i
        htLast_pos := hnet.htLast_pos
        hdReg_nonneg := add_nonneg (Finset.sum_nonneg fun j _ => hnet.hKreg.nonneg i j) (hnet.hκreg i)
        hdTotal_pos := by
          rw [nodeCondSum_as_fin K_c K_f κ_c κ_f i tLast]
          exact hdpos }
  have hdt_le : dt ≤ tUnpatched := by
    dsimp only [dt, twoBranchNetworkStep]
    exact foldl_min_le_init _ nodeList tUnpatched
  have hdt_nn : 0 ≤ dt := by
    dsimp only [dt, twoBranchNetworkStep]
    apply foldl_min_nonneg
    · exact hnet.htUnp_nn
    · intro i _
      unfold twoBranchNodeContrib
      dsimp only
      split_ifs with hcond
      · have hpos := (two_branch_pressure_step_safe (mkValid i hcond.2)).1
        rw [nodeCondSum_as_fin K_c K_f κ_c κ_f i tLast] at hpos
        exact le_min hnet.htUnp_nn (le_of_lt hpos)
      · exact hnet.htUnp_nn
  have hfloor : minStep ≤ dt → max minStep dt = dt := fun hmin => max_eq_right hmin
  have hnode_bound : ∀ i ∈ S, dt * (offSum K_eff i + κ_eff i) ≤ 8 * αEff ^ 2 * m i ∧
      8 * αEff ^ 2 * m i ≤ (9 / 2) * m i := by
    intro i hiS
    have hbudget_le : 8 * αEff ^ 2 * m i ≤ (9 / 2) * m i := by nlinarith [hnet.hm i]
    have hoff_eq : offSum K_eff i + κ_eff i =
        nodeCondSum K_c K_f κ_c κ_f dt i + nodeRegSum K_reg κ_reg i := by
      unfold K_eff κ_eff effEdgeConductance effBdryConductance nodeCondSum nodeRegSum offSum
      rw [Finset.sum_add_distrib]
      ring
    rw [hoff_eq]
    set dCondLast := nodeCondSum K_c K_f κ_c κ_f tLast i
    set dReg := nodeRegSum K_reg κ_reg i
    have hdCondLast_nn : 0 ≤ dCondLast := by
      unfold dCondLast nodeCondSum
      exact add_nonneg
        (Finset.sum_nonneg fun j _ =>
          div_nonneg (mul_nonneg (hnet.hKc.nonneg i j) (le_of_lt hnet.htLast_pos))
            (by nlinarith [hnet.hKf.nonneg i j, hnet.htLast_pos]))
        (div_nonneg (mul_nonneg (hnet.hκc i) (le_of_lt hnet.htLast_pos))
          (by nlinarith [hnet.hκf i, hnet.htLast_pos]))
    have hdReg_nn : 0 ≤ dReg :=
      add_nonneg (Finset.sum_nonneg fun j _ => hnet.hKreg.nonneg i j) (hnet.hκreg i)
    by_cases hdpos : 0 < dCondLast + dReg
    · have hdt_le_contrib : dt ≤ twoBranchNodeContrib S K_c K_f K_reg κ_c κ_f κ_reg m α tLast tUnpatched i := by
        dsimp only [dt, twoBranchNetworkStep]
        exact foldl_min_le_mem _ nodeList tUnpatched (hnet.hcover i hiS)
      have hcontrib_eq : twoBranchNodeContrib S K_c K_f K_reg κ_c κ_f κ_reg m α tLast tUnpatched i =
          min tUnpatched (twoBranchPressureStep α (m i) tLast dCondLast dReg) := by
        unfold twoBranchNodeContrib
        dsimp only
        exact ite_eq_left_iff.mpr fun h => absurd ⟨hiS, hdpos⟩ h
      have hdt_le_node : dt ≤ twoBranchPressureStep α (m i) tLast dCondLast dReg := by
        rw [hcontrib_eq] at hdt_le_contrib
        exact hdt_le_contrib.trans (min_le_right _ _)
      have hmono := (two_branch_pressure_step_mono_and_le_sqrt (mkValid i hdpos)).1 dt hdt_nn
      rw [nodeCondSum_as_fin K_c K_f κ_c κ_f i tLast, nodeCondSum_as_fin K_c K_f κ_c κ_f i dt] at hmono
      exact hmono hdt_le_node
    · have hzero : dCondLast + dReg = 0 := le_antisymm (not_lt.mp hdpos) (add_nonneg hdCondLast_nn hdReg_nn)
      have hdCond0 : dCondLast = 0 := by linarith
      have hdReg0 : dReg = 0 := by linarith
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, K_c i j * tLast / (1 + K_f i j * tLast) :=
        Finset.sum_nonneg fun j _ =>
          div_nonneg (mul_nonneg (hnet.hKc.nonneg i j) (le_of_lt hnet.htLast_pos))
            (by nlinarith [hnet.hKf.nonneg i j, hnet.htLast_pos])
      have hbdry_nn : 0 ≤ κ_c i * tLast / (1 + κ_f i * tLast) :=
        div_nonneg (mul_nonneg (hnet.hκc i) (le_of_lt hnet.htLast_pos))
          (by nlinarith [hnet.hκf i, hnet.htLast_pos])
      have hsum0 : ∑ j ∈ Finset.univ.erase i, K_c i j * tLast / (1 + K_f i j * tLast) = 0 := by
        unfold dCondLast nodeCondSum at hdCond0; linarith
      have hbdry0 : κ_c i * tLast / (1 + κ_f i * tLast) = 0 := by
        unfold dCondLast nodeCondSum at hdCond0; linarith
      have hκc0 : κ_c i = 0 := by
        have hden : 0 < 1 + κ_f i * tLast := by nlinarith [hnet.hκf i, hnet.htLast_pos]
        have hmul0 : κ_c i * tLast = 0 := (div_eq_zero_iff.mp hbdry0).resolve_right (ne_of_gt hden)
        exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hnet.htLast_pos)
      have hKc0 : ∀ j ∈ Finset.univ.erase i, K_c i j = 0 := by
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          div_nonneg (mul_nonneg (hnet.hKc.nonneg i j) (le_of_lt hnet.htLast_pos))
            (by nlinarith [hnet.hKf.nonneg i j, hnet.htLast_pos])).mp hsum0
        intro j hj
        have hden : 0 < 1 + K_f i j * tLast := by nlinarith [hnet.hKf.nonneg i j, hnet.htLast_pos]
        have hmul0 : K_c i j * tLast = 0 := (div_eq_zero_iff.mp (hterm0 j hj)).resolve_right (ne_of_gt hden)
        exact (mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hnet.htLast_pos)
      have hcond_dt0 : nodeCondSum K_c K_f κ_c κ_f dt i = 0 := by
        unfold nodeCondSum
        have h1 : ∑ j ∈ Finset.univ.erase i, K_c i j * dt / (1 + K_f i j * dt) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hKc0 j hj]; simp
        rw [h1, hκc0]; simp
      rw [hcond_dt0, hdReg0, add_zero, mul_zero]
      exact ⟨by have := hnet.hm i; positivity, hbudget_le⟩
  have hKeff : EdgeData K_eff :=
    ⟨fun i j => by
        unfold K_eff effEdgeConductance
        rw [hnet.hKc.symm i j, hnet.hKf.symm i j, hnet.hKreg.symm i j],
     fun i j => by
        unfold K_eff effEdgeConductance
        exact add_nonneg
          (div_nonneg (mul_nonneg (hnet.hKc.nonneg i j) hdt_nn)
            (by nlinarith [hnet.hKf.nonneg i j, hdt_nn]))
          (hnet.hKreg.nonneg i j)⟩
  have hκeff : ∀ i, 0 ≤ κ_eff i := fun i => by
    unfold κ_eff effBdryConductance
    exact add_nonneg
      (div_nonneg (mul_nonneg (hnet.hκc i) hdt_nn) (by nlinarith [hnet.hκf i, hdt_nn]))
      (hnet.hκreg i)
  have henergy_bound : ∀ v : n → ℝ, (∀ i, i ∉ S → v i = 0) →
      dt * edgeEnergy K_eff κ_eff v ≤ 16 * αEff ^ 2 * ∑ i, m i * v i ^ 2 := by
    intro v hv_supp
    have h1 : dt * edgeEnergy K_eff κ_eff v ≤
        2 * (dt * ∑ i, (offSum K_eff i + κ_eff i) * v i ^ 2) := by
      have := mul_le_mul_of_nonneg_left (edgeEnergy_le_two_diag hKeff hκeff v) hdt_nn
      linarith
    have h2 : dt * ∑ i, (offSum K_eff i + κ_eff i) * v i ^ 2 ≤
        8 * αEff ^ 2 * ∑ i, m i * v i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hiS : i ∈ S
      · have hi := (hnode_bound i hiS).1
        have hmul := mul_le_mul_of_nonneg_right hi (sq_nonneg (v i))
        linarith
      · have hvi : v i = 0 := hv_supp i hiS
        rw [hvi]; simp
    linarith
  refine ⟨hdt_nn, hdt_le, hfloor, hnode_bound, henergy_bound, ?_⟩
  intro v hv hv_supp
  set den : ℝ := ∑ i, m i * v i ^ 2
  have hden_pos : 0 < den := sum_weighted_sq_pos hnet.hm hv
  have hE_nn : 0 ≤ edgeEnergy K_eff κ_eff v := edgeEnergy_nonneg _ _ v hKeff hκeff
  have hμ_nn : 0 ≤ dt * edgeEnergy K_eff κ_eff v / den :=
    div_nonneg (mul_nonneg hdt_nn hE_nn) (le_of_lt hden_pos)
  have hμ_le : dt * edgeEnergy K_eff κ_eff v / den ≤ 16 * αEff ^ 2 := by
    rw [div_le_iff₀ hden_pos]
    exact henergy_bound v hv_supp
  have hμ_le9 : dt * edgeEnergy K_eff κ_eff v / den ≤ 9 := by linarith
  have hμ_le16 : dt * edgeEnergy K_eff κ_eff v / den ≤ 16 := by linarith
  refine ⟨hμ_nn, hμ_le, hμ_le9, fun z hz => ?_⟩
  exact picard_operator_charpoly_and_spectrum.2.2.2.2 _ hμ_nn hμ_le16 z hz

/-- T13.4d [H] Below-crown and EXTRAN invariance (with explicit storage-node scope):
(i) when no node is at or above crown (`∀ nd ∈ nodes, ¬ nd.IsSurcharged`),
`patchedVariableStep` equals `unpatchedVariableStep` for every surcharge method;
(ii) under `EXTRAN`, `patchedVariableStep` equals `unpatchedVariableStep` unconditionally;
(iii) every below-crown non-outfall node satisfies `¬ nd.IsSurcharged`, whereas a storage
node (`isStorage = true, isOutfall = false`) with water level at or above connecting-pipe
crown (`fudge < crownDepth ≤ depth + fudge`) satisfies `nd.IsSurcharged` and is scanned. -/
theorem free_surface_untouched (α maxStep : ℝ)
    (links : List LinkStepState) (nodes : List NodeStepState) :
    ((∀ nd ∈ nodes, ¬ nd.IsSurcharged) →
      ∀ method : SurchargeMethod,
        patchedVariableStep method α maxStep links nodes =
          unpatchedVariableStep maxStep links nodes) ∧
    patchedVariableStep .extran α maxStep links nodes =
      unpatchedVariableStep maxStep links nodes ∧
    (∀ nd : NodeStepState, nd.isOutfall = false → nd.depth + nd.fudge < nd.crownDepth →
      ¬ nd.IsSurcharged) ∧
    (∀ nd : NodeStepState, nd.isOutfall = false → nd.isStorage = true →
      nd.fudge < nd.crownDepth → nd.crownDepth ≤ nd.depth + nd.fudge →
      nd.IsSurcharged) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro hunsurch method
    cases method with
    | extran => rfl
    | slot =>
      unfold patchedVariableStep
      apply foldl_min_eq_init
      intro nd hnd
      unfold pressureNodeStep
      split_ifs with hcond
      · exfalso; exact hunsurch nd hnd hcond.1
      · rfl
  · intro nd _ hlt hsurch
    linarith [hsurch.2.2]
  · intro nd hout _ hf hcr
    exact ⟨hout, hf, hcr⟩

end FloodLeanSwmm.SwmmSlotVarstep
