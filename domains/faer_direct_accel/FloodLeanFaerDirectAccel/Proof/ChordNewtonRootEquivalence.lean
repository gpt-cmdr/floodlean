module

public import FloodLeanFaerDirectAccel.Spec.ChordNewtonRootEquivalence

/-!
Proof plan — `ChordNewtonRootEquivalence` (`CN.1`–`CN.6`)
Strategy: Prove finite-sum triangle inequality `|∑ f| ≤ ∑ |f|` directly by `Finset.induction_on`,
derive preconditioner-independent per-cell and global conservation bounds from the `l_inf` gate,
and prove geometric contraction both abstractly and for `E = I - M⁻¹ J` by induction on `k`.
Lemmas: `abs_add_le_aux` (proved) · `abs_sum_le_sum_abs_finset` (proved) ·
  `matrix_chord_step_bound` (proved) · `residual_gate_preconditioner_independent` (proved) ·
  `exact_root_zero_mass_defect` (proved) · `chord_newton_geometric_bound` (proved) ·
  `chord_newton_monotone_nonincreasing` (proved) · `chord_newton_strict_decrease_of_pos` (proved) ·
  `matrix_chord_iter_bound` (proved)
Paired L2 magnitude/boundary probes: `probe_chord_newton_residual_gate_invariance`,
  `probe_chord_newton_wetting_front_jump_c8`, `probe_chord_newton_pass0_exit_bypass_falsifier`
first_unjustified_step: Linear contraction (`CN.3`–`CN.6`) assumes a frozen Jacobian `J` and skips wetting-front diagonal jumps (`C8`), finite-precision residual drift, and `dw.rs:929` unconditional pass-0 exit; all three boundaries are stress-tested in the paired L2 probes and subject to Tier A Lean `v4.36.0` compilation (`UNCOMPILED-LOCAL` on this host).
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanFaerDirectAccel.ChordNewtonRootEquivalence

-- ---- leaf lemmas

private lemma abs_add_le_aux (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  have h1 : a ≤ |a| := by
    by_cases h : 0 ≤ a
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos (le_of_not_ge h)]; linarith
  have h2 : -a ≤ |a| := by
    by_cases h : 0 ≤ a
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos (le_of_not_ge h)]
  have h3 : b ≤ |b| := by
    by_cases h : 0 ≤ b
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos (le_of_not_ge h)]; linarith
  have h4 : -b ≤ |b| := by
    by_cases h : 0 ≤ b
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos (le_of_not_ge h)]
  by_cases hab : 0 ≤ a + b
  · rw [abs_of_nonneg hab]; linarith
  · rw [abs_of_nonpos (le_of_not_ge hab)]; linarith

private lemma abs_sum_le_sum_abs_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (abs_add_le_aux (f a) (∑ i ∈ t, f i)) (add_le_add_left ih |f a|)

private lemma eq_zero_of_abs_le_zero {x : ℝ} (hx : |x| ≤ 0) : x = 0 := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx; linarith
  · rw [abs_of_nonpos (le_of_not_ge h)] at hx; linarith

private lemma matrix_chord_step_bound {n : Type*} [Fintype n] [DecidableEq n]
    (MInv J : n → n → ℝ) (ρ : ℝ) (h : MatrixChordContractionValid MInv J ρ)
    (v : n → ℝ) (B : ℝ) (hB : 0 ≤ B) (hv : ∀ j, |v j| ≤ B) :
    ∀ i, |matVec (errMatrix MInv J) v i| ≤ ρ * B := by
  intro i
  unfold matVec
  calc |∑ j : n, errMatrix MInv J i j * v j|
      ≤ ∑ j : n, |errMatrix MInv J i j * v j| :=
        abs_sum_le_sum_abs_finset Finset.univ (fun j => errMatrix MInv J i j * v j)
    _ = ∑ j : n, |errMatrix MInv J i j| * |v j| :=
        Finset.sum_congr rfl fun j _ => abs_mul (errMatrix MInv J i j) (v j)
    _ ≤ ∑ j : n, |errMatrix MInv J i j| * B :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j : n, |errMatrix MInv J i j|) * B :=
        (Finset.sum_mul Finset.univ (fun j => |errMatrix MInv J i j|) B).symm
    _ ≤ ρ * B := mul_le_mul_of_nonneg_right (h.hRowInf i) hB

-- ---- frozen statements (must match Challenge/ChordNewtonRootEquivalence.lean verbatim)

/-- CN.1 Preconditioner-independent conservation bound: any iterate `z` accepted by the
exact-residual stopping gate `|F z i| ≤ ε` obeys the identical per-cell mass-balance bound
and global mass-defect bound `|∑ i, F z i| ≤ |n| * ε`, independent of any stale cached
preconditioner `M₁` vs `M₂`. -/
theorem residual_gate_preconditioner_independent {n : Type*} [Fintype n]
    (F storageDiff netFlux source : (n → ℝ) → (n → ℝ)) (z : n → ℝ) (ε : ℝ)
    (_M₁ _M₂ : n → n → ℝ)
    (h : ResidualGateValid F storageDiff netFlux source z ε) :
    (∀ i, |cellMassDefect storageDiff netFlux source z i| ≤ ε) ∧
    globalMassDefect (F z) ≤ (Fintype.card n : ℝ) * ε := by
  classical
  refine ⟨fun i => by rw [← h.hBalance z i]; exact h.hGate i, ?_⟩
  unfold globalMassDefect
  calc |∑ i : n, F z i|
      ≤ ∑ i : n, |F z i| := abs_sum_le_sum_abs_finset Finset.univ (fun i => F z i)
    _ ≤ ∑ _i : n, ε := Finset.sum_le_sum fun i _ => h.hGate i
    _ = (Fintype.card n : ℝ) * ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- CN.2 Zero-tolerance exact root: when `ε = 0`, the accepted iterate satisfies exact
zero per-cell and global mass-conservation defect. -/
theorem exact_root_zero_mass_defect {n : Type*} [Fintype n]
    (F storageDiff netFlux source : (n → ℝ) → (n → ℝ)) (z : n → ℝ)
    (h : ResidualGateValid F storageDiff netFlux source z 0) :
    (∀ i, cellMassDefect storageDiff netFlux source z i = 0) ∧
    globalMassDefect (F z) = 0 := by
  have hzero : ∀ i, F z i = 0 := fun i => eq_zero_of_abs_le_zero (h.hGate i)
  refine ⟨fun i => by rw [← h.hBalance z i]; exact hzero i, ?_⟩
  unfold globalMassDefect
  simp [hzero]

/-- CN.3 Geometric error contraction: under `ν (E v) ≤ ρ * ν v` with `0 ≤ ρ < 1`,
every iterate obeys `ν (e k) ≤ ρ ^ k * ν (e 0)`. -/
theorem chord_newton_geometric_bound {V : Type*} (E : V → V) (ν : V → ℝ)
    (e : ℕ → V) (ρ : ℝ) (h : ChordContractionValid E ν e ρ) :
    ∀ k : ℕ, ν (e k) ≤ ρ ^ k * ν (e 0) := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    rw [h.hStep m]
    calc ν (E (e m))
        ≤ ρ * ν (e m) := h.hContract (e m)
      _ ≤ ρ * (ρ ^ m * ν (e 0)) := mul_le_mul_of_nonneg_left ih h.hRhoNonneg
      _ = ρ ^ (m + 1) * ν (e 0) := by ring

/-- CN.4 Monotone non-increasing error sequence: `ν (e (k + 1)) ≤ ν (e k)` for all `k`. -/
theorem chord_newton_monotone_nonincreasing {V : Type*} (E : V → V) (ν : V → ℝ)
    (e : ℕ → V) (ρ : ℝ) (h : ChordContractionValid E ν e ρ) :
    ∀ k : ℕ, ν (e (k + 1)) ≤ ν (e k) := by
  intro k
  rw [h.hStep k]
  have h1 : ν (E (e k)) ≤ ρ * ν (e k) := h.hContract (e k)
  have h2 : ρ * ν (e k) ≤ 1 * ν (e k) :=
    mul_le_mul_of_nonneg_right (le_of_lt h.hRhoLtOne) (h.hNormNonneg (e k))
  linarith

/-- CN.5 Strict single-step decrease whenever the current error is strictly positive. -/
theorem chord_newton_strict_decrease_of_pos {V : Type*} (E : V → V) (ν : V → ℝ)
    (e : ℕ → V) (ρ : ℝ) (h : ChordContractionValid E ν e ρ) :
    ∀ k : ℕ, 0 < ν (e k) → ν (e (k + 1)) < ν (e k) := by
  intro k hpos
  rw [h.hStep k]
  have h1 : ν (E (e k)) ≤ ρ * ν (e k) := h.hContract (e k)
  have h2 : ρ * ν (e k) < 1 * ν (e k) := by nlinarith [h.hRhoLtOne]
  linarith

/-- CN.6 Concrete matrix `l_inf` contraction: if `‖I - M⁻¹ J‖_∞ ≤ ρ < 1` and
`∀ j, |e0 j| ≤ B` (`0 ≤ B`), then every cell error at iteration `k` obeys
`|(I - M⁻¹ J)^k e0|_i ≤ ρ ^ k * B`. -/
theorem matrix_chord_iter_bound {n : Type*} [Fintype n] [DecidableEq n]
    (MInv J : n → n → ℝ) (ρ : ℝ) (h : MatrixChordContractionValid MInv J ρ)
    (e0 : n → ℝ) (B : ℝ) (hB : 0 ≤ B) (h0 : ∀ j, |e0 j| ≤ B) :
    ∀ k i, |iterErr MInv J e0 k i| ≤ ρ ^ k * B := by
  intro k
  induction k with
  | zero =>
    intro i
    simpa [iterErr] using h0 i
  | succ m ih =>
    intro i
    have hBm : 0 ≤ ρ ^ m * B := mul_nonneg (pow_nonneg h.hRhoNonneg m) hB
    have hstep := matrix_chord_step_bound MInv J ρ h (iterErr MInv J e0 m) (ρ ^ m * B) hBm ih i
    have hrew : ρ * (ρ ^ m * B) = ρ ^ (m + 1) * B := by ring
    simpa [iterErr, hrew] using hstep

end FloodLeanFaerDirectAccel.ChordNewtonRootEquivalence
