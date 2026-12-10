module

public import FloodLeanFaerDirectAccel.Spec.SymmetricEquilibration

/-!
Proof plan — `SymmetricEquilibration` (`EQ.0`–`EQ.6`)
Strategy: Prove exact algebraic change-of-variable identities for `quadForm` and `matVec`
under positive diagonal congruence `S A S`, then derive symmetry, unit diagonal, off-diagonal
sign preservation, SPD invariance, and exact linear system equivalence.
Lemmas: `quadForm_diagCongruence` (proved) · `quadForm_diagCongruence_div` (proved) ·
  `matVec_diagCongruence_div` (proved) · `invSqrtDiag_valid` (proved) ·
  `diagCongruence_isSymmetric` (proved) · `diagCongruence_unit_diag` (proved) ·
  `diagCongruence_offDiag_nonpos` (proved) · `diagCongruence_quadForm_pos_iff` (proved) ·
  `diagCongruence_isStrictPosDef_iff` (proved) · `diagCongruence_linear_system_iff` (proved) ·
  `mMatrix_equilibration_invariants` (proved)
Paired L2 magnitude/boundary probes: `probe_equilibration_condition_sweep`,
  `probe_equilibration_f32_cliff_and_f64_fallback`, `probe_equilibration_near_zero_diagonal_guard`
first_unjustified_step: Exact real arithmetic (`ℝ`) omits IEEE-754 `f32`/`f64` rounding of `s_i = 1 / sqrt(A_ii)` and pivot loss in `f32` Cholesky at high `κ(A_hat)`; bounded empirically by the paired L2 probes above and subject to Tier A Lean `v4.36.0` compilation (`UNCOMPILED-LOCAL` on this host).
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanFaerDirectAccel.SymmetricEquilibration

-- ---- leaf lemmas

private lemma quadForm_diagCongruence {n : Type*} [Fintype n] (A : n → n → ℝ) (s y : n → ℝ) :
    quadForm (diagCongruence A s) y = quadForm A (fun i => s i * y i) := by
  unfold quadForm diagCongruence
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma quadForm_diagCongruence_div {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) (x : n → ℝ) :
    quadForm (diagCongruence A s) (fun i => x i / s i) = quadForm A x := by
  rw [quadForm_diagCongruence]
  unfold quadForm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsi : s i ≠ 0 := ne_of_gt (h.hScalePos i)
  have hsj : s j ≠ 0 := ne_of_gt (h.hScalePos j)
  have hi : s i * (x i / s i) = x i := by rw [mul_comm, div_mul_cancel₀ (x i) hsi]
  have hj : s j * (x j / s j) = x j := by rw [mul_comm, div_mul_cancel₀ (x j) hsj]
  dsimp only
  rw [hi, hj]

private lemma matVec_diagCongruence_div {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) (x : n → ℝ) (i : n) :
    matVec (diagCongruence A s) (fun j => x j / s j) i = s i * matVec A x i := by
  unfold matVec diagCongruence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsj : s j ≠ 0 := ne_of_gt (h.hScalePos j)
  have hj : s j * (x j / s j) = x j := by rw [mul_comm, div_mul_cancel₀ (x j) hsj]
  calc s i * A i j * s j * (x j / s j)
      = s i * A i j * (s j * (x j / s j)) := by ring
    _ = s i * A i j * x j := by rw [hj]
    _ = s i * (A i j * x j) := by ring

-- ---- frozen statements (must match Challenge/SymmetricEquilibration.lean verbatim)

/-- EQ.0 Canonical `invSqrtDiag` produces a valid equilibration scaling for any symmetric
matrix with strictly positive diagonal entries. -/
theorem invSqrtDiag_valid {n : Type*} [Fintype n] (A : n → n → ℝ)
    (hSymm : IsSymmetric A) (hDiagPos : ∀ i, 0 < A i i) :
    EquilibrationValid A (invSqrtDiag A) := by
  refine ⟨hSymm, hDiagPos, ?_, ?_⟩
  · intro i
    unfold invSqrtDiag
    exact div_pos one_pos (Real.sqrt_pos.mpr (hDiagPos i))
  · intro i
    unfold invSqrtDiag
    rw [one_div_pow, Real.sq_sqrt (le_of_lt (hDiagPos i)), one_div]

/-- EQ.1 Symmetry preservation: diagonal congruence `S A S` of a symmetric matrix is symmetric. -/
theorem diagCongruence_isSymmetric {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) :
    IsSymmetric (diagCongruence A s) := by
  intro i j
  unfold diagCongruence
  rw [h.hSymm i j]
  ring

/-- EQ.2 Unit diagonal: diagonal congruence with `s i ^ 2 = (A i i)⁻¹` produces unit diagonal
entries `A_hat i i = 1`. -/
theorem diagCongruence_unit_diag {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) :
    ∀ i, diagCongruence A s i i = 1 := by
  intro i
  unfold diagCongruence
  have hd_ne : A i i ≠ 0 := ne_of_gt (h.hDiagPos i)
  have h1 : s i * A i i * s i = s i ^ 2 * A i i := by ring
  rw [h1, h.hScaleSq i, ← one_div]
  exact div_mul_cancel₀ 1 hd_ne

/-- EQ.3 M-matrix off-diagonal sign preservation: positive diagonal congruence preserves
`A i j ≤ 0` for all `i ≠ j`. -/
theorem diagCongruence_offDiag_nonpos {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) (hOff : HasNonposOffDiag A) :
    HasNonposOffDiag (diagCongruence A s) := by
  intro i j hij
  unfold diagCongruence
  have hprod : 0 ≤ s i * s j := mul_nonneg (le_of_lt (h.hScalePos i)) (le_of_lt (h.hScalePos j))
  have hrew : s i * A i j * s j = A i j * (s i * s j) := by ring
  rw [hrew]
  exact mul_nonpos_of_nonpos_of_nonneg (hOff i j hij) hprod

/-- EQ.4a Pointwise quadratic-form positivity invariance under change of variables `y_i = x_i / s_i`:
`xᵀ A x > 0 ↔ yᵀ A_hat y > 0`. -/
theorem diagCongruence_quadForm_pos_iff {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) (x : n → ℝ) :
    0 < quadForm A x ↔ 0 < quadForm (diagCongruence A s) (fun i => x i / s i) := by
  rw [quadForm_diagCongruence_div A s h x]

/-- EQ.4b Strict positive-definiteness invariance: `A` is SPD iff `A_hat = S A S` is SPD. -/
theorem diagCongruence_isStrictPosDef_iff {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) :
    IsStrictPosDef A ↔ IsStrictPosDef (diagCongruence A s) := by
  constructor
  · intro hSPD y ⟨i, hyi⟩
    rw [quadForm_diagCongruence]
    exact hSPD (fun k => s k * y k) ⟨i, mul_ne_zero (ne_of_gt (h.hScalePos i)) hyi⟩
  · intro hSPD x ⟨i, hxi⟩
    rw [← quadForm_diagCongruence_div A s h x]
    exact hSPD (fun k => x k / s k) ⟨i, div_ne_zero hxi (ne_of_gt (h.hScalePos i))⟩

/-- EQ.5 Exact linear system equivalence: `A x = b ↔ A_hat (S⁻¹ x) = S b`. -/
theorem diagCongruence_linear_system_iff {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) (x b : n → ℝ) :
    (∀ i, matVec A x i = b i) ↔
      (∀ i, matVec (diagCongruence A s) (fun j => x j / s j) i = s i * b i) := by
  constructor
  · intro hx i
    rw [matVec_diagCongruence_div A s h x i, hx i]
  · intro hy i
    have h1 : s i * matVec A x i = s i * b i := by
      rw [← matVec_diagCongruence_div A s h x i]
      exact hy i
    have hsub : s i * (matVec A x i - b i) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h0 | h0
    · exact absurd h0 (ne_of_gt (h.hScalePos i))
    · linarith

/-- EQ.6 Combined symmetric M-matrix equilibration theorem bundling symmetry, unit diagonal,
non-positive off-diagonals, strict positive-definiteness, and exact linear system equivalence. -/
theorem mMatrix_equilibration_invariants {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : MMatrixEquilibrationValid A s) :
    IsSymmetric (diagCongruence A s) ∧
    (∀ i, diagCongruence A s i i = 1) ∧
    HasNonposOffDiag (diagCongruence A s) ∧
    IsStrictPosDef (diagCongruence A s) ∧
    (∀ x b : n → ℝ,
      (∀ i, matVec A x i = b i) ↔
        (∀ i, matVec (diagCongruence A s) (fun j => x j / s j) i = s i * b i)) := by
  refine ⟨diagCongruence_isSymmetric A s h.hEquil,
    diagCongruence_unit_diag A s h.hEquil,
    diagCongruence_offDiag_nonpos A s h.hEquil h.hOffDiag,
    (diagCongruence_isStrictPosDef_iff A s h.hEquil).mp h.hSPD,
    fun x b => diagCongruence_linear_system_iff A s h.hEquil x b⟩

end FloodLeanFaerDirectAccel.SymmetricEquilibration
