module

public import FloodLeanFaerDirectAccel.Spec.SymmetricEquilibration

/-! Frozen challenge statements for `SymmetricEquilibration`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanFaerDirectAccel.SymmetricEquilibration

/-- EQ.0 Canonical `invSqrtDiag` produces a valid equilibration scaling for any symmetric
matrix with strictly positive diagonal entries. -/
theorem invSqrtDiag_valid {n : Type*} [Fintype n] (A : n → n → ℝ)
    (hSymm : IsSymmetric A) (hDiagPos : ∀ i, 0 < A i i) :
    EquilibrationValid A (invSqrtDiag A) := sorry

/-- EQ.1 Symmetry preservation: diagonal congruence `S A S` of a symmetric matrix is symmetric. -/
theorem diagCongruence_isSymmetric {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) :
    IsSymmetric (diagCongruence A s) := sorry

/-- EQ.2 Unit diagonal: diagonal congruence with `s i ^ 2 = (A i i)⁻¹` produces unit diagonal
entries `A_hat i i = 1`. -/
theorem diagCongruence_unit_diag {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) :
    ∀ i, diagCongruence A s i i = 1 := sorry

/-- EQ.3 M-matrix off-diagonal sign preservation: positive diagonal congruence preserves
`A i j ≤ 0` for all `i ≠ j`. -/
theorem diagCongruence_offDiag_nonpos {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) (hOff : HasNonposOffDiag A) :
    HasNonposOffDiag (diagCongruence A s) := sorry

/-- EQ.4a Pointwise quadratic-form positivity invariance under change of variables `y_i = x_i / s_i`:
`xᵀ A x > 0 ↔ yᵀ A_hat y > 0`. -/
theorem diagCongruence_quadForm_pos_iff {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) (x : n → ℝ) :
    0 < quadForm A x ↔ 0 < quadForm (diagCongruence A s) (fun i => x i / s i) := sorry

/-- EQ.4b Strict positive-definiteness invariance: `A` is SPD iff `A_hat = S A S` is SPD. -/
theorem diagCongruence_isStrictPosDef_iff {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) :
    IsStrictPosDef A ↔ IsStrictPosDef (diagCongruence A s) := sorry

/-- EQ.5 Exact linear system equivalence: `A x = b ↔ A_hat (S⁻¹ x) = S b`. -/
theorem diagCongruence_linear_system_iff {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ)
    (h : EquilibrationValid A s) (x b : n → ℝ) :
    (∀ i, matVec A x i = b i) ↔
      (∀ i, matVec (diagCongruence A s) (fun j => x j / s j) i = s i * b i) := sorry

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
        (∀ i, matVec (diagCongruence A s) (fun j => x j / s j) i = s i * b i)) := sorry

end FloodLeanFaerDirectAccel.SymmetricEquilibration
