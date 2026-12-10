module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-!
# Spec `SymmetricEquilibration` (`Eq-F32-LLT-PCG` Diagonal Congruence Foundation)

Formal specification of symmetric diagonal equilibration
`A_hat i j = s i * A i j * s j` with `s i > 0` and `s i ^ 2 = (A i i)⁻¹`
for sparse symmetric positive-definite (SPD) and symmetric M-matrix systems
arising in semi-implicit 2D shallow-water Newton steps.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `SymmetricEquilibration`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `A : n → n → ℝ` (exact real matrix entries) | abstract-input | `faer_direct_accel` / `Eq-F32-LLT-PCG` matrix assembly | `probe_equilibration_condition_sweep` |
| `s : n → ℝ` (`s_i = 1 / sqrt(A_ii)` without `f32`/`f64` rounding) | abstract-input | `Eq-F32-LLT-PCG` diagonal scaling pass | `probe_equilibration_sqrt_rounding_and_diag` |
| IEEE-754 `f32` Cholesky rounding & breakdown cliff (`κ(A_hat) >= 1e8` pivot loss or `f32` PCG stall) | skipped-branch | `Eq-F32-LLT-PCG` mixed-precision factorization path | `probe_equilibration_f32_cliff_and_f64_fallback` |
| Automatic `f64` Cholesky fallback on non-positive `f32` pivot or PCG stall | skipped-branch | `Eq-F32-LLT-PCG` fallback guard | `probe_equilibration_f32_cliff_and_f64_fallback` |
| Zero / near-zero dry-cell diagonal floor clamp (`A_ii <= diag_floor`, which forfeits unit diagonal on clamped cells) | startup-override | Semi-implicit wet/dry cell diagonal assembly | `probe_equilibration_near_zero_diagonal_guard` |
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanFaerDirectAccel.SymmetricEquilibration

/-- Symmetric diagonal congruence `A_hat i j = s i * A i j * s j` (`S A S` with `S = diag s`). -/
def diagCongruence {n : Type*} (A : n → n → ℝ) (s : n → ℝ) : n → n → ℝ :=
  fun i j => s i * A i j * s j

/-- Canonical inverse-square-root diagonal scaling `s i = 1 / sqrt(A i i)`. -/
def invSqrtDiag {n : Type*} (A : n → n → ℝ) : n → ℝ :=
  fun i => 1 / Real.sqrt (A i i)

/-- Matrix-vector product `(A * x)_i = ∑ j, A i j * x j`. -/
def matVec {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) (i : n) : ℝ :=
  ∑ j, A i j * x j

/-- Quadratic form `xᵀ A x = ∑ i, ∑ j, x i * A i j * x j`. -/
def quadForm {n : Type*} [Fintype n] (A : n → n → ℝ) (x : n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- Symmetry predicate `A i j = A j i`. -/
def IsSymmetric {n : Type*} (A : n → n → ℝ) : Prop :=
  ∀ i j, A i j = A j i

/-- Z-matrix / M-matrix off-diagonal sign predicate: all off-diagonal entries are non-positive. -/
def HasNonposOffDiag {n : Type*} (A : n → n → ℝ) : Prop :=
  ∀ i j, i ≠ j → A i j ≤ 0

/-- Strict positive-definiteness predicate: `xᵀ A x > 0` for every nonzero vector `x`. -/
def IsStrictPosDef {n : Type*} [Fintype n] (A : n → n → ℝ) : Prop :=
  ∀ x : n → ℝ, (∃ i, x i ≠ 0) → 0 < quadForm A x

/-- Validity bundle for exact symmetric diagonal equilibration of a symmetric matrix `A`
with strictly positive diagonal and positive scaling vector `s` satisfying `s i ^ 2 = (A i i)⁻¹`. -/
structure EquilibrationValid {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ) : Prop where
  hSymm : IsSymmetric A
  hDiagPos : ∀ i, 0 < A i i
  hScalePos : ∀ i, 0 < s i
  hScaleSq : ∀ i, s i ^ 2 = (A i i)⁻¹

/-- Extended validity bundle for symmetric positive-definite M-matrix equilibration
(Stieltjes matrix: symmetric, strictly positive definite, non-positive off-diagonal entries). -/
structure MMatrixEquilibrationValid {n : Type*} [Fintype n] (A : n → n → ℝ) (s : n → ℝ) : Prop where
  hEquil : EquilibrationValid A s
  hOffDiag : HasNonposOffDiag A
  hSPD : IsStrictPosDef A

end FloodLeanFaerDirectAccel.SymmetricEquilibration
