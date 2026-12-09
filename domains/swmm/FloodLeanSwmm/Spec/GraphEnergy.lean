module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

/-! Core spec `GraphEnergy`: definitions only. Trusted; provers never edit this file. -/

@[expose] public section

noncomputable section

open Matrix Finset
namespace FloodLeanSwmm.Core

variable {n : Type*}

/-- Total conductance leaving cell `i`: the sum of `K i k` over `k ≠ i`. `K i i` is ignored. -/
def offSum [Fintype n] [DecidableEq n] (K : n → n → ℝ) (i : n) : ℝ :=
  ∑ k ∈ univ.erase i, K i k

/-- The operator assembled from edge weights `K` and nodal mass `m`:
`m i + offSum K i` on the diagonal and `-K i j` off it. This is the Casulli matrix `D + T` with
`D = diag m`, and equally any boolean-Galerkin coarse operator written in edge form. -/
def assemble [Fintype n] [DecidableEq n] (K : n → n → ℝ) (m : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => if i = j then m i + offSum K i else -K i j

/-- The energy of `assemble K m`: each undirected edge is counted twice, hence the `1/2`. -/
def edgeEnergy [Fintype n] (K : n → n → ℝ) (m v : n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, K i j * (v i - v j) ^ 2 + ∑ i, m i * v i ^ 2

/-- Edge weights are symmetric and non-negative. -/
structure EdgeData (K : n → n → ℝ) : Prop where
  symm : ∀ i j, K i j = K j i
  nonneg : ∀ i j, 0 ≤ K i j

end FloodLeanSwmm.Core
