module

public import FloodLeanSwmm.Spec.GraphEnergy

/-! Core graph-energy lemmas for `domains/swmm`: leaf lemmas first, then the frozen statements under their frozen names. Do not change a statement copied from Challenge. -/

@[expose] public section

open Matrix Finset
open FloodLeanSwmm.Core
-- ---- leaf lemmas (free to restate, split or drop)
namespace FloodLeanSwmm.Core

variable {n : Type*}

/-- C.1a Row action of the assembled operator in edge-difference form. -/
theorem assemble_mulVec_apply [Fintype n] [DecidableEq n] (K : n → n → ℝ) (m v : n → ℝ) (i : n) :
    (assemble K m *ᵥ v) i = m i * v i + ∑ k ∈ univ.erase i, K i k * (v i - v k) := by
  have h : ∀ k ∈ univ.erase i, assemble K m i k * v k = -(K i k * v k) := by
    intro k hk
    simp [assemble, (Finset.ne_of_mem_erase hk).symm]
  simp only [mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl h]
  simp only [assemble, Matrix.of_apply, ite_true, offSum, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_neg_distrib]
  ring

/-- C.1b Symmetrisation: the only place symmetry of `K` is used. -/
theorem edge_sum_symm [Fintype n] [DecidableEq n] (K : n → n → ℝ) (v : n → ℝ)
    (hK : EdgeData K) :
    ∑ i, v i * ∑ k ∈ univ.erase i, K i k * (v i - v k)
      = (1 / 2) * ∑ i, ∑ j, K i j * (v i - v j) ^ 2 := by
  have hext : ∀ i, ∑ k ∈ univ.erase i, K i k * (v i - v k) = ∑ k, K i k * (v i - v k) :=
    fun i => Finset.sum_erase _ (by simp)
  simp only [hext]
  have hS : ∑ i, v i * ∑ j, K i j * (v i - v j)
      = ∑ i, ∑ j, K i j * (v i * (v i - v j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hswap : ∑ i, ∑ j, K i j * (v i * (v i - v j))
      = ∑ i, ∑ j, K i j * (v j * (v j - v i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hK.symm j i]
  have hsum : ∑ i, ∑ j, K i j * (v i - v j) ^ 2
      = ∑ i, ∑ j, K i j * (v i * (v i - v j))
        + ∑ i, ∑ j, K i j * (v j * (v j - v i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hS, hsum, ← hswap]
  ring

/-- C.5 The edge energy is non-negative. -/
theorem edgeEnergy_nonneg [Fintype n] (K : n → n → ℝ) (m v : n → ℝ) (hK : EdgeData K)
    (hm : ∀ i, 0 ≤ m i) : 0 ≤ edgeEnergy K m v := by
  have h1 : 0 ≤ ∑ i, ∑ j, K i j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hK.nonneg i j) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i, m i * v i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)
  unfold edgeEnergy
  linarith

/-- C.6 The diagonal dominates each off-diagonal weight of its row. -/
theorem le_offSum [Fintype n] [DecidableEq n] (K : n → n → ℝ) (hK : EdgeData K) (i j : n)
    (hij : i ≠ j) : K i j ≤ offSum K i :=
  Finset.single_le_sum (f := fun k => K i k) (fun k _ => hK.nonneg i k)
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

end FloodLeanSwmm.Core

-- ---- frozen statements (must match Challenge/Common.lean exactly)
namespace FloodLeanSwmm.Core

variable {n : Type*}

/-- C.1 [L] The assembled operator has the edge energy as its quadratic form. -/
theorem assemble_quadratic_form [Fintype n] [DecidableEq n] (K : n → n → ℝ) (m v : n → ℝ)
    (hK : EdgeData K) : v ⬝ᵥ (assemble K m *ᵥ v) = edgeEnergy K m v := by
  have h : ∑ i, v i * (m i * v i) = ∑ i, m i * v i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  simp only [dotProduct, assemble_mulVec_apply, mul_add, Finset.sum_add_distrib,
    edge_sum_symm K v hK, edgeEnergy]
  rw [h, add_comm]

/-- C.2 [L] Symmetric. -/
theorem assemble_isSymm [Fintype n] [DecidableEq n] (K : n → n → ℝ) (m : n → ℝ)
    (hK : EdgeData K) : (assemble K m).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  by_cases h : i = j
  · rw [h]
  · simp [assemble, h, Ne.symm h, hK.symm i j]

/-- C.3 [L] Off-diagonal entries are non-positive. -/
theorem assemble_offDiag_nonpos [Fintype n] [DecidableEq n] (K : n → n → ℝ) (m : n → ℝ)
    (hK : EdgeData K) (i j : n) (hij : i ≠ j) : assemble K m i j ≤ 0 := by
  simp [assemble, hij, hK.nonneg]

/-- C.4 [L] Row sums are the nodal mass, with no subtraction of stored quantities. -/
theorem assemble_rowSum [Fintype n] [DecidableEq n] (K : n → n → ℝ) (m : n → ℝ) (i : n) :
    ∑ j, assemble K m i j = m i := by
  have h : ∑ j ∈ univ.erase i, assemble K m i j = -offSum K i := by
    rw [offSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      simp [assemble, (Finset.ne_of_mem_erase hj).symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h]
  simp [assemble]

end FloodLeanSwmm.Core
