module

public import FloodLeanSwmm.Spec.GraphEnergy

/-! Core non-vacuity witness for `GraphEnergy`. Prover file. -/

@[expose] public section

open Matrix Finset
open FloodLeanSwmm.Core
namespace FloodLeanSwmm.Core

/-- WC. `K 0 1 = K 1 0 = 1`, zero diagonal. -/
theorem edgeData_witness :
    ∃ K : Fin 2 → Fin 2 → ℝ, EdgeData K ∧ 0 < K 0 1 := by
  refine ⟨fun i j => if i = j then 0 else 1, ⟨fun i j => ?_, fun i j => ?_⟩, ?_⟩
  · by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · split <;> norm_num
  · norm_num

end FloodLeanSwmm.Core
