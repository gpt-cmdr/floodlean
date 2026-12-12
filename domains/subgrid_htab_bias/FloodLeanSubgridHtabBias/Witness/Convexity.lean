module

public import FloodLeanSubgridHtabBias.Proof.Convexity
public import FloodLeanSubgridHtabBias.Proof.GradZ

/-! Non-vacuity witnesses for `Convexity` (`T1`, `T2`). The reference cell is four equal pixels of
area `1/4` with bed elevations `0, 0, 1, 3`, i.e. the storage curve
`V(z) = (2 z⁺ + (z - 1)⁺ + (z - 3)⁺) / 4` (equivalently three point masses `1/2, 1/4, 1/4` at beds
`0, 1, 3`). -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

/-- Reference bed: two pixels at `0`, one at `1`, one at `3`. -/
def wBed : Fin 4 → ℝ := ![0, 0, 1, 3]

/-- Reference storage curve of `wBed` with pixel area `1/4`. -/
def wV : ℝ → ℝ := storage (pixelMeasure 4 (1 / 4)) wBed

theorem wV_eq (x : ℝ) : wV x = (2 * max 0 x + max 0 (x - 1) + max 0 (x - 3)) / 4 := by
  unfold wV storage
  rw [integral_pixelMeasure, Fin.sum_univ_four]
  simp only [wBed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_zero]
  push_cast
  ring

theorem wBed_bedValid : BedValid wBed :=
  ⟨measurable_of_finite _, ⟨3, fun i => by
    fin_cases i <;> simp [wBed]⟩⟩

/-- W-T1 The bed bundle is inhabited by a non-degenerate (non-constant storage) instance. -/
theorem bedValid_witness : ∃ b : Fin 4 → ℝ, BedValid b ∧
    storage (pixelMeasure 4 (1 / 4)) b 0 < storage (pixelMeasure 4 (1 / 4)) b 3 := by
  refine ⟨wBed, wBed_bedValid, ?_⟩
  change wV 0 < wV 3
  rw [wV_eq, wV_eq]
  norm_num

/-- W-T1c The zero-below-bed hypothesis holds at `z = 0` on a cell of positive area. -/
theorem storage_below_bed_witness :
    (∀ᵐ ω ∂(pixelMeasure 4 (1 / 4)), (0 : ℝ) ≤ wBed ω) ∧ (pixelMeasure 4 (1 / 4)) univ ≠ 0 := by
  refine ⟨Filter.Eventually.of_forall fun ω => ?_, ?_⟩
  · fin_cases ω <;> simp [wBed]
  · intro h
    have h1 := congrArg ENNReal.toReal h
    have : (pixelMeasure 4 (1 / 4)).real univ = 1 := by
      have := integral_const (μ := pixelMeasure 4 (1 / 4)) (1 : ℝ)
      rw [integral_pixelMeasure] at this
      simp at this
      linarith
    rw [measureReal_def, h] at this
    simp at this

/-- W-T2 A two-cell partition of the reference cell into non-empty children. -/
theorem partitionValid_witness : ∃ Ωi : Fin 2 → Set (Fin 4), PartitionValid Ωi ∧
    (∀ i, (Ωi i).Nonempty) ∧ Integrable (fun ω => max 0 ((2 : ℝ) - wBed ω))
      (pixelMeasure 4 (1 / 4)) := by
  refine ⟨![{0, 1}, {2, 3}], ⟨?_, ?_, ?_⟩, ?_, integrable_pixelMeasure _ _ _⟩
  · intro i
    exact (Set.toFinite _).measurableSet
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    fin_cases x
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
  · intro i
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩

end FloodLeanSubgridHtabBias
