module

public import FloodLeanFluvialPluvial.Spec.AreaFilterIdempotency
public import FloodLeanFluvialPluvial.Proof.AreaFilterIdempotency

/-! Non-vacuity witnesses for `AreaFilterIdempotency`. -/

@[expose] public section

noncomputable section

namespace FloodLeanFluvialPluvial.AreaFilterIdempotency

open FloodLeanFluvialPluvial

/-- W.AF1 Non-vacuity witness for `AreaFilterValid`: unit component areas, threshold `2`, so
the threshold is active (component `0` is sub-threshold). -/
theorem areaFilterValid_witness :
    ∃ (area : Fin 2 → ℝ) (A : ℝ), AreaFilterValid area A ∧ area 0 < A :=
  ⟨fun _ => 1, 2, ⟨by norm_num, fun _ => by norm_num⟩, by norm_num⟩

/-- W.AF2 Non-vacuity witness for `SmallFPComponent`: a unit-area `fluvial` component under
threshold `2`, which the unconditional flip turns `pluvial`. -/
theorem smallFPComponent_witness :
    ∃ (area : Fin 2 → ℝ) (A : ℝ) (L : Fin 2 → Label) (c : Fin 2),
      SmallFPComponent area A L c ∧ flipFilter area A L c = .pluvial := by
  refine ⟨fun _ => 1, 2, ![Label.fluvial, Label.pluvial], 0, ⟨by norm_num, Or.inl rfl⟩, ?_⟩
  norm_num [flipFilter, Label.swap]

end FloodLeanFluvialPluvial.AreaFilterIdempotency
