module

public import FloodLeanFluvialPluvial.Spec.PriorityFrontOrderInvariance
public import FloodLeanFluvialPluvial.Proof.PriorityFrontOrderInvariance

/-! Non-vacuity witnesses for `PriorityFrontOrderInvariance`. -/

@[expose] public section

noncomputable section

namespace FloodLeanFluvialPluvial.PriorityFrontOrderInvariance

open FloodLeanFluvialPluvial

/-- W.PF1 Non-vacuity witness for `ProposalEnumeration`: a 3-cell path `0 — 1 — 2` with a
fluvial seed at `0` and a pluvial seed at `2`; both fronts claim cell `1`, the two-proposal list
enumerates exactly these claims, and the merged label of cell `1` is `ambiguous`. -/
theorem proposalEnumeration_witness :
    ∃ (G : Fin 3 → Fin 3 → Bool) (L : Fin 3 → Label) (F P : Finset (Fin 3))
      (props : List (Fin 3 × Label)),
      ProposalEnumeration G L F P props ∧ props.length = 2 ∧
        queueStep L props 1 = .ambiguous := by
  refine ⟨fun a b => decide (a.val + 1 = b.val ∨ b.val + 1 = a.val),
    ![Label.fluvial, Label.unclassified, Label.pluvial], {0}, {2},
    [(1, Label.fluvial), (1, Label.pluvial)], ⟨fun n lab => ?_⟩, rfl, by decide⟩
  revert n
  cases lab <;> decide

/-- W.PF2 Non-vacuity witness for `CanonicalEnumerator`: the concrete generator
`canonicalEnum` on the 3-cell path. -/
theorem canonicalEnumerator_witness :
    ∃ (G : Fin 3 → Fin 3 → Bool)
      (enum : (Fin 3 → Label) → Finset (Fin 3) → Finset (Fin 3) → List (Fin 3 × Label)),
      CanonicalEnumerator G enum ∧ G 0 1 = true :=
  ⟨fun a b => decide (a.val + 1 = b.val ∨ b.val + 1 = a.val), canonicalEnum _,
    canonicalEnum_valid _, by decide⟩

end FloodLeanFluvialPluvial.PriorityFrontOrderInvariance
