module

public import FloodLeanFaerDirectAccel.Spec.SubtreeDisjointCommutativity

/-! Frozen challenge statements for `SubtreeDisjointCommutativity`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

universe u

namespace FloodLeanFaerDirectAccel.SubtreeDisjointCommutativity

/-- ST.1 Pointwise commutativity: disjoint-footprint operators produce identical values
at every column index `k` regardless of execution order. -/
theorem disjoint_ops_commute_at {α : Type u} (U₁ U₂ : FootprintedOp α)
    (h : DisjointFootprints U₁ U₂) (s : Cols α) (k : Nat) :
    U₁.apply (U₂.apply s) k = U₂.apply (U₁.apply s) k := sorry

/-- ST.2 Extensional commutativity: `U₁ (U₂ s) = U₂ (U₁ s)` as full column state maps,
establishing bit-exact invariance across thread scheduling orders for any value type `α`. -/
theorem disjoint_ops_commute {α : Type u} (U₁ U₂ : FootprintedOp α)
    (h : DisjointFootprints U₁ U₂) (s : Cols α) :
    U₁.apply (U₂.apply s) = U₂.apply (U₁.apply s) := sorry

/-- ST.3 Symmetry of footprint disjointness. -/
theorem disjoint_footprints_symm {α : Type u} (U₁ U₂ : FootprintedOp α)
    (h : DisjointFootprints U₁ U₂) :
    DisjointFootprints U₂ U₁ := sorry

/-- ST.4 Subtree composition closure: composing two column updates `U₁`, `U₂` that are each
disjoint from a sibling subtree `V` yields a composed subtree operator disjoint from `V`. -/
theorem composeOps_disjoint_left {α : Type u} (U₁ U₂ V : FootprintedOp α)
    (h₁ : DisjointFootprints U₁ V) (h₂ : DisjointFootprints U₂ V) :
    DisjointFootprints (composeOps U₁ U₂) V := sorry

/-- ST.5 Schedule swap invariance: swapping any two adjacent disjoint subtree tasks inside
an arbitrary execution schedule `pre ++ [U₁, U₂] ++ post` preserves the final factor bit-for-bit. -/
theorem execOps_swap_adjacent {α : Type u} (pre post : List (FootprintedOp α))
    (U₁ U₂ : FootprintedOp α) (h : DisjointFootprints U₁ U₂) (s : Cols α) :
    execOps (pre ++ [U₁, U₂] ++ post) s = execOps (pre ++ [U₂, U₁] ++ post) s := sorry

end FloodLeanFaerDirectAccel.SubtreeDisjointCommutativity
