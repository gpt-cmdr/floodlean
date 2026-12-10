module

public import FloodLeanFaerDirectAccel.Spec.SubtreeDisjointCommutativity
public import FloodLeanFaerDirectAccel.Proof.SubtreeDisjointCommutativity

/-! Non-vacuity witness for `SubtreeDisjointCommutativity` using two concrete column
operators acting on disjoint column indices (`0` and `1`) over `Cols Nat` (bit-pattern model). -/

@[expose] public section

namespace FloodLeanFaerDirectAccel.SubtreeDisjointCommutativity

/-- Left-subtree operator updating column `0` from column `0`. -/
private def leftSubtreeOp : FootprintedOp Nat where
  apply := fun s k => if k = 0 then s 0 + 1 else s k
  R := fun k => k = 0
  W := fun k => k = 0
  writeBound := fun s k hne => ite_eq_right hne
  readBound := fun s₁ s₂ k hk hagree => by
    subst hk
    rw [ite_eq_left rfl, ite_eq_left rfl, hagree 0 rfl]

/-- Right-subtree operator updating column `1` from column `1`. -/
private def rightSubtreeOp : FootprintedOp Nat where
  apply := fun s k => if k = 1 then s 1 + 2 else s k
  R := fun k => k = 1
  W := fun k => k = 1
  writeBound := fun s k hne => ite_eq_right hne
  readBound := fun s₁ s₂ k hk hagree => by
    subst hk
    rw [ite_eq_left rfl, ite_eq_left rfl, hagree 1 rfl]

/-- W.ST1 Non-vacuity witness for `DisjointFootprints`: two non-trivial column operators
with disjoint read/write footprints (`{0}` vs `{1}`), verifying both footprint disjointness
and distinct non-identity updates on column `0` and column `1`. -/
theorem disjointFootprints_witness :
    ∃ (U₁ U₂ : FootprintedOp Nat),
      DisjointFootprints U₁ U₂ ∧
      U₁.apply (U₂.apply (fun _ => 0)) 0 = 1 ∧
      U₁.apply (U₂.apply (fun _ => 0)) 1 = 2 := by
  refine ⟨leftSubtreeOp, rightSubtreeOp, ?_, rfl, rfl⟩
  refine
    { writeWrite := fun k ⟨h1, h2⟩ => by dsimp [leftSubtreeOp, rightSubtreeOp] at h1 h2; omega
      writeRead  := fun k ⟨h1, h2⟩ => by dsimp [leftSubtreeOp, rightSubtreeOp] at h1 h2; omega
      readWrite  := fun k ⟨h1, h2⟩ => by dsimp [leftSubtreeOp, rightSubtreeOp] at h1 h2; omega }

end FloodLeanFaerDirectAccel.SubtreeDisjointCommutativity
