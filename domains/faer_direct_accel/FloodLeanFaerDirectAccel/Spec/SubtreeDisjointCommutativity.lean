module

/-!
# Spec `SubtreeDisjointCommutativity` (Subtree-Parallel E-Tree Cholesky Bitwise Determinism)

Formal specification of pure left-looking subtree update operators over a column state map
`Cols α := Nat → α` equipped with explicit read (`R`) and write (`W`) index footprints.
Polymorphism over arbitrary value types `α : Type u` (including IEEE-754 `Float`/`UInt64` column
bit-patterns) establishes exact bitwise schedule invariance across independent elimination-tree
subtrees whenever `W₁ ∩ W₂ = ∅`, `W₁ ∩ R₂ = ∅`, and `W₂ ∩ R₁ = ∅`.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `SubtreeDisjointCommutativity`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `Cols α := Nat → α` (pure functional column map without shared-memory aliasing) | abstract-input | Subtree-parallel supernodal Cholesky column storage | `probe_subtree_etree_schedule_bit_determinism` |
| `FootprintedOp.apply` (sequential deterministic inner supernode kernel) | abstract-input | Left-looking supernode `cdiv`/`cmod` kernel | `probe_subtree_etree_schedule_bit_determinism` |
| Parallel BLAS / SIMD reduction inside a single supernode (`f64` non-associativity) | skipped-branch | Inner supernode GEMM/SYRK kernel (must stay sequential for 0-ULP determinism) | `probe_subtree_nonassociative_inner_reduction_boundary` |
| Runtime work-stealing thread scheduler / dynamic task queue (`rayon` / `ThreadPoolExecutor` worker pool) | skipped-branch | Elimination-tree task dispatcher | `probe_subtree_etree_schedule_bit_determinism` |
| Root separator / post-merge ancestor updates where `W_child ∩ R_parent ≠ ∅` | startup-override | Elimination-tree topological dependency barrier | `probe_subtree_ancestor_dependency_ordering_falsifier` |
-/

@[expose] public section

universe u

namespace FloodLeanFaerDirectAccel.SubtreeDisjointCommutativity

/-- Column state map indexing sparse factor columns by natural-number column index.
Polymorphic in `α` so equality covers both exact arithmetic and bit-exact IEEE-754 representations. -/
abbrev Cols (α : Type u) := Nat → α

/-- A pure left-looking subtree update operator on `Cols α` with declared read footprint `R`
and write footprint `W`.
- `writeBound`: columns outside `W` are preserved identically.
- `readBound`: columns inside `W` depend strictly on input columns inside `R`. -/
structure FootprintedOp (α : Type u) where
  apply : Cols α → Cols α
  R : Nat → Prop
  W : Nat → Prop
  writeBound : ∀ (s : Cols α) (k : Nat), ¬ W k → apply s k = s k
  readBound : ∀ (s₁ s₂ : Cols α) (k : Nat),
    W k → (∀ j, R j → s₁ j = s₂ j) → apply s₁ k = apply s₂ k

/-- Footprint disjointness bundle for two independent elimination-tree subtrees:
`W₁ ∩ W₂ = ∅` (`writeWrite`), `W₁ ∩ R₂ = ∅` (`writeRead`), and `W₂ ∩ R₁ = ∅` (`readWrite`). -/
structure DisjointFootprints {α : Type u} (U₁ U₂ : FootprintedOp α) : Prop where
  writeWrite : ∀ k, ¬ (U₁.W k ∧ U₂.W k)
  writeRead : ∀ k, ¬ (U₁.W k ∧ U₂.R k)
  readWrite : ∀ k, ¬ (U₂.W k ∧ U₁.R k)

/-- Sequential execution of a list of subtree operators (left to right: `u` runs before `us`). -/
def execOps {α : Type u} : List (FootprintedOp α) → Cols α → Cols α
  | [], s => s
  | u :: us, s => execOps us (u.apply s)

/-- Sequential composition `U₂ ∘ U₁` of two column operators inside one elimination-tree subtree,
preserving footprint soundness with union read and write footprints. -/
def composeOps {α : Type u} (U₁ U₂ : FootprintedOp α) : FootprintedOp α where
  apply := fun s => U₂.apply (U₁.apply s)
  R := fun k => U₁.R k ∨ U₂.R k
  W := fun k => U₁.W k ∨ U₂.W k
  writeBound := fun s k hnot =>
    Eq.trans
      (U₂.writeBound (U₁.apply s) k (fun hw => hnot (Or.inr hw)))
      (U₁.writeBound s k (fun hw => hnot (Or.inl hw)))
  readBound := fun s₁ s₂ k hw hagree =>
    let h1agree : ∀ j, U₂.R j → U₁.apply s₁ j = U₁.apply s₂ j := fun j hR2 =>
      match Classical.em (U₁.W j) with
      | Or.inl hw1 => U₁.readBound s₁ s₂ j hw1 (fun m hm => hagree m (Or.inl hm))
      | Or.inr hnw1 =>
        Eq.trans (U₁.writeBound s₁ j hnw1)
          (Eq.trans (hagree j (Or.inr hR2)) (U₁.writeBound s₂ j hnw1).symm)
    match Classical.em (U₂.W k) with
    | Or.inl hw2 => U₂.readBound (U₁.apply s₁) (U₁.apply s₂) k hw2 h1agree
    | Or.inr hnw2 =>
      let hw1 : U₁.W k :=
        match hw with
        | Or.inl h => h
        | Or.inr h => False.elim (hnw2 h)
      Eq.trans (U₂.writeBound (U₁.apply s₁) k hnw2)
        (Eq.trans
          (U₁.readBound s₁ s₂ k hw1 (fun m hm => hagree m (Or.inl hm)))
          (U₂.writeBound (U₁.apply s₂) k hnw2).symm)

end FloodLeanFaerDirectAccel.SubtreeDisjointCommutativity
