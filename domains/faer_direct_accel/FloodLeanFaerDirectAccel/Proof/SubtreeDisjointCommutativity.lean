module

public import FloodLeanFaerDirectAccel.Spec.SubtreeDisjointCommutativity

/-!
Proof plan — `SubtreeDisjointCommutativity` (`ST.1`–`ST.5`)
Strategy: Case-split column index `k` on `(U₁.W k, U₂.W k)` using `Classical.em`, discharge the
overlap case via `h.ww`, apply `readBound` + `writeBound` via `h.wr`/`h.rw` on the single-write
cases, lift to extensional equality via `funext`, and extend to schedule swaps via `execOps_append`.
Lemmas: `execOps_append` (proved) · `disjoint_ops_commute_at` (proved) ·
  `disjoint_ops_commute` (proved) · `disjoint_footprints_symm` (proved) ·
  `composeOps_disjoint_left` (proved) · `execOps_swap_adjacent` (proved)
Paired L2 magnitude/boundary probes: `probe_subtree_etree_schedule_bit_determinism`,
  `probe_subtree_nonassociative_inner_reduction_boundary`,
  `probe_subtree_ancestor_dependency_ordering_falsifier`
first_unjustified_step: `FootprintedOp` models pure deterministic sequential inner supernode kernels without shared-memory aliasing or parallel non-associative floating-point reductions inside a supernode; inner-kernel reduction sensitivity and ancestor dependency barriers are tested in the paired L2 probes and subject to Tier A Lean `v4.36.0` compilation (`UNCOMPILED-LOCAL` on this host).
-/

@[expose] public section

namespace FloodLeanFaerDirectAccel.SubtreeDisjointCommutativity

-- ---- leaf lemmas

private theorem execOps_append {α : Type*} (xs ys : List (FootprintedOp α)) (s : Cols α) :
    execOps (xs ++ ys) s = execOps ys (execOps xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons u us ih =>
    simp only [List.cons_append, execOps]
    exact ih (u.apply s)

-- ---- frozen statements (must match Challenge/SubtreeDisjointCommutativity.lean verbatim)

/-- ST.1 Pointwise commutativity: disjoint-footprint operators produce identical values
at every column index `k` regardless of execution order. -/
theorem disjoint_ops_commute_at {α : Type*} (U₁ U₂ : FootprintedOp α)
    (h : DisjointFootprints U₁ U₂) (s : Cols α) (k : Nat) :
    U₁.apply (U₂.apply s) k = U₂.apply (U₁.apply s) k := by
  match Classical.em (U₁.W k), Classical.em (U₂.W k) with
  | Or.inl hW1, Or.inl hW2 =>
    exact False.elim (h.ww k ⟨hW1, hW2⟩)
  | Or.inl hW1, Or.inr hNW2 =>
    rw [U₂.writeBound (U₁.apply s) k hNW2]
    exact U₁.readBound (U₂.apply s) s k hW1 fun j hR1 =>
      U₂.writeBound s j fun hW2j => h.rw j ⟨hW2j, hR1⟩
  | Or.inr hNW1, Or.inl hW2 =>
    rw [U₁.writeBound (U₂.apply s) k hNW1]
    exact (U₂.readBound (U₁.apply s) s k hW2 fun j hR2 =>
      U₁.writeBound s j fun hW1j => h.wr j ⟨hW1j, hR2⟩).symm
  | Or.inr hNW1, Or.inr hNW2 =>
    rw [U₁.writeBound (U₂.apply s) k hNW1, U₂.writeBound s k hNW2,
      U₂.writeBound (U₁.apply s) k hNW2, U₁.writeBound s k hNW1]

/-- ST.2 Extensional commutativity: `U₁ (U₂ s) = U₂ (U₁ s)` as full column state maps,
establishing bit-exact invariance across thread scheduling orders for any value type `α`. -/
theorem disjoint_ops_commute {α : Type*} (U₁ U₂ : FootprintedOp α)
    (h : DisjointFootprints U₁ U₂) (s : Cols α) :
    U₁.apply (U₂.apply s) = U₂.apply (U₁.apply s) := by
  funext k
  exact disjoint_ops_commute_at U₁ U₂ h s k

/-- ST.3 Symmetry of footprint disjointness. -/
theorem disjoint_footprints_symm {α : Type*} (U₁ U₂ : FootprintedOp α)
    (h : DisjointFootprints U₁ U₂) :
    DisjointFootprints U₂ U₁ where
  ww := fun k ⟨h2, h1⟩ => h.ww k ⟨h1, h2⟩
  wr := fun k ⟨h2, h1⟩ => h.rw k ⟨h2, h1⟩
  rw := fun k ⟨h1, h2⟩ => h.wr k ⟨h1, h2⟩

/-- ST.4 Subtree composition closure: composing two column updates `U₁`, `U₂` that are each
disjoint from a sibling subtree `V` yields a composed subtree operator disjoint from `V`. -/
theorem composeOps_disjoint_left {α : Type*} (U₁ U₂ V : FootprintedOp α)
    (h₁ : DisjointFootprints U₁ V) (h₂ : DisjointFootprints U₂ V) :
    DisjointFootprints (composeOps U₁ U₂) V where
  ww := fun k ⟨hW12, hWV⟩ =>
    match hW12 with
    | Or.inl h1 => h₁.ww k ⟨h1, hWV⟩
    | Or.inr h2 => h₂.ww k ⟨h2, hWV⟩
  wr := fun k ⟨hW12, hRV⟩ =>
    match hW12 with
    | Or.inl h1 => h₁.wr k ⟨h1, hRV⟩
    | Or.inr h2 => h₂.wr k ⟨h2, hRV⟩
  rw := fun k ⟨hWV, hR12⟩ =>
    match hR12 with
    | Or.inl h1 => h₁.rw k ⟨hWV, h1⟩
    | Or.inr h2 => h₂.rw k ⟨hWV, h2⟩

/-- ST.5 Schedule swap invariance: swapping any two adjacent disjoint subtree tasks inside
an arbitrary execution schedule `pre ++ [U₁, U₂] ++ post` preserves the final factor bit-for-bit. -/
theorem execOps_swap_adjacent {α : Type*} (pre post : List (FootprintedOp α))
    (U₁ U₂ : FootprintedOp α) (h : DisjointFootprints U₁ U₂) (s : Cols α) :
    execOps (pre ++ [U₁, U₂] ++ post) s = execOps (pre ++ [U₂, U₁] ++ post) s := by
  rw [List.append_assoc, List.append_assoc, execOps_append, execOps_append]
  simp only [List.cons_append, List.nil_append, execOps]
  rw [disjoint_ops_commute U₁ U₂ h (execOps pre s)]

end FloodLeanFaerDirectAccel.SubtreeDisjointCommutativity
