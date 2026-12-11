module

public import FloodLeanFluvialPluvial.Spec.PriorityFrontOrderInvariance

/-! Frozen challenge statements for `PriorityFrontOrderInvariance`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanFluvialPluvial.PriorityFrontOrderInvariance

open FloodLeanFluvialPluvial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- PF.1 The evidence merge is commutative. -/
theorem join_comm (a b : Label) : Label.join a b = Label.join b a := sorry

/-- PF.2 The evidence merge is associative. -/
theorem join_assoc (a b c : Label) :
    Label.join (Label.join a b) c = Label.join a (Label.join b c) := sorry

/-- PF.3 The evidence merge is idempotent (duplicate evidence changes nothing). -/
theorem join_idem (a : Label) : Label.join a a = a := sorry

/-- PF.4 `unclassified` is a right identity of the evidence merge. -/
theorem join_unclassified_right (a : Label) : Label.join a .unclassified = a := sorry

/-- PF.5 A right-commutative left fold is invariant under permutation of the list. -/
theorem foldl_perm_invariant {α β : Type*} (f : β → α → β)
    (hf : ∀ b x y, f (f b x) y = f (f b y) x) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∀ b, l₁.foldl f b = l₂.foldl f b := sorry

/-- PF.6 Folding evidence depends only on which labels occur: it equals the start label joined
with the canonical evidence label of the occurring labels. -/
theorem evidenceFold_eq_join (x : Label) (ls : List Label) :
    evidenceFold x ls = Label.join x (evidenceOf (decide (Label.fluvial ∈ ls))
      (decide (Label.pluvial ∈ ls)) (decide (Label.ambiguous ∈ ls))) := sorry

/-- PF.7 Two evidence lists with the same members (any order, any multiplicity) fold to the
same label. -/
theorem evidence_membership_invariant (x : Label) {ls₁ ls₂ : List Label}
    (h : ∀ l, l ∈ ls₁ ↔ l ∈ ls₂) : evidenceFold x ls₁ = evidenceFold x ls₂ := sorry

omit [Fintype ι] in
/-- PF.8 Per-cell form of the queue: the label of `n` is the fold of the proposals for `n`. -/
theorem queueStep_apply (M : ι → Label) (props : List (ι × Label)) (n : ι) :
    queueStep M props n =
      evidenceFold (M n) ((props.filter (fun p => p.1 = n)).map Prod.snd) := sorry

omit [Fintype ι] in
/-- PF.9 Queue-order invariance: two proposal lists with the same members (any order, any
multiplicity) produce the same label map. -/
theorem queue_membership_invariant (M : ι → Label) {props₁ props₂ : List (ι × Label)}
    (h : ∀ p, p ∈ props₁ ↔ p ∈ props₂) : queueStep M props₁ = queueStep M props₂ := sorry

omit [Fintype ι] in
/-- PF.10 Queue-order invariance under any permutation of the proposals. -/
theorem queue_perm_invariant (M : ι → Label) {props₁ props₂ : List (ι × Label)}
    (h : props₁.Perm props₂) : queueStep M props₁ = queueStep M props₂ := sorry

omit [Fintype ι] in
/-- PF.11 Sorting the proposals by any comparison (any priority-queue key) does not change the
result. -/
theorem queue_sort_invariant (M : ι → Label) (props : List (ι × Label))
    (le : ι × Label → ι × Label → Bool) :
    queueStep M (props.mergeSort le) = queueStep M props := sorry

omit [Fintype ι] in
/-- PF.12 Seed-order invariance: seed labels depend only on the set of boundary pairs. -/
theorem seed_order_invariant {pairs₁ pairs₂ : List (ι × ι)}
    (h : ∀ pr, pr ∈ pairs₁ ↔ pr ∈ pairs₂) : seedLabels pairs₁ = seedLabels pairs₂ := sorry

/-- PF.13 A proposal list that enumerates exactly the candidate claims reproduces the
simultaneous growth step, whatever its order and multiplicity. -/
theorem queue_eq_growStep (G : ι → ι → Bool) (L : ι → Label) (F P : Finset ι)
    (props : List (ι × Label)) (h : ProposalEnumeration G L F P props) :
    queueStep L props = growStep G L F P := sorry

omit [DecidableEq ι] in
/-- PF.14 The concrete generator `canonicalEnum` satisfies the shared enumeration contract. -/
theorem canonicalEnum_valid (G : ι → ι → Bool) : CanonicalEnumerator G (canonicalEnum G) := sorry

/-- PF.15 Python ↔ queue structural equivalence for one growth step: any implementation whose
proposal generator meets the shared contract takes exactly the reference step. -/
theorem python_rust_step_equiv (G : ι → ι → Bool)
    (enum : (ι → Label) → Finset ι → Finset ι → List (ι × Label))
    (h : CanonicalEnumerator G enum) (s : GrowState ι) :
    queueGrowStep enum s = pyStep G s := sorry

/-- PF.16 Python ↔ queue structural equivalence for every number of growth iterations. -/
theorem python_rust_iter_equiv (G : ι → ι → Bool)
    (enum : (ι → Label) → Finset ι → Finset ι → List (ι × Label))
    (h : CanonicalEnumerator G enum) (s : GrowState ι) :
    ∀ k, queueIter enum s k = pyIter G s k := sorry

/-- PF.17 End-to-end order invariance: seeding from the same set of boundary pairs (any order,
any multiplicity) and growing with any contract-conforming implementation gives the reference
finalised labels. -/
theorem full_pipeline_order_invariant (G : ι → ι → Bool)
    (enum : (ι → Label) → Finset ι → Finset ι → List (ι × Label))
    (h : CanonicalEnumerator G enum) {pairs₁ pairs₂ : List (ι × ι)}
    (hp : ∀ pr, pr ∈ pairs₁ ↔ pr ∈ pairs₂) (k : ℕ) :
    finalize (queueIter enum (seedState pairs₁) k).L =
      finalize (pyIter G (seedState pairs₂) k).L := sorry

/-- PF.18 Labels are final: a classified cell never changes in a growth step. -/
theorem growStep_preserves_classified (G : ι → ι → Bool) (L : ι → Label) (F P : Finset ι)
    (n : ι) (hn : L n ≠ .unclassified) : growStep G L F P n = L n := sorry

/-- PF.19 Each growth step removes at least as many `unclassified` cells as it puts on the new
frontiers. -/
theorem unclCount_pyStep (G : ι → ι → Bool) (s : GrowState ι) :
    unclCount (pyStep G s).L + ((pyStep G s).F ∪ (pyStep G s).P).card ≤ unclCount s.L := sorry

/-- PF.20 Termination: within `card ι + 1` iterations both frontiers are empty and the labels
are stationary from then on. -/
theorem pyIter_converges (G : ι → ι → Bool) (s : GrowState ι) :
    ∃ j, j ≤ Fintype.card ι + 1 ∧ ∀ m, j ≤ m → (pyIter G s m).L = (pyIter G s j).L := sorry

omit [Fintype ι] [DecidableEq ι] in
/-- PF.21 After finalisation no cell is `unclassified`. -/
theorem finalize_ne_unclassified (L : ι → Label) (n : ι) : finalize L n ≠ .unclassified := sorry

omit [DecidableEq ι] in
/-- PF.22 Disjoint partition completeness: every cell lies in exactly one of the `fluvial`,
`pluvial`, `ambiguous` classes, so the three class sizes add up to the number of cells. -/
theorem finalize_partition_card (L : ι → Label) :
    (labelClass (finalize L) .fluvial).card + (labelClass (finalize L) .pluvial).card +
      (labelClass (finalize L) .ambiguous).card = Fintype.card ι := sorry

/-- PF.23 Necessity of the merge rule: a naive first-come-first-served queue is order-dependent
(the same two proposals in swapped order give `fluvial` versus `pluvial`), while the
`Label.join` queue gives `ambiguous` in both orders. -/
theorem fcfs_queue_order_dependent :
    ∃ props₁ props₂ : List (Fin 1 × Label), props₁.Perm props₂ ∧
      fcfsQueue (fun _ => Label.unclassified) props₁ 0 = .fluvial ∧
      fcfsQueue (fun _ => Label.unclassified) props₂ 0 = .pluvial ∧
      queueStep (fun _ => Label.unclassified) props₁ 0 = .ambiguous ∧
      queueStep (fun _ => Label.unclassified) props₂ 0 = .ambiguous := sorry

/-- PF.24 Deterministic-priority invariance: the winning (smallest) canonical key does not
depend on the order in which offers are enumerated. -/
theorem minKey_perm_invariant {α : Type*} (key : α → ℕ) {o₁ o₂ : List α} (h : o₁.Perm o₂) :
    minKey key o₁ = minKey key o₂ := sorry

/-- PF.25 Deterministic tie-breaking: with an injective canonical key, every non-empty offer
list has exactly one winning offer. -/
theorem priority_key_unique_winner {α : Type*} [DecidableEq α] (key : α → ℕ)
    (hkey : Function.Injective key) (offers : List α) (hne : offers ≠ []) :
    ∃! a, a ∈ offers ∧ ∀ b ∈ offers, key a ≤ key b := sorry

end FloodLeanFluvialPluvial.PriorityFrontOrderInvariance
