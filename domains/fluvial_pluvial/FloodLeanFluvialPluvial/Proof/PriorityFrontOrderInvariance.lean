module

public import FloodLeanFluvialPluvial.Spec.PriorityFrontOrderInvariance

/-!
Proof plan — `PriorityFrontOrderInvariance` (`PF.1`–`PF.25`)
Strategy: `Label.join` is a commutative, associative, idempotent merge with neutral element
`unclassified` (finite case split), so folding proposals into a label is determined by the *set*
of proposed labels (`evidenceFold_eq_join`). A queue's result at one cell is the fold of the
proposals addressed to that cell (`queueStep_apply`), hence any two proposal lists with the same
membership — any order, any multiplicity — give the same map, and a list that enumerates exactly
the candidate claims reproduces the simultaneous step. Induction lifts this to whole iterations
and to the seeded pipeline. Termination counts `unclassified` cells, which drop by at least the
new frontier size each step; partition completeness counts fibres of `finalize`. Priority
winners use the same permutation lemma for `min`, and injectivity of the key for uniqueness.
Lemmas: `join_comm` · `join_assoc` · `join_idem` · `join_unclassified_right` ·
  `foldl_perm_invariant` · `evidenceFold_eq_join` · `evidence_membership_invariant` ·
  `queueStep_apply` · `queue_membership_invariant` · `queue_perm_invariant` ·
  `queue_sort_invariant` · `seed_order_invariant` · `queue_eq_growStep` ·
  `canonicalEnum_valid` · `python_rust_step_equiv` · `python_rust_iter_equiv` ·
  `full_pipeline_order_invariant` · `growStep_preserves_classified` · `unclCount_pyStep` ·
  `pyIter_converges` · `finalize_ne_unclassified` · `finalize_partition_card` ·
  `fcfs_queue_order_dependent` · `minKey_perm_invariant` · `priority_key_unique_winner`
  (all proved)
Paired probes (standalone L1 model probes; compiled-engine L2 pending):
  `probe_pf_join_semilattice_exact`, `probe_pf_queue_order_permutation_sweep`,
  `probe_pf_python_vs_queue_equivalence`, `probe_pf_seed_pair_order_invariance`,
  `probe_pf_partition_completeness`, `probe_pf_fcfs_order_dependence_falsifier`,
  `probe_pf_priority_key_tiebreak`
first_unjustified_step: That a deployed implementation's work-list really enumerates exactly the candidate claims of the snapshot (the `CanonicalEnumerator` contract), and that its growth relation `G` equals the reference adjacency / wetness / tolerance test, is assumed rather than kernel-checked; compiled-engine L2 parity is pending.
-/

@[expose] public section

noncomputable section

namespace FloodLeanFluvialPluvial.PriorityFrontOrderInvariance

open FloodLeanFluvialPluvial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- PF.1 The evidence merge is commutative. -/
theorem join_comm (a b : Label) : Label.join a b = Label.join b a := by
  cases a <;> cases b <;> rfl

/-- PF.2 The evidence merge is associative. -/
theorem join_assoc (a b c : Label) :
    Label.join (Label.join a b) c = Label.join a (Label.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- PF.3 The evidence merge is idempotent (duplicate evidence changes nothing). -/
theorem join_idem (a : Label) : Label.join a a = a := by
  cases a <;> rfl

/-- PF.4 `unclassified` is a right identity of the evidence merge. -/
theorem join_unclassified_right (a : Label) : Label.join a .unclassified = a := by
  cases a <;> rfl

/-- PF.5 A right-commutative left fold is invariant under permutation of the list. -/
theorem foldl_perm_invariant {α β : Type*} (f : β → α → β)
    (hf : ∀ b x y, f (f b x) y = f (f b y) x) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∀ b, l₁.foldl f b = l₂.foldl f b := by
  induction h with
  | nil => intro b; rfl
  | cons x _ ih => intro b; simp only [List.foldl_cons]; exact ih _
  | swap x y l => intro b; simp only [List.foldl_cons]; rw [hf]
  | trans _ _ ih₁ ih₂ => intro b; rw [ih₁, ih₂]

private lemma join_evidenceOf_step (x a : Label) (hF hP hA : Bool) :
    Label.join (Label.join x a) (evidenceOf hF hP hA) =
      Label.join x (evidenceOf (decide (a = .fluvial) || hF) (decide (a = .pluvial) || hP)
        (decide (a = .ambiguous) || hA)) := by
  cases x <;> cases a <;> cases hF <;> cases hP <;> cases hA <;> decide

/-- PF.6 Folding evidence depends only on which labels occur: it equals the start label joined
with the canonical evidence label of the occurring labels. -/
theorem evidenceFold_eq_join (x : Label) (ls : List Label) :
    evidenceFold x ls = Label.join x (evidenceOf (decide (Label.fluvial ∈ ls))
      (decide (Label.pluvial ∈ ls)) (decide (Label.ambiguous ∈ ls))) := by
  induction ls generalizing x with
  | nil => cases x <;> rfl
  | cons a as ih =>
    have ih' := ih (Label.join x a)
    simp only [evidenceFold, List.foldl_cons] at ih' ⊢
    rw [ih', join_evidenceOf_step]
    congr 2
    · cases a <;> simp
    · cases a <;> simp
    · cases a <;> simp

/-- PF.7 Two evidence lists with the same members (any order, any multiplicity) fold to the
same label. -/
theorem evidence_membership_invariant (x : Label) {ls₁ ls₂ : List Label}
    (h : ∀ l, l ∈ ls₁ ↔ l ∈ ls₂) : evidenceFold x ls₁ = evidenceFold x ls₂ := by
  rw [evidenceFold_eq_join, evidenceFold_eq_join]
  simp only [h]

omit [Fintype ι] in
/-- PF.8 Per-cell form of the queue: the label of `n` is the fold of the proposals for `n`. -/
theorem queueStep_apply (M : ι → Label) (props : List (ι × Label)) (n : ι) :
    queueStep M props n =
      evidenceFold (M n) ((props.filter (fun p => p.1 = n)).map Prod.snd) := by
  induction props generalizing M with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih (applyProposal M p)
    simp only [queueStep, List.foldl_cons] at ih' ⊢
    rw [ih']
    by_cases hp : p.1 = n
    · have hval : applyProposal M p n = Label.join (M n) p.2 := by
        simp [applyProposal, hp]
      rw [hval, List.filter_cons_of_pos (by simpa using hp)]
      simp [evidenceFold]
    · have hval : applyProposal M p n = M n := by
        simp [applyProposal, Ne.symm hp]
      rw [hval, List.filter_cons_of_neg (by simpa using hp)]

omit [Fintype ι] in
private lemma mem_cell_labels (props : List (ι × Label)) (n : ι) (lab : Label) :
    lab ∈ (props.filter (fun p => p.1 = n)).map Prod.snd ↔ (n, lab) ∈ props := by
  constructor
  · intro h
    obtain ⟨⟨m, l⟩, hm, hml⟩ := List.mem_map.1 h
    have hm' := List.mem_filter.1 hm
    have hmn : m = n := by simpa using hm'.2
    simp only at hml
    rw [← hmn, ← hml]
    exact hm'.1
  · intro h
    exact List.mem_map.2 ⟨(n, lab), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩

omit [Fintype ι] in
/-- PF.9 Queue-order invariance: two proposal lists with the same members (any order, any
multiplicity) produce the same label map. -/
theorem queue_membership_invariant (M : ι → Label) {props₁ props₂ : List (ι × Label)}
    (h : ∀ p, p ∈ props₁ ↔ p ∈ props₂) : queueStep M props₁ = queueStep M props₂ := by
  funext n
  rw [queueStep_apply, queueStep_apply]
  apply evidence_membership_invariant
  intro l
  rw [mem_cell_labels, mem_cell_labels]
  exact h _

omit [Fintype ι] in
/-- PF.10 Queue-order invariance under any permutation of the proposals. -/
theorem queue_perm_invariant (M : ι → Label) {props₁ props₂ : List (ι × Label)}
    (h : props₁.Perm props₂) : queueStep M props₁ = queueStep M props₂ :=
  queue_membership_invariant M fun _ => h.mem_iff

omit [Fintype ι] in
/-- PF.11 Sorting the proposals by any comparison (any priority-queue key) does not change the
result. -/
theorem queue_sort_invariant (M : ι → Label) (props : List (ι × Label))
    (le : ι × Label → ι × Label → Bool) :
    queueStep M (props.mergeSort le) = queueStep M props :=
  queue_perm_invariant M (List.mergeSort_perm props le)

omit [Fintype ι] in
/-- PF.12 Seed-order invariance: seed labels depend only on the set of boundary pairs. -/
theorem seed_order_invariant {pairs₁ pairs₂ : List (ι × ι)}
    (h : ∀ pr, pr ∈ pairs₁ ↔ pr ∈ pairs₂) : seedLabels pairs₁ = seedLabels pairs₂ := by
  unfold seedLabels
  apply queue_membership_invariant
  intro p
  simp only [seedProposals, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨pr, hpr, hp⟩; exact ⟨pr, (h pr).1 hpr, hp⟩
  · rintro ⟨pr, hpr, hp⟩; exact ⟨pr, (h pr).2 hpr, hp⟩

/-- PF.13 A proposal list that enumerates exactly the candidate claims reproduces the
simultaneous growth step, whatever its order and multiplicity. -/
theorem queue_eq_growStep (G : ι → ι → Bool) (L : ι → Label) (F P : Finset ι)
    (props : List (ι × Label)) (h : ProposalEnumeration G L F P props) :
    queueStep L props = growStep G L F P := by
  funext n
  have hm : ∀ lab, lab ∈ (props.filter (fun p => p.1 = n)).map Prod.snd ↔
      (lab = .fluvial ∧ n ∈ frontCands G L F) ∨ (lab = .pluvial ∧ n ∈ frontCands G L P) :=
    fun lab => (mem_cell_labels props n lab).trans (h.exact n lab)
  rw [queueStep_apply, evidenceFold_eq_join]
  have e1 : decide (Label.fluvial ∈ (props.filter (fun p => p.1 = n)).map Prod.snd) =
      decide (n ∈ frontCands G L F) := decide_eq_decide.2 (by rw [hm]; simp)
  have e2 : decide (Label.pluvial ∈ (props.filter (fun p => p.1 = n)).map Prod.snd) =
      decide (n ∈ frontCands G L P) := decide_eq_decide.2 (by rw [hm]; simp)
  have e3 : decide (Label.ambiguous ∈ (props.filter (fun p => p.1 = n)).map Prod.snd) =
      false := by
    rw [decide_eq_false_iff_not, hm]; simp
  rw [e1, e2, e3]
  unfold growStep
  by_cases hF : n ∈ frontCands G L F
  · have hL : L n = .unclassified := (Finset.mem_filter.1 hF).2.1
    by_cases hP : n ∈ frontCands G L P
    · simp [hF, hP, hL, evidenceOf, Label.join]
    · simp [hF, hP, hL, evidenceOf, Label.join]
  · by_cases hP : n ∈ frontCands G L P
    · have hL : L n = .unclassified := (Finset.mem_filter.1 hP).2.1
      simp [hF, hP, hL, evidenceOf, Label.join]
    · simp [hF, hP, evidenceOf, join_unclassified_right]

omit [DecidableEq ι] in
/-- PF.14 The concrete generator `canonicalEnum` satisfies the shared enumeration contract. -/
theorem canonicalEnum_valid (G : ι → ι → Bool) : CanonicalEnumerator G (canonicalEnum G) := by
  refine ⟨fun L F P => ⟨fun n lab => ?_⟩⟩
  simp only [canonicalEnum, List.mem_append, List.mem_map, Finset.mem_toList, Prod.mk.injEq]
  constructor
  · rintro (⟨m, hm, rfl, rfl⟩ | ⟨m, hm, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hm⟩
    · exact Or.inr ⟨rfl, hm⟩
  · rintro (⟨rfl, hm⟩ | ⟨rfl, hm⟩)
    · exact Or.inl ⟨n, hm, rfl, rfl⟩
    · exact Or.inr ⟨n, hm, rfl, rfl⟩

/-- PF.15 Python ↔ queue structural equivalence for one growth step: any implementation whose
proposal generator meets the shared contract takes exactly the reference step. -/
theorem python_rust_step_equiv (G : ι → ι → Bool)
    (enum : (ι → Label) → Finset ι → Finset ι → List (ι × Label))
    (h : CanonicalEnumerator G enum) (s : GrowState ι) :
    queueGrowStep enum s = pyStep G s := by
  unfold queueGrowStep pyStep
  rw [queue_eq_growStep G s.L s.F s.P _ (h.valid _ _ _)]

/-- PF.16 Python ↔ queue structural equivalence for every number of growth iterations. -/
theorem python_rust_iter_equiv (G : ι → ι → Bool)
    (enum : (ι → Label) → Finset ι → Finset ι → List (ι × Label))
    (h : CanonicalEnumerator G enum) (s : GrowState ι) :
    ∀ k, queueIter enum s k = pyIter G s k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [queueIter, pyIter, ih, python_rust_step_equiv G enum h]

/-- PF.17 End-to-end order invariance: seeding from the same set of boundary pairs (any order,
any multiplicity) and growing with any contract-conforming implementation gives the reference
finalised labels. -/
theorem full_pipeline_order_invariant (G : ι → ι → Bool)
    (enum : (ι → Label) → Finset ι → Finset ι → List (ι × Label))
    (h : CanonicalEnumerator G enum) {pairs₁ pairs₂ : List (ι × ι)}
    (hp : ∀ pr, pr ∈ pairs₁ ↔ pr ∈ pairs₂) (k : ℕ) :
    finalize (queueIter enum (seedState pairs₁) k).L =
      finalize (pyIter G (seedState pairs₂) k).L := by
  have hs : seedState pairs₁ = seedState pairs₂ := by
    unfold seedState
    rw [seed_order_invariant hp]
  rw [python_rust_iter_equiv G enum h, hs]

/-- PF.18 Labels are final: a classified cell never changes in a growth step. -/
theorem growStep_preserves_classified (G : ι → ι → Bool) (L : ι → Label) (F P : Finset ι)
    (n : ι) (hn : L n ≠ .unclassified) : growStep G L F P n = L n := by
  have hF : n ∉ frontCands G L F := by simp [frontCands, hn]
  have hP : n ∉ frontCands G L P := by simp [frontCands, hn]
  simp [growStep, hF, hP]

/-- PF.19 Each growth step removes at least as many `unclassified` cells as it puts on the new
frontiers. -/
theorem unclCount_pyStep (G : ι → ι → Bool) (s : GrowState ι) :
    unclCount (pyStep G s).L + ((pyStep G s).F ∪ (pyStep G s).P).card ≤ unclCount s.L := by
  set U := Finset.univ.filter fun n => s.L n = Label.unclassified with hU
  set U' := Finset.univ.filter fun n => (pyStep G s).L n = Label.unclassified with hU'
  set N := (pyStep G s).F ∪ (pyStep G s).P with hN
  have hstep : ∀ n, (pyStep G s).L n = growStep G s.L s.F s.P n := fun _ => rfl
  have hsub : U' ∪ N ⊆ U := by
    intro n hn
    rcases Finset.mem_union.1 hn with hn | hn
    · have h1 : (pyStep G s).L n = .unclassified := (Finset.mem_filter.1 hn).2
      by_contra hc
      have hc' : s.L n ≠ .unclassified := fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [hstep, growStep_preserves_classified G s.L s.F s.P n hc'] at h1
      exact hc' h1
    · rcases Finset.mem_union.1 hn with hn | hn
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hn).2.1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hn).2.1⟩
  have hdisj : Disjoint U' N := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 : (pyStep G s).L n = .unclassified := (Finset.mem_filter.1 hn1).2
    rcases Finset.mem_union.1 hn2 with hn | hn
    · have h2 : (pyStep G s).L n = .fluvial := (Finset.mem_filter.1 hn).2.2
      rw [h1] at h2; exact Label.noConfusion h2
    · have h2 : (pyStep G s).L n = .pluvial := (Finset.mem_filter.1 hn).2.2
      rw [h1] at h2; exact Label.noConfusion h2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  exact hcard

private lemma pyStep_of_empty (G : ι → ι → Bool) (s : GrowState ι) (hF : s.F = ∅)
    (hP : s.P = ∅) : (pyStep G s).L = s.L ∧ (pyStep G s).F = ∅ ∧ (pyStep G s).P = ∅ := by
  have hL : (pyStep G s).L = s.L := by
    funext n
    show growStep G s.L s.F s.P n = s.L n
    simp [growStep, frontCands, hF, hP]
  refine ⟨hL, ?_, ?_⟩
  · show Finset.univ.filter (fun n => s.L n = .unclassified ∧ (pyStep G s).L n = .fluvial) = ∅
    rw [hL]
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro h1 h2; rw [h1] at h2; exact Label.noConfusion h2
  · show Finset.univ.filter (fun n => s.L n = .unclassified ∧ (pyStep G s).L n = .pluvial) = ∅
    rw [hL]
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro h1 h2; rw [h1] at h2; exact Label.noConfusion h2

/-- PF.20 Termination: within `card ι + 1` iterations both frontiers are empty and the labels
are stationary from then on. -/
theorem pyIter_converges (G : ι → ι → Bool) (s : GrowState ι) :
    ∃ j, j ≤ Fintype.card ι + 1 ∧ ∀ m, j ≤ m → (pyIter G s m).L = (pyIter G s j).L := by
  have hdec : ∀ K, (∀ j, 1 ≤ j → j ≤ K → ((pyIter G s j).F ∪ (pyIter G s j).P).Nonempty) →
      unclCount (pyIter G s K).L + K ≤ unclCount s.L := by
    intro K
    induction K with
    | zero => intro _; simp [pyIter]
    | succ K ih =>
      intro hne
      have h1 := ih (fun j hj hjK => hne j hj (Nat.le_succ_of_le hjK))
      have h2 := unclCount_pyStep G (pyIter G s K)
      have h3 : 1 ≤ ((pyIter G s (K + 1)).F ∪ (pyIter G s (K + 1)).P).card :=
        Finset.card_pos.2 (hne (K + 1) (Nat.le_add_left 1 K) le_rfl)
      simp only [pyIter] at h3 ⊢
      omega
  have hex : ∃ j, 1 ≤ j ∧ j ≤ Fintype.card ι + 1 ∧
      (pyIter G s j).F ∪ (pyIter G s j).P = ∅ := by
    by_contra hcon
    push Not at hcon
    have h := hdec (Fintype.card ι + 1)
      (fun j hj hjK => hcon j hj hjK)
    have hle : unclCount s.L ≤ Fintype.card ι := by
      unfold unclCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  obtain ⟨j, -, hjK, hj⟩ := hex
  refine ⟨j, hjK, ?_⟩
  have hFP : (pyIter G s j).F = ∅ ∧ (pyIter G s j).P = ∅ := Finset.union_eq_empty.1 hj
  have hstable : ∀ m, j ≤ m → (pyIter G s m).L = (pyIter G s j).L ∧
      (pyIter G s m).F = ∅ ∧ (pyIter G s m).P = ∅ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨rfl, hFP⟩
    | succ m _ ih =>
      obtain ⟨hL, hF, hP⟩ := ih
      obtain ⟨hL', hF', hP'⟩ := pyStep_of_empty G (pyIter G s m) hF hP
      exact ⟨by rw [pyIter, hL', hL], by rw [pyIter, hF'], by rw [pyIter, hP']⟩
  exact fun m hm => (hstable m hm).1

omit [Fintype ι] [DecidableEq ι] in
/-- PF.21 After finalisation no cell is `unclassified`. -/
theorem finalize_ne_unclassified (L : ι → Label) (n : ι) : finalize L n ≠ .unclassified := by
  unfold finalize
  split_ifs with h
  · exact Label.noConfusion
  · exact h

omit [DecidableEq ι] in
/-- PF.22 Disjoint partition completeness: every cell lies in exactly one of the `fluvial`,
`pluvial`, `ambiguous` classes, so the three class sizes add up to the number of cells. -/
theorem finalize_partition_card (L : ι → Label) :
    (labelClass (finalize L) .fluvial).card + (labelClass (finalize L) .pluvial).card +
      (labelClass (finalize L) .ambiguous).card = Fintype.card ι := by
  simp only [labelClass, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc (∑ x : ι, ((if finalize L x = .fluvial then 1 else 0) +
          (if finalize L x = .pluvial then 1 else 0) +
          (if finalize L x = .ambiguous then 1 else 0)))
      = ∑ _x : ι, 1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold finalize
        cases h : L x <;> simp
    _ = Fintype.card ι := by simp

/-- PF.23 Necessity of the merge rule: a naive first-come-first-served queue is order-dependent
(the same two proposals in swapped order give `fluvial` versus `pluvial`), while the
`Label.join` queue gives `ambiguous` in both orders. -/
theorem fcfs_queue_order_dependent :
    ∃ props₁ props₂ : List (Fin 1 × Label), props₁.Perm props₂ ∧
      fcfsQueue (fun _ => Label.unclassified) props₁ 0 = .fluvial ∧
      fcfsQueue (fun _ => Label.unclassified) props₂ 0 = .pluvial ∧
      queueStep (fun _ => Label.unclassified) props₁ 0 = .ambiguous ∧
      queueStep (fun _ => Label.unclassified) props₂ 0 = .ambiguous := by
  refine ⟨[(0, .fluvial), (0, .pluvial)], [(0, .pluvial), (0, .fluvial)],
    List.Perm.swap _ _ _, ?_, ?_, ?_, ?_⟩ <;> decide

/-- PF.24 Deterministic-priority invariance: the winning (smallest) canonical key does not
depend on the order in which offers are enumerated. -/
theorem minKey_perm_invariant {α : Type*} (key : α → ℕ) {o₁ o₂ : List α} (h : o₁.Perm o₂) :
    minKey key o₁ = minKey key o₂ :=
  foldl_perm_invariant _ (fun b x y => min_right_comm b (key x : WithTop ℕ) (key y)) h ⊤

/-- PF.25 Deterministic tie-breaking: with an injective canonical key, every non-empty offer
list has exactly one winning offer. -/
theorem priority_key_unique_winner {α : Type*} [DecidableEq α] (key : α → ℕ)
    (hkey : Function.Injective key) (offers : List α) (hne : offers ≠ []) :
    ∃! a, a ∈ offers ∧ ∀ b ∈ offers, key a ≤ key b := by
  obtain ⟨a, ha, hmin⟩ := offers.toFinset.exists_min_image key
    (List.toFinset_nonempty_iff offers |>.2 hne)
  refine ⟨a, ⟨List.mem_toFinset.1 ha, fun b hb => hmin b (List.mem_toFinset.2 hb)⟩, ?_⟩
  rintro a' ⟨ha', hmin'⟩
  exact hkey (le_antisymm (hmin' a (List.mem_toFinset.1 ha)) (hmin a' (List.mem_toFinset.2 ha')))

end FloodLeanFluvialPluvial.PriorityFrontOrderInvariance
