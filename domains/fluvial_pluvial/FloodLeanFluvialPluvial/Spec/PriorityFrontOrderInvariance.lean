module

public import FloodLeanFluvialPluvial.Spec.Labels

/-!
# Spec `PriorityFrontOrderInvariance` (seeded simultaneous region growth, order invariance)

Formal specification of seeded region growing (Adams & Bischof 1994; Mehnert & Jackway 1997)
as used for fluvial–pluvial flood-source delineation on a finite cell adjacency graph `ι`.

* `G c n = true` means a front at cell `c` may claim cell `n` (adjacent, valid peak timestamp
  present, and within the temporal growth tolerance); the production Python/native paths derive
  this from mesh topology, timestamp-presence / `wet_policy` rules, and millisecond tolerances,
  whereas here `G` is abstract data.
* `frontCands G L F` is the set of currently `unclassified` cells claimed by the frontier `F`.
* `growStep` is the simultaneous (set-based) growth step of the reference implementation: a cell
  claimed by both fronts in the same iteration is `ambiguous`, otherwise it takes the claiming
  front's label; classified cells never change.
* `queueStep` is a sequential (queue / work-list) implementation that processes an arbitrary
  list of proposals `(cell, label)` one at a time, merging each proposal into the snapshot
  with `Label.join`. `fcfsQueue` is the naive first-come-first-served queue that keeps the first
  label a cell receives.
* `ProposalEnumeration` states that a proposal list enumerates exactly the candidate claims of
  one growth step (in any order, with any multiplicity). `CanonicalEnumerator` states that an
  implementation's proposal generator does this at every step: the abstract contract shared by
  a Python set-based and a native (e.g. Rust) queue-based implementation.
* `seedLabels` merges `(later, earlier)` boundary pairs: the later-peaking cell is evidence for
  `fluvial`, the earlier for `pluvial`; conflicting evidence seeds `ambiguous`.
* `minKey key offers` is the deterministic-priority winner key (smallest canonical key).

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `PriorityFrontOrderInvariance`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Growth relation `G` (adjacency, timestamp presence / `wet_policy`, temporal tolerance) as abstract Boolean data; mesh topology extraction, missing/dry/invalid cell states, millisecond threshold guards, and native `delta_t = 0` / override boundaries NOT modelled | abstract-input | `HdfFluvialPluvial.py` (`_grow_regions`, native wrapper) & `fast-hdf` `fluvial.rs` | `probe_pf_python_vs_queue_equivalence` (raw pre-finalized & contested-growth check; standalone L1; compiled-engine L2 pending) |
| Proposal list order (queue / priority-queue / sorted iteration order of an implementation) | abstract-input | Implementation iteration order (`_grow_regions` / `fluvial.rs` wave loop) | `probe_pf_queue_order_permutation_sweep` (standalone L1 model probe; compiled-engine L2 pending) |
| First-come-first-served queue (order-dependent counterexample: the first proposal wins) | skipped-branch | Order-dependent FCFS queue falsifier (model-level) | `probe_pf_fcfs_order_dependence_falsifier` (standalone L1 model probe; compiled-engine L2 pending) |
| Boundary-pair detection `abs(t1 - t2) >= delta_t` on positive `delta_t` with all timestamps present; equal-time dual voting at `delta_t = 0` in raw Rust and native `delta_t = 0` refusal NOT modelled | abstract-input | `HdfFluvialPluvial.py` (`_find_boundary_pairs`, native wrapper) & `fluvial.rs` | `probe_pf_seed_pair_order_invariance` (standalone L1 model probe; compiled-engine L2 pending) |
| Remaining `unclassified` cells finalised as `ambiguous` (and native wrapper mapping raw `Unclassified`/`MissingTime` to `Ambiguous`) | startup-override | `HdfFluvialPluvial.py` finalisation & native adapter | `probe_pf_partition_completeness` (standalone L1 model probe; compiled-engine L2 pending) |
| Generic injective canonical priority key `key : α → ℕ` (prior context: Mehnert & Jackway 1997 simultaneous processing of tied priorities) | abstract-input | Generic deterministic-priority selection (model-level; Mehnert & Jackway 1997 context) | `probe_pf_priority_key_tiebreak` (standalone L1 model probe; compiled-engine L2 pending) |
-/

@[expose] public section

noncomputable section

namespace FloodLeanFluvialPluvial.PriorityFrontOrderInvariance

open FloodLeanFluvialPluvial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fold a list of proposed labels into a starting label with `Label.join`. -/
def evidenceFold (x : Label) (ls : List Label) : Label :=
  ls.foldl Label.join x

/-- Canonical evidence label determined only by which labels were proposed. -/
def evidenceOf (hF hP hA : Bool) : Label :=
  if hA then .ambiguous
  else if hF && hP then .ambiguous
  else if hF then .fluvial
  else if hP then .pluvial
  else .unclassified

/-- Currently `unclassified` cells claimed by some frontier cell of `F`. -/
def frontCands (G : ι → ι → Bool) (L : ι → Label) (F : Finset ι) : Finset ι :=
  Finset.univ.filter fun n => L n = .unclassified ∧ ∃ c ∈ F, G c n = true

/-- Simultaneous (set-based) growth step: claimed by both fronts gives `ambiguous`; claimed by
one front gives that front's label; otherwise the label is unchanged. -/
def growStep (G : ι → ι → Bool) (L : ι → Label) (F P : Finset ι) : ι → Label := fun n =>
  if n ∈ frontCands G L F ∧ n ∈ frontCands G L P then .ambiguous
  else if n ∈ frontCands G L F then .fluvial
  else if n ∈ frontCands G L P then .pluvial
  else L n

/-- Merge one proposal `(cell, label)` into a label map with `Label.join`. -/
def applyProposal (M : ι → Label) (p : ι × Label) : ι → Label :=
  Function.update M p.1 (Label.join (M p.1) p.2)

/-- Sequential queue implementation: process the proposals one at a time, in list order. -/
def queueStep (M : ι → Label) (props : List (ι × Label)) : ι → Label :=
  props.foldl applyProposal M

/-- Naive first-come-first-served proposal: only an `unclassified` cell accepts a label. -/
def fcfsApply (M : ι → Label) (p : ι × Label) : ι → Label :=
  if M p.1 = .unclassified then Function.update M p.1 p.2 else M

/-- Naive first-come-first-served queue. -/
def fcfsQueue (M : ι → Label) (props : List (ι × Label)) : ι → Label :=
  props.foldl fcfsApply M

/-- A proposal list enumerates exactly the candidate claims of one growth step, in any order and
with any multiplicity. -/
structure ProposalEnumeration (G : ι → ι → Bool) (L : ι → Label) (F P : Finset ι)
    (props : List (ι × Label)) : Prop where
  exact : ∀ n lab, (n, lab) ∈ props ↔
    (lab = .fluvial ∧ n ∈ frontCands G L F) ∨ (lab = .pluvial ∧ n ∈ frontCands G L P)

/-- Region-growth state: labels and the two active frontiers. -/
structure GrowState (ι : Type*) where
  L : ι → Label
  F : Finset ι
  P : Finset ι

/-- Advance a state to new labels `L'`: the new frontiers are the newly fluvial and newly
pluvial cells (newly `ambiguous` cells do not grow). -/
def nextState (s : GrowState ι) (L' : ι → Label) : GrowState ι where
  L := L'
  F := Finset.univ.filter fun n => s.L n = .unclassified ∧ L' n = .fluvial
  P := Finset.univ.filter fun n => s.L n = .unclassified ∧ L' n = .pluvial

/-- Reference (set-based, simultaneous) growth step. -/
def pyStep (G : ι → ι → Bool) (s : GrowState ι) : GrowState ι :=
  nextState s (growStep G s.L s.F s.P)

/-- Reference growth iteration. -/
def pyIter (G : ι → ι → Bool) (s : GrowState ι) : ℕ → GrowState ι
  | 0 => s
  | k + 1 => pyStep G (pyIter G s k)

/-- Queue-based growth step driven by a proposal generator `enum`. -/
def queueGrowStep (enum : (ι → Label) → Finset ι → Finset ι → List (ι × Label))
    (s : GrowState ι) : GrowState ι :=
  nextState s (queueStep s.L (enum s.L s.F s.P))

/-- Queue-based growth iteration. -/
def queueIter (enum : (ι → Label) → Finset ι → Finset ι → List (ι × Label))
    (s : GrowState ι) : ℕ → GrowState ι
  | 0 => s
  | k + 1 => queueGrowStep enum (queueIter enum s k)

/-- An implementation's proposal generator enumerates exactly the candidate claims at every
step (the shared structural contract of two implementations). -/
structure CanonicalEnumerator (G : ι → ι → Bool)
    (enum : (ι → Label) → Finset ι → Finset ι → List (ι × Label)) : Prop where
  valid : ∀ L F P, ProposalEnumeration G L F P (enum L F P)

/-- One concrete generator: fluvial claims, then pluvial claims, each in `Finset.toList` order. -/
def canonicalEnum (G : ι → ι → Bool) (L : ι → Label) (F P : Finset ι) : List (ι × Label) :=
  (frontCands G L F).toList.map (fun n => (n, Label.fluvial)) ++
    (frontCands G L P).toList.map (fun n => (n, Label.pluvial))

/-- Seed proposals from ordered boundary pairs `(later, earlier)`. -/
def seedProposals (pairs : List (ι × ι)) : List (ι × Label) :=
  pairs.flatMap fun pr => [(pr.1, Label.fluvial), (pr.2, Label.pluvial)]

/-- Seed labels: merge all boundary-pair evidence into an all-`unclassified` map. -/
def seedLabels (pairs : List (ι × ι)) : ι → Label :=
  queueStep (fun _ => Label.unclassified) (seedProposals pairs)

/-- Initial growth state from seed labels (only `fluvial` and `pluvial` seeds grow). -/
def seedState (pairs : List (ι × ι)) : GrowState ι where
  L := seedLabels pairs
  F := Finset.univ.filter fun n => seedLabels pairs n = .fluvial
  P := Finset.univ.filter fun n => seedLabels pairs n = .pluvial

/-- Finalisation: remaining `unclassified` cells become `ambiguous`. -/
def finalize (L : ι → Label) : ι → Label := fun n =>
  if L n = .unclassified then .ambiguous else L n

/-- Number of `unclassified` cells. -/
def unclCount (L : ι → Label) : ℕ :=
  (Finset.univ.filter fun n => L n = .unclassified).card

/-- Cells carrying label `lab`. -/
def labelClass (L : ι → Label) (lab : Label) : Finset ι :=
  Finset.univ.filter fun n => L n = lab

/-- Deterministic-priority winner key: the smallest canonical key among the offers. -/
def minKey {α : Type*} (key : α → ℕ) (offers : List α) : WithTop ℕ :=
  offers.foldl (fun m a => min m (key a : WithTop ℕ)) ⊤

end FloodLeanFluvialPluvial.PriorityFrontOrderInvariance
