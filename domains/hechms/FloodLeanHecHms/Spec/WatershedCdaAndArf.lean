module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Spec `WatershedCdaAndArf` (L1)

A rooted watershed has one downstream successor per non-outlet node. The outlet is fixed
by the successor function only as a sentinel. Actual edges lower an acyclicity rank.
A general ranked DAG can have diversions. Its naive recursive sum counts paths.

For a sorted, nonempty DAR curve the first supplied knot is indexed by 1. Index 0 is
the added (0, 1) anchor. A sum of clipped ramps expresses the exact piecewise-linear
lookup and both constant tails.

## Abstraction & Placeholder Ledger

| Item | Kind | Source pointer | Standalone L1 boundary probe (compiled-engine L2 pending) |
| :--- | :--- | :--- | :--- |
| Supplied topology and incremental areas in consistent units, with self-parent as an outlet sentinel | abstract-input | T-HMS-08, `HmsArf.compute_kcda_cdas` | `probe_wa_tree` |
| Diversions and deduplication at reconvergence, without modeling flow fractions | skipped-branch | T-HMS-08 diamond control, `HmsArf.compute_kcda_cdas` | `probe_wa_diamond` |
| One already selected, strictly sorted positive-area DAR curve with positive antitone factors | abstract-input | `HmsArf.lookup_arf_from_dar` duration selection and sorting | `probe_wa_arf_segments` |
| Empty tables, existing zero knots, duplicate knots and out-of-range factors are outside the admitted curve | skipped-branch | `HmsArf.lookup_arf_from_dar` normalization and clip | `probe_wa_arf_domain` |
| Legacy first-knot branch, zero-area anchor, and constant right tail | startup-override | F-03 and `HmsArf.lookup_arf_from_dar` in #65 | `probe_wa_arf_transition` |
-/

@[expose] public section

noncomputable section

namespace FloodLeanHecHms.WatershedCdaAndArf

open Function

structure Network (ι : Type*) where
  downstream : ι → ι
  rank : ι → ℕ
  outlet : ι

structure RootedTree {ι : Type*} (T : Network ι) : Prop where
  outlet_fixed : T.downstream T.outlet = T.outlet
  rank_decreases : ∀ v, v ≠ T.outlet → T.rank (T.downstream v) < T.rank v

structure NonnegativeArea {ι : Type*} (a : ι → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ a v

structure PositiveArea {ι : Type*} (a : ι → ℝ) : Prop where
  pos : ∀ v, 0 < a v

def Reaches {ι : Type*} (T : Network ι) (u v : ι) : Prop :=
  ∃ n : ℕ, T.downstream^[n] u = v

def children {ι : Type*} [Fintype ι] (T : Network ι) (v : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun u => T.downstream u = v ∧ u ≠ T.outlet

def subtree {ι : Type*} [Fintype ι] (T : Network ι) (v : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun u => Reaches T u v

structure RankedDag (ι : Type*) where
  incoming : ι → Finset ι
  rank : ι → ℕ
  upstream_lt : ∀ v u, u ∈ incoming v → rank u < rank v

def naiveCda {ι : Type*} (G : RankedDag ι) (a : ι → ℝ) (v : ι) : ℝ :=
  a v + ∑ u ∈ (G.incoming v).attach, naiveCda G a u.val
termination_by G.rank v
decreasing_by exact G.upstream_lt v u.val u.property

def treeDag {ι : Type*} [Fintype ι] (T : Network ι) (h : RootedTree T) : RankedDag ι where
  incoming := children T
  rank := fun v => (Finset.univ.sup T.rank) - T.rank v
  upstream_lt := by
    intro v u hu
    classical
    have hc : T.downstream u = v ∧ u ≠ T.outlet := (Finset.mem_filter.mp hu).2
    have huv : T.rank v < T.rank u := by simpa only [hc.1] using h.rank_decreases u hc.2
    have hmax : T.rank u ≤ Finset.univ.sup T.rank := Finset.le_sup (Finset.mem_univ u)
    omega

def cda {ι : Type*} [Fintype ι] (T : Network ι) (h : RootedTree T) (a : ι → ℝ) (v : ι) : ℝ :=
  naiveCda (treeDag T h) a v

/-- Source 0 drains to both branches 1 and 2, which rejoin at outlet 3. -/
def diamondIncoming (v : Fin 4) : Finset (Fin 4) :=
  if v = 0 then ∅ else if v = 3 then {1, 2} else {0}

def diamondDag : RankedDag (Fin 4) where
  incoming := diamondIncoming
  rank := Fin.val
  upstream_lt := by decide

/-- There are m segments after prepending the anchor, with m ≥ 1. -/
structure OrderedDar (m : ℕ) (d f : ℕ → ℝ) : Prop where
  has_knot : 0 < m
  anchor_area : d 0 = 0
  anchor_factor : f 0 = 1
  ordered_areas : StrictMonoOn d (Set.Iic m)
  ordered_factors : AntitoneOn f (Set.Iic m)
  tail_pos : 0 < f m

def ramp (left right x : ℝ) : ℝ := min 1 (max 0 ((x - left) / (right - left)))

def arfLookup (m : ℕ) (d f : ℕ → ℝ) (x : ℝ) : ℝ :=
  f 0 - ∑ i ∈ Finset.range m, (f i - f (i + 1)) * ramp (d i) (d (i + 1)) x

/-- The F-03 legacy jump with the supplied knot value on the right branch. -/
def legacyLookup (m : ℕ) (d f : ℕ → ℝ) (x : ℝ) : ℝ :=
  if x < d 1 then 1 else arfLookup m d f x

end FloodLeanHecHms.WatershedCdaAndArf
