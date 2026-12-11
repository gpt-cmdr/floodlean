module

public import FloodLeanHecHms.Spec.WatershedCdaAndArf
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

/-!
Proof plan — L1 WA.1–WA.17
Strategy: use the decreasing downstream rank to disjointly partition each subtree, then recurse.
Express the DAR curve as a telescoping sum of continuous monotone ramps with non-negative drops.
Lemmas: WA.1–WA.17 (proved); subtree and ramp identities (proved).
first_unjustified_step: parity with compiled topology handling, area units and ARF interpolation is pending.
Paired magnitude probes: `probe_wa_tree`, `probe_wa_diamond`, `probe_wa_arf_segments`,
`probe_wa_arf_domain`, `probe_wa_arf_transition`.
-/

@[expose] public section

namespace FloodLeanHecHms.WatershedCdaAndArf

open Function

variable {ι : Type*} {T : Network ι}

private theorem parent_rank_le (h : RootedTree T) (u : ι) :
    T.rank (T.downstream u) ≤ T.rank u := by
  by_cases hu : u = T.outlet
  · simp [hu, h.outlet_fixed]
  · exact (h.rank_decreases u hu).le

private theorem iterate_rank_le (h : RootedTree T) (u : ι) (n : ℕ) :
    T.rank (T.downstream^[n] u) ≤ T.rank u := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (parent_rank_le h _).trans ih

/-- WA.1 The outlet is the unique fixed point of the downstream map. -/
theorem outlet_unique (h : RootedTree T) (u : ι) :
    T.downstream u = u ↔ u = T.outlet := by
  refine ⟨fun he => by_contra fun hu => ?_, fun hu => hu ▸ h.outlet_fixed⟩
  simpa [he] using h.rank_decreases u hu

/-- WA.2 Every node reaches the unique outlet. -/
theorem reaches_outlet (h : RootedTree T) (u : ι) : Reaches T u T.outlet := by
  by_cases hu : u = T.outlet
  · exact ⟨0, hu⟩
  · obtain ⟨n, hn⟩ := reaches_outlet h (T.downstream u)
    exact ⟨n + 1, by rwa [iterate_succ_apply]⟩
termination_by T.rank u
decreasing_by exact h.rank_decreases u hu

/-- WA.3 The naive DAG recurrence sums over all immediate upstream nodes. -/
theorem naive_cda_eq (G : RankedDag ι) (a : ι → ℝ) (v : ι) :
    naiveCda G a v = a v + ∑ u ∈ G.incoming v, naiveCda G a u := by
  conv_lhs => rw [naiveCda]
  rw [Finset.sum_attach]

variable [Fintype ι]

private theorem mem_children {u v : ι} :
    u ∈ children T v ↔ T.downstream u = v ∧ u ≠ T.outlet := by
  simp [children]

private theorem mem_subtree {u v : ι} : u ∈ subtree T v ↔ Reaches T u v := by
  simp [subtree]

private theorem child_reaches_parent {u v w : ι} (hn : Reaches T w u)
    (hc : u ∈ children T v) : Reaches T w v := by
  obtain ⟨n, hn⟩ := hn
  exact ⟨n + 1, by rw [iterate_succ_apply', hn, (mem_children.mp hc).1]⟩

private theorem upstream_rank_lt (h : RootedTree T) {w u v : ι}
    (hw : Reaches T w u) (hc : u ∈ children T v) : T.rank v < T.rank w := by
  obtain ⟨n, hn⟩ := hw
  rw [← (mem_children.mp hc).1]
  exact (h.rank_decreases u (mem_children.mp hc).2).trans_le (hn ▸ iterate_rank_le h w n)

private theorem reaches_split (h : RootedTree T) {w v : ι} (hn : Reaches T w v) :
    w = v ∨ ∃ u ∈ children T v, Reaches T w u := by
  obtain ⟨n, hn⟩ := hn
  induction n with
  | zero => exact Or.inl hn
  | succ n ih =>
    rw [iterate_succ_apply'] at hn
    by_cases he : T.downstream^[n] w = v
    · exact ih he
    · refine Or.inr ⟨_, mem_children.mpr ⟨hn, fun ho => he ?_⟩, ⟨n, rfl⟩⟩
      rw [ho, ← hn, ho, h.outlet_fixed]

private theorem child_subtrees_disjoint (h : RootedTree T) (v : ι) :
    (children T v : Set ι).PairwiseDisjoint (subtree T) := by
  intro a ha b hb hab
  have no_positive {p q : ι} (hp : p ∈ children T v) (hq : q ∈ children T v)
      {n : ℕ} (he : T.downstream^[n + 1] p = q) : False := by
    rw [iterate_succ_apply, (mem_children.mp hp).1] at he
    exact (upstream_rank_lt h ⟨0, rfl⟩ hq).not_ge (he ▸ iterate_rank_le h v n)
  have eq_of_length_le {p q w : ι} (hp : p ∈ children T v) (hq : q ∈ children T v)
      {m n : ℕ} (hm : T.downstream^[m] w = p) (hn : T.downstream^[n] w = q)
      (hle : m ≤ n) : p = q := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, add_comm m, iterate_add_apply, hm] at hn
    cases k with
    | zero => exact hn
    | succ k => exact (no_positive hp hq hn).elim
  refine Finset.disjoint_left.mpr fun w hwa hwb => hab ?_
  obtain ⟨m, hm⟩ := mem_subtree.mp hwa
  obtain ⟨n, hn⟩ := mem_subtree.mp hwb
  exact (le_total m n).elim (eq_of_length_le ha hb hm hn) (fun he =>
    (eq_of_length_le hb ha hn hm he).symm)

private theorem subtree_partition [DecidableEq ι] (h : RootedTree T) (v : ι) :
    subtree T v = insert v ((children T v).biUnion (subtree T)) := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_biUnion, mem_subtree]
  exact ⟨reaches_split h, fun he => he.elim (fun hw => ⟨0, hw⟩)
    (fun ⟨_, hc, hw⟩ => child_reaches_parent hw hc)⟩

private theorem sum_subtree (h : RootedTree T) (a : ι → ℝ) (v : ι) :
    ∑ w ∈ subtree T v, a w = a v + ∑ u ∈ children T v, ∑ w ∈ subtree T u, a w := by
  classical
  have hv : v ∉ (children T v).biUnion (subtree T) := by
    intro hv
    obtain ⟨u, hc, hw⟩ := Finset.mem_biUnion.mp hv
    exact (Nat.lt_irrefl _) (upstream_rank_lt h (mem_subtree.mp hw) hc)
  rw [subtree_partition h, Finset.sum_insert hv, Finset.sum_biUnion (child_subtrees_disjoint h v)]

/-- WA.4 On a rooted tree the recursive CDA counts every subtree node exactly once. -/
theorem cda_subtree (h : RootedTree T) (a : ι → ℝ) (v : ι) :
    cda T h a v = ∑ w ∈ subtree T v, a w := by
  rw [cda, naive_cda_eq, sum_subtree h]
  apply congrArg (a v + ·)
  exact Finset.sum_congr rfl fun u hu =>
    cda_subtree h a u
termination_by (treeDag T h).rank v
decreasing_by exact (treeDag T h).upstream_lt v u hu

/-- WA.5 CDA is non-negative for non-negative incremental areas. -/
theorem cda_nonneg (h : RootedTree T) {a : ι → ℝ} (ha : NonnegativeArea a) (v : ι) :
    0 ≤ cda T h a v := by
  rw [cda_subtree h]
  exact Finset.sum_nonneg fun u _ => ha.nonneg u

/-- WA.6 CDA strictly increases across each edge with positive incremental areas. -/
theorem cda_strict_edge (h : RootedTree T) {a : ι → ℝ} (ha : PositiveArea a) {u v : ι}
    (hu : u ∈ children T v) : cda T h a u < cda T h a v := by
  change naiveCda _ _ _ < naiveCda _ _ _
  rw [naive_cda_eq (treeDag T h) a v]
  have hsum : cda T h a u ≤ ∑ w ∈ children T v, cda T h a w :=
    Finset.single_le_sum (fun w _ => cda_nonneg h ⟨fun w => (ha.pos w).le⟩ w) hu
  change cda T h a u < a v + ∑ w ∈ children T v, cda T h a w
  linarith [ha.pos v]

/-- WA.7 The unique outlet receives the total basin area. -/
theorem outlet_total (h : RootedTree T) (a : ι → ℝ) :
    cda T h a T.outlet = ∑ u, a u := by
  rw [cda_subtree h]
  congr 1
  ext u
  simp [mem_subtree, reaches_outlet h u]

/-- WA.8 With unit local areas the diamond counts source 0 twice, producing 5 instead of 4. -/
theorem diamond_double_counts :
    naiveCda diamondDag (fun _ => 1) 3 = 5 ∧ (∑ _ : Fin 4, (1 : ℝ)) = 4 ∧
      (∑ _ : Fin 4, (1 : ℝ)) < naiveCda diamondDag (fun _ => 1) 3 := by
  have h0 : naiveCda diamondDag (fun _ => 1) 0 = 1 := by
    rw [naive_cda_eq, show diamondDag.incoming 0 = ∅ by decide, Finset.sum_empty, add_zero]
  have h1 : naiveCda diamondDag (fun _ => 1) 1 = 2 := by
    rw [naive_cda_eq, show diamondDag.incoming 1 = {0} by decide, Finset.sum_singleton, h0]
    norm_num
  have h2 : naiveCda diamondDag (fun _ => 1) 2 = 2 := by
    rw [naive_cda_eq, show diamondDag.incoming 2 = {0} by decide, Finset.sum_singleton, h0]
    norm_num
  have h3 : naiveCda diamondDag (fun _ => 1) 3 = 5 := by
    rw [naive_cda_eq, show diamondDag.incoming 3 = {1, 2} by decide,
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))), Finset.sum_singleton, h1, h2]
    norm_num
  norm_num [h3]

variable {m : ℕ} {d f : ℕ → ℝ}

private theorem knot_lt (h : OrderedDar m d f) {i : ℕ} (hi : i < m) :
    d i < d (i + 1) := h.ordered_areas hi.le (Nat.succ_le_of_lt hi) (Nat.lt_succ_self _)

private theorem drop_nonneg (h : OrderedDar m d f) {i : ℕ} (hi : i < m) :
    0 ≤ f i - f (i + 1) :=
  sub_nonneg.mpr (h.ordered_factors hi.le (Nat.succ_le_of_lt hi) (Nat.le_succ _))

private theorem ramp_zero {l r x : ℝ} (hlr : l < r) (hx : x ≤ l) : ramp l r x = 0 := by
  simp [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hlr).le)]

private theorem ramp_one {l r x : ℝ} (hlr : l < r) (hx : r ≤ x) : ramp l r x = 1 := by
  have hdiv : 1 ≤ (x - l) / (r - l) := (le_div_iff₀ (sub_pos.mpr hlr)).mpr (by linarith)
  exact min_eq_left (hdiv.trans (le_max_right _ _))

private theorem ramp_middle {l r x : ℝ} (hlr : l < r) (hl : l ≤ x) (hr : x ≤ r) :
    ramp l r x = (x - l) / (r - l) := by
  have h0 : 0 ≤ (x - l) / (r - l) := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hlr).le
  have h1 : (x - l) / (r - l) ≤ 1 := (div_le_iff₀ (sub_pos.mpr hlr)).mpr (by linarith)
  simp [ramp, max_eq_right h0, min_eq_right h1]

private theorem knot_le (h : OrderedDar m d f) {i j : ℕ} (hj : j ≤ m) (hij : i ≤ j) :
    d i ≤ d j := h.ordered_areas.monotoneOn (hij.trans hj) hj hij

private theorem sum_drops (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (f i - f (i + 1)) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- WA.9 Between consecutive knots the lookup is the exact affine interpolant. -/
theorem arf_segment (h : OrderedDar m d f) {i : ℕ} (hi : i < m) {x : ℝ}
    (hl : d i ≤ x) (hr : x ≤ d (i + 1)) :
    arfLookup m d f x = f i - (f i - f (i + 1)) * ((x - d i) / (d (i + 1) - d i)) := by
  have trim : (∑ j ∈ Finset.range (i + 1), (f j - f (j + 1)) * ramp (d j) (d (j + 1)) x) =
      ∑ j ∈ Finset.range m, (f j - f (j + 1)) * ramp (d j) (d (j + 1)) x := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_of_lt hi))
    intro j hj hji
    have hij : i + 1 ≤ j := Nat.le_of_not_gt fun hj' => hji (Finset.mem_range.mpr hj')
    rw [ramp_zero (knot_lt h (Finset.mem_range.mp hj))
      (hr.trans (knot_le h (Finset.mem_range.mp hj).le hij)), mul_zero]
  have hprefix : (∑ j ∈ Finset.range i, (f j - f (j + 1)) * ramp (d j) (d (j + 1)) x) =
      ∑ j ∈ Finset.range i, (f j - f (j + 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji := Finset.mem_range.mp hj
    rw [ramp_one (knot_lt h (hji.trans hi)) ((knot_le h hi.le (Nat.succ_le_of_lt hji)).trans hl), mul_one]
  rw [arfLookup, ← trim, Finset.sum_range_succ, hprefix, sum_drops,
    ramp_middle (knot_lt h hi) hl hr]
  ring

/-- WA.10 At or below zero the anchored curve returns one. -/
theorem arf_at_or_below_zero (h : OrderedDar m d f) {x : ℝ} (hx : x ≤ 0) :
    arfLookup m d f x = 1 := by
  have hz : ∀ i ∈ Finset.range m, (f i - f (i + 1)) * ramp (d i) (d (i + 1)) x = 0 := by
    intro i hi
    have hlt := Finset.mem_range.mp hi
    rw [ramp_zero (knot_lt h hlt) (hx.trans (h.anchor_area ▸ knot_le h hlt.le (Nat.zero_le i))), mul_zero]
  rw [arfLookup, Finset.sum_eq_zero hz, sub_zero, h.anchor_factor]

/-- WA.11 At or beyond the last supplied knot the lookup returns the last factor. -/
theorem arf_at_or_beyond_tail (h : OrderedDar m d f) {x : ℝ} (hx : d m ≤ x) :
    arfLookup m d f x = f m := by
  have he : (∑ i ∈ Finset.range m, (f i - f (i + 1)) * ramp (d i) (d (i + 1)) x) =
      ∑ i ∈ Finset.range m, (f i - f (i + 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp hi
    rw [ramp_one (knot_lt h hlt) ((knot_le h le_rfl (Nat.succ_le_of_lt hlt)).trans hx), mul_one]
  rw [arfLookup, he, sum_drops]
  ring

/-- WA.12 The lookup returns the supplied factor at every knot, including the anchor. -/
theorem arf_at_knot (h : OrderedDar m d f) {i : ℕ} (hi : i ≤ m) :
    arfLookup m d f (d i) = f i := by
  rcases hi.lt_or_eq with hlt | rfl
  · rw [arf_segment h hlt le_rfl (knot_lt h hlt).le, sub_self, zero_div, mul_zero, sub_zero]
  · exact arf_at_or_beyond_tail h le_rfl

/-- WA.13 Anchored interpolation is continuous everywhere, including the first supplied knot. -/
theorem arf_continuous (m : ℕ) (d f : ℕ → ℝ) : Continuous (arfLookup m d f) := by
  unfold arfLookup ramp
  fun_prop

/-- WA.14 The anchored lookup is antitone on the entire real line. -/
theorem arf_antitone (h : OrderedDar m d f) : Antitone (arfLookup m d f) := by
  intro x y hxy
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i hi
  have hlt := Finset.mem_range.mp hi
  apply mul_le_mul_of_nonneg_left _ (drop_nonneg h hlt)
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (sub_pos.mpr (knot_lt h hlt)).le))

/-- WA.15 The last factor and one bound the anchored lookup. -/
theorem arf_bounds (h : OrderedDar m d f) (x : ℝ) :
    f m ≤ arfLookup m d f x ∧ arfLookup m d f x ≤ 1 := by
  constructor
  · rcases le_total x (d m) with hx | hx
    · exact (arf_at_or_beyond_tail h le_rfl).symm.le.trans (arf_antitone h hx)
    · exact (arf_at_or_beyond_tail h hx).symm.le
  · rcases le_total 0 x with hx | hx
    · exact (arf_antitone h hx).trans (arf_at_or_below_zero h le_rfl).le
    · exact (arf_at_or_below_zero h hx).le

/-- WA.16 The legacy left branch has positive jump and fails continuity at the first knot. -/
theorem legacy_jump (h : OrderedDar m d f) (hgap : f 1 < 1) :
    0 < 1 - f 1 ∧ ¬ ContinuousAt (legacyLookup m d f) (d 1) := by
  refine ⟨sub_pos.mpr hgap, fun hc => ?_⟩
  have hfirst : legacyLookup m d f (d 1) = f 1 := by
    simp [legacyLookup, arf_at_knot h h.has_knot]
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc (1 - f 1) (sub_pos.mpr hgap)
  have hleft : d 1 - δ / 2 < d 1 := by linarith
  have hd : dist (d 1 - δ / 2) (d 1) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hleft)]
    linarith
  have hd' := hclose hd
  have hvalue : legacyLookup m d f (d 1 - δ / 2) = 1 := by simp [legacyLookup, hleft]
  rw [hvalue, hfirst, Real.dist_eq, abs_of_pos (sub_pos.mpr hgap)] at hd'
  exact (lt_irrefl _) hd'

/-- WA.17 The first supplied knot is positive, continuous, and has its supplied factor. -/
theorem arf_first_knot (h : OrderedDar m d f) :
    0 < d 1 ∧ ContinuousAt (arfLookup m d f) (d 1) ∧ arfLookup m d f (d 1) = f 1 := by
  have hd := knot_lt h (i := 0) h.has_knot
  rw [h.anchor_area] at hd
  exact ⟨hd, (arf_continuous m d f).continuousAt, arf_at_knot h h.has_knot⟩

end FloodLeanHecHms.WatershedCdaAndArf
