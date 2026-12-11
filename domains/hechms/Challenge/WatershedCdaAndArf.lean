module

public import FloodLeanHecHms.Spec.WatershedCdaAndArf

/-! Frozen L1 statements for `WatershedCdaAndArf`.
Each intentional challenge hole has a corresponding theorem in the Solution library. -/

set_option warn.sorry false

@[expose] public section

namespace FloodLeanHecHms.WatershedCdaAndArf

variable {ι : Type*} {T : Network ι}

/-- WA.1 The outlet is the unique fixed point of the downstream map. -/
theorem outlet_unique (h : RootedTree T) (u : ι) :
    T.downstream u = u ↔ u = T.outlet := sorry

/-- WA.2 Every node reaches the unique outlet. -/
theorem reaches_outlet (h : RootedTree T) (u : ι) : Reaches T u T.outlet := sorry

/-- WA.3 The naive DAG recurrence sums over all immediate upstream nodes. -/
theorem naive_cda_eq (G : RankedDag ι) (a : ι → ℝ) (v : ι) :
    naiveCda G a v = a v + ∑ u ∈ G.incoming v, naiveCda G a u := sorry

variable [Fintype ι]

/-- WA.4 On a rooted tree the recursive CDA counts every subtree node exactly once. -/
theorem cda_subtree (h : RootedTree T) (a : ι → ℝ) (v : ι) :
    cda T h a v = ∑ w ∈ subtree T v, a w := sorry

/-- WA.5 CDA is non-negative for non-negative incremental areas. -/
theorem cda_nonneg (h : RootedTree T) {a : ι → ℝ} (ha : NonnegativeArea a) (v : ι) :
    0 ≤ cda T h a v := sorry

/-- WA.6 CDA strictly increases across each edge with positive incremental areas. -/
theorem cda_strict_edge (h : RootedTree T) {a : ι → ℝ} (ha : PositiveArea a) {u v : ι}
    (hu : u ∈ children T v) : cda T h a u < cda T h a v := sorry

/-- WA.7 The unique outlet receives the total basin area. -/
theorem outlet_total (h : RootedTree T) (a : ι → ℝ) :
    cda T h a T.outlet = ∑ u, a u := sorry

/-- WA.8 With unit local areas the diamond counts source 0 twice, producing 5 instead of 4. -/
theorem diamond_double_counts :
    naiveCda diamondDag (fun _ => 1) 3 = 5 ∧ (∑ _ : Fin 4, (1 : ℝ)) = 4 ∧
      (∑ _ : Fin 4, (1 : ℝ)) < naiveCda diamondDag (fun _ => 1) 3 := sorry

variable {m : ℕ} {d f : ℕ → ℝ}

/-- WA.9 Between consecutive knots the lookup is the exact affine interpolant. -/
theorem arf_segment (h : OrderedDar m d f) {i : ℕ} (hi : i < m) {x : ℝ}
    (hl : d i ≤ x) (hr : x ≤ d (i + 1)) :
    arfLookup m d f x = f i - (f i - f (i + 1)) * ((x - d i) / (d (i + 1) - d i)) := sorry

/-- WA.10 At or below zero the anchored curve returns one. -/
theorem arf_at_or_below_zero (h : OrderedDar m d f) {x : ℝ} (hx : x ≤ 0) :
    arfLookup m d f x = 1 := sorry

/-- WA.11 At or beyond the last supplied knot the lookup returns the last factor. -/
theorem arf_at_or_beyond_tail (h : OrderedDar m d f) {x : ℝ} (hx : d m ≤ x) :
    arfLookup m d f x = f m := sorry

/-- WA.12 The lookup returns the supplied factor at every knot, including the anchor. -/
theorem arf_at_knot (h : OrderedDar m d f) {i : ℕ} (hi : i ≤ m) :
    arfLookup m d f (d i) = f i := sorry

/-- WA.13 Anchored interpolation is continuous everywhere, including the first supplied knot. -/
theorem arf_continuous (m : ℕ) (d f : ℕ → ℝ) : Continuous (arfLookup m d f) := sorry

/-- WA.14 The anchored lookup is antitone on the entire real line. -/
theorem arf_antitone (h : OrderedDar m d f) : Antitone (arfLookup m d f) := sorry

/-- WA.15 The last factor and one bound the anchored lookup. -/
theorem arf_bounds (h : OrderedDar m d f) (x : ℝ) :
    f m ≤ arfLookup m d f x ∧ arfLookup m d f x ≤ 1 := sorry

/-- WA.16 The legacy left branch has positive jump and fails continuity at the first knot. -/
theorem legacy_jump (h : OrderedDar m d f) (hgap : f 1 < 1) :
    0 < 1 - f 1 ∧ ¬ ContinuousAt (legacyLookup m d f) (d 1) := sorry

/-- WA.17 The first supplied knot is positive, continuous, and has its supplied factor. -/
theorem arf_first_knot (h : OrderedDar m d f) :
    0 < d 1 ∧ ContinuousAt (arfLookup m d f) (d 1) ∧ arfLookup m d f (d 1) = f 1 := sorry

end FloodLeanHecHms.WatershedCdaAndArf
