module

public import FloodLeanBenchmark1d2d.Spec.A1F04x_Swashes

/-! A1F-040..043 challenge `Swashes`: frozen statements. Trusted; provers never edit this
file. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Swashes

/-- W1 [H] The critical depth exists and is unique. -/
theorem critical_exists_unique (p : FlowParams) (hp : p.Valid) : ∃! hc, p.IsCritical hc := sorry

/-- W2 [H] Minimum head: `E(h) ≥ 3 hc / 2` for every `h > 0`, with equality only at `hc`. -/
theorem head_min (p : FlowParams) (hp : p.Valid) {hc : ℝ} (hc' : p.IsCritical hc)
    {h : ℝ} (hh : 0 < h) :
    3 * hc / 2 ≤ headFn p.g p.q h ∧ (headFn p.g p.q h = 3 * hc / 2 ↔ h = hc) := sorry

/-- W3 [H] The head falls on the supercritical branch `(0, hc]`. -/
theorem head_strictAntiOn_super (p : FlowParams) (hp : p.Valid) {hc : ℝ}
    (hc' : p.IsCritical hc) : StrictAntiOn (headFn p.g p.q) (Set.Ioc 0 hc) := sorry

/-- W4 [H] The head rises on the subcritical branch `[hc, ∞)`. -/
theorem head_strictMonoOn_sub (p : FlowParams) (hp : p.Valid) {hc : ℝ}
    (hc' : p.IsCritical hc) : StrictMonoOn (headFn p.g p.q) (Set.Ici hc) := sorry

/-- W5 [H] Above the minimum, a head `H > 3 hc / 2` has exactly one subcritical depth
(`> hc`) and exactly one supercritical depth (`< hc`), so the two `brentq` brackets in
`swashes.py` each hold one root. -/
theorem two_branches (p : FlowParams) (hp : p.Valid) {hc : ℝ} (hc' : p.IsCritical hc)
    {H : ℝ} (hH : 3 * hc / 2 < H) :
    (∃! h, hc < h ∧ headFn p.g p.q h = H) ∧ (∃! h, 0 < h ∧ h < hc ∧ headFn p.g p.q h = H) :=
  sorry

/-- W6 [H] Below the minimum, no depth carries the flow. -/
theorem no_depth_below_min (p : FlowParams) (hp : p.Valid) {hc : ℝ} (hc' : p.IsCritical hc)
    {H : ℝ} (hH : H < 3 * hc / 2) {h : ℝ} (hh : 0 < h) : headFn p.g p.q h ≠ H := sorry

/-- W7 A1F-040 stays subcritical everywhere: at every `x` the head left above the bed exceeds
the minimum, so a subcritical depth exists at every point. -/
theorem a1f040_subcritical_throughout :
    a1f040.Valid ∧ ∀ hc, a1f040.IsCritical hc → ∀ x : ℝ,
      3 * hc / 2 < headFn a1f040.g a1f040.q 2 - bump x := sorry

/-- W8 A1F-040 crest depth: the subcritical depth over the crest (`x = 10`) lies in
`(1.707, 1.708)` m. That is the depth; the surface is 0.2 m higher. -/
theorem a1f040_crest_depth :
    ∀ hc, a1f040.IsCritical hc → ∀ h, hc < h →
      headFn a1f040.g a1f040.q h + bump 10 = headFn a1f040.g a1f040.q 2 →
        1707 / 1000 < h ∧ h < 1708 / 1000 := sorry

/-- W9 A1F-041 is critical at the crest: with head `3 hc / 2 + 0.2`, the only positive depth
over `x = 10` is `hc`. -/
theorem a1f041_critical_at_crest :
    a1f041.Valid ∧ ∀ hc, a1f041.IsCritical hc → ∀ h, 0 < h →
      (headFn a1f041.g a1f041.q h + bump 10 = 3 * hc / 2 + 1 / 5 ↔ h = hc) := sorry

/-- W10 A1F-043 shoreline: at still-water level 0.1 m the bump stands out of the water exactly
on `(10 - sqrt 2, 10 + sqrt 2)`. -/
theorem lake_shoreline (x : ℝ) :
    1 / 10 < bump x ↔ 10 - Real.sqrt 2 < x ∧ x < 10 + Real.sqrt 2 := sorry

end FloodLeanBenchmark1d2d.Swashes
