module

public import FloodLeanSubgridHtabBias.Spec.Table
public import FloodLeanSubgridHtabBias.Spec.Filter

/-!
Proof plan — shared `tabV` lemmas (D05-T3, T4, T5, T6 support)
Strategy: unfold the structurally recursive `tabV` one segment at a time (`tabV_cons_cons_*`),
decompose the indexed chord-slope hypotheses along `(a, Va) :: (b, Vb) :: rest`, and prove by
induction on the knot list (a) chord dominance of a convex `V` on `(first, last]`, (b) the
`sa`-Lipschitz-from-below bound `tabV v - tabV u ≤ sa (v - u)` (needs `Va = 0` for continuity at
the first knot) and (c) the two-sided `M`-Lipschitz bound up to the last knot.
Lemmas: `convex_le_chord` (proved) · `tabV_ge_aux` (proved) · `tabV_up_aux` (proved) ·
  `tabV_abs_aux` (proved) · `tabV_up` (proved) · `tabV_abs_lip` (proved)
Paired model-level (L1) probes: `probe_chord_dominance_sweep`, `probe_knot_continuity`
first_unjustified_step: `tabV`'s `x ≤ b` branch selects the segment containing `x`; with strictly
increasing `z` this is the unique containing segment (each `tabV_cons_cons_*` lemma is that fact),
and the `x ≤ a ↦ 0` clause is only continuous with the chord when the first value is `0`.
-/

@[expose] public section

noncomputable section

open Set

namespace FloodLeanSubgridHtabBias

theorem tabV_single_le {a Va sa x : ℝ} (h : x ≤ a) : tabV [(a, Va)] sa x = 0 := by
  simp [tabV, h]

theorem tabV_single_gt {a Va sa x : ℝ} (h : a < x) : tabV [(a, Va)] sa x = Va + sa * (x - a) := by
  simp [tabV, not_le.2 h]

theorem tabV_cons_cons_le {a Va b Vb sa x : ℝ} {rest : List (ℝ × ℝ)} (h : x ≤ a) :
    tabV ((a, Va) :: (b, Vb) :: rest) sa x = 0 := by
  simp [tabV, h]

theorem tabV_cons_cons_mid {a Va b Vb sa x : ℝ} {rest : List (ℝ × ℝ)} (h1 : a < x) (h2 : x ≤ b) :
    tabV ((a, Va) :: (b, Vb) :: rest) sa x = chord a Va b Vb x := by
  simp [tabV, not_le.2 h1, h2]

theorem tabV_cons_cons_gt {a Va b Vb sa x : ℝ} {rest : List (ℝ × ℝ)} (h1 : a < x) (h2 : b < x) :
    tabV ((a, Va) :: (b, Vb) :: rest) sa x = tabV ((b, Vb) :: rest) sa x := by
  simp [tabV, not_le.2 h1, not_le.2 h2]

theorem onCurve_cons_cons {V : ℝ → ℝ} {p q : ℝ × ℝ} {r : List (ℝ × ℝ)}
    (h : OnCurve V (p :: q :: r)) :
    p.1 < q.1 ∧ p.2 = V p.1 ∧ q.2 = V q.1 ∧ OnCurve V (q :: r) := by
  obtain ⟨hp, hv⟩ := h
  have hp' := List.pairwise_cons.1 hp
  refine ⟨hp'.1 q (by simp), hv p (by simp), hv q (by simp), hp'.2, fun x hx => hv x ?_⟩
  simp [hx]

theorem chordSlopesLe_cons_cons {a Va b Vb sa : ℝ} {rest : List (ℝ × ℝ)} :
    ChordSlopesLe ((a, Va) :: (b, Vb) :: rest) sa ↔
      (Vb - Va) / (b - a) ≤ sa ∧ ChordSlopesLe ((b, Vb) :: rest) sa := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    exact h (i + 1) (by simpa using hi)
  · rintro ⟨h0, h1⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ j => exact h1 j (by simpa using hi)

theorem chordSlopesAbsLe_cons_cons {a Va b Vb M : ℝ} {rest : List (ℝ × ℝ)} :
    ChordSlopesAbsLe ((a, Va) :: (b, Vb) :: rest) M ↔
      |(Vb - Va) / (b - a)| ≤ M ∧ ChordSlopesAbsLe ((b, Vb) :: rest) M := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    exact h (i + 1) (by simpa using hi)
  · rintro ⟨h0, h1⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ j => exact h1 j (by simpa using hi)

/-- A convex function on `[a, b]` lies below its chord. -/
theorem convex_le_chord {V : ℝ → ℝ} {a b x : ℝ} (hconv : ConvexOn ℝ (Icc a b) V) (hab : a < b)
    (hx : x ∈ Icc a b) : V x ≤ chord a (V a) b (V b) x := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hne : b - a ≠ 0 := hba.ne'
  have h := hconv.2 (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩) (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
    (show 0 ≤ (b - x) / (b - a) from div_nonneg (by linarith [hx.2]) hba.le)
    (show 0 ≤ (x - a) / (b - a) from div_nonneg (by linarith [hx.1]) hba.le)
    (by rw [← add_div, div_eq_one_iff_eq hne]; ring)
  simp only [smul_eq_mul] at h
  have hxe : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by field_simp; ring
  rw [hxe] at h
  have : chord a (V a) b (V b) x = (b - x) / (b - a) * V a + (x - a) / (b - a) * V b := by
    unfold chord; field_simp; ring
  rw [this]; exact h

theorem exists_mem_tail_of_gt {a Va b Vb x : ℝ} {rest : List (ℝ × ℝ)} (hab : a < b) (hbx : b < x)
    (h : ∃ q ∈ (a, Va) :: (b, Vb) :: rest, x ≤ q.1) : ∃ q ∈ (b, Vb) :: rest, x ≤ q.1 := by
  obtain ⟨q, hq, hxq⟩ := h
  rcases List.mem_cons.1 hq with rfl | hq'
  · exact absurd hxq (by simp; linarith)
  · exact ⟨q, hq', hxq⟩

/-- Chord dominance on `(first, last]`, for every strictly increasing knot list on a convex `V`. -/
theorem tabV_ge_aux {V : ℝ → ℝ} (hconv : ConvexOn ℝ univ V) (sa : ℝ) :
    ∀ (rest : List (ℝ × ℝ)) (a Va : ℝ), OnCurve V ((a, Va) :: rest) → ∀ x : ℝ, a < x →
      (∃ q ∈ (a, Va) :: rest, x ≤ q.1) → V x ≤ tabV ((a, Va) :: rest) sa x := by
  intro rest
  induction rest with
  | nil =>
    intro a Va _ x hax ⟨q, hq, hxq⟩
    simp at hq
    subst hq
    exact absurd hxq (by simp; linarith)
  | cons p rest ih =>
    obtain ⟨b, Vb⟩ := p
    intro a Va hon x hax hex
    obtain ⟨hab, hVa, hVb, hon'⟩ := onCurve_cons_cons hon
    simp only at hab hVa hVb
    by_cases hxb : x ≤ b
    · rw [tabV_cons_cons_mid hax hxb, hVa, hVb]
      exact convex_le_chord (hconv.subset (subset_univ _) (convex_Icc a b)) hab ⟨hax.le, hxb⟩
    · rw [not_le] at hxb
      rw [tabV_cons_cons_gt hax hxb]
      exact ih b Vb hon' x hxb (exists_mem_tail_of_gt hab hxb hex)

/-- Upper Lipschitz bound with slope `sa`, valid on the whole real line above the first knot. -/
theorem tabV_up_aux (sa : ℝ) :
    ∀ (rest : List (ℝ × ℝ)) (a Va : ℝ), List.Pairwise (fun p q : ℝ × ℝ => p.1 < q.1) ((a, Va) :: rest) →
      ChordSlopesLe ((a, Va) :: rest) sa →
      (∀ v, a < v → tabV ((a, Va) :: rest) sa v - Va ≤ sa * (v - a)) ∧
      (∀ u v, a < u → u ≤ v →
        tabV ((a, Va) :: rest) sa v - tabV ((a, Va) :: rest) sa u ≤ sa * (v - u)) := by
  intro rest
  induction rest with
  | nil =>
    intro a Va _ _
    refine ⟨fun v hv => ?_, fun u v hu huv => ?_⟩
    · rw [tabV_single_gt hv]; linarith
    · rw [tabV_single_gt hu, tabV_single_gt (lt_of_lt_of_le hu huv)]; linarith
  | cons p rest ih =>
    obtain ⟨b, Vb⟩ := p
    intro a Va hinc hsl
    have hinc' := List.pairwise_cons.1 hinc
    have hab : a < b := hinc'.1 (b, Vb) (by simp)
    obtain ⟨hs, hsl'⟩ := chordSlopesLe_cons_cons.1 hsl
    obtain ⟨ih1, ih2⟩ := ih b Vb hinc'.2 hsl'
    have hba : 0 < b - a := sub_pos.2 hab
    set s := (Vb - Va) / (b - a) with hs_def
    have hVb : Vb - Va = s * (b - a) := by rw [hs_def]; field_simp
    have hsa : s * (b - a) ≤ sa * (b - a) := mul_le_mul_of_nonneg_right hs hba.le
    refine ⟨fun v hv => ?_, fun u v hu huv => ?_⟩
    · by_cases hvb : v ≤ b
      · rw [tabV_cons_cons_mid hv hvb]
        unfold chord
        rw [← hs_def]
        nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hv.le)]
      · rw [not_le] at hvb
        rw [tabV_cons_cons_gt hv hvb]
        have := ih1 v hvb
        linarith
    · have hv : a < v := lt_of_lt_of_le hu huv
      by_cases hvb : v ≤ b
      · rw [tabV_cons_cons_mid hv hvb, tabV_cons_cons_mid hu (huv.trans hvb)]
        unfold chord
        rw [← hs_def]
        nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.2 huv)]
      · rw [not_le] at hvb
        rw [tabV_cons_cons_gt hv hvb]
        by_cases hub : u ≤ b
        · rw [tabV_cons_cons_mid hu hub]
          unfold chord
          rw [← hs_def]
          have := ih1 v hvb
          nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hub)]
        · rw [not_le] at hub
          rw [tabV_cons_cons_gt hu hub]
          exact ih2 u v hub huv

/-- Global upper Lipschitz bound `tabV v - tabV u ≤ sa (v - u)` for `u ≤ v` when the first value
is `0` and every chord slope and `sa` is `≥ 0`-compatible (`0 ≤ sa`). -/
theorem tabV_up {a Va sa : ℝ} {rest : List (ℝ × ℝ)}
    (hinc : List.Pairwise (fun p q : ℝ × ℝ => p.1 < q.1) ((a, Va) :: rest))
    (hsl : ChordSlopesLe ((a, Va) :: rest) sa) (h0 : Va = 0) (hsa : 0 ≤ sa) {u v : ℝ} (huv : u ≤ v) :
    tabV ((a, Va) :: rest) sa v - tabV ((a, Va) :: rest) sa u ≤ sa * (v - u) := by
  obtain ⟨g1, g2⟩ := tabV_up_aux sa rest a Va hinc hsl
  have hz : ∀ x, x ≤ a → tabV ((a, Va) :: rest) sa x = 0 := by
    intro x hx
    cases rest with
    | nil => exact tabV_single_le hx
    | cons p r => obtain ⟨b, Vb⟩ := p; exact tabV_cons_cons_le hx
  by_cases hua : u ≤ a
  · rw [hz u hua]
    by_cases hva : v ≤ a
    · rw [hz v hva]; nlinarith
    · rw [not_le] at hva
      have := g1 v hva
      subst h0
      nlinarith
  · rw [not_le] at hua
    exact g2 u v hua huv

/-- Two-sided Lipschitz bound with constant `M` up to the last knot. -/
theorem tabV_abs_aux (M sa : ℝ) :
    ∀ (rest : List (ℝ × ℝ)) (a Va : ℝ), List.Pairwise (fun p q : ℝ × ℝ => p.1 < q.1) ((a, Va) :: rest) →
      ChordSlopesAbsLe ((a, Va) :: rest) M →
      (∀ v, a < v → (∃ q ∈ (a, Va) :: rest, v ≤ q.1) →
        |tabV ((a, Va) :: rest) sa v - Va| ≤ M * (v - a)) ∧
      (∀ u v, a < u → u ≤ v → (∃ q ∈ (a, Va) :: rest, v ≤ q.1) →
        |tabV ((a, Va) :: rest) sa v - tabV ((a, Va) :: rest) sa u| ≤ M * (v - u)) := by
  intro rest
  induction rest with
  | nil =>
    intro a Va _ _
    refine ⟨fun v hv ⟨q, hq, hvq⟩ => ?_, fun u v hu huv ⟨q, hq, hvq⟩ => ?_⟩
    · simp at hq; subst hq; exact absurd hvq (by simp; linarith)
    · simp at hq; subst hq; exact absurd hvq (by simp; linarith [lt_of_lt_of_le hu huv])
  | cons p rest ih =>
    obtain ⟨b, Vb⟩ := p
    intro a Va hinc hsl
    have hinc' := List.pairwise_cons.1 hinc
    have hab : a < b := hinc'.1 (b, Vb) (by simp)
    obtain ⟨hs, hsl'⟩ := chordSlopesAbsLe_cons_cons.1 hsl
    obtain ⟨ih1, ih2⟩ := ih b Vb hinc'.2 hsl'
    have hba : 0 < b - a := sub_pos.2 hab
    set s := (Vb - Va) / (b - a) with hs_def
    have hVb : Vb - Va = s * (b - a) := by rw [hs_def]; field_simp
    have hM : 0 ≤ M := le_trans (abs_nonneg _) hs
    have hs' := abs_le.1 hs
    refine ⟨fun v hv hex => ?_, fun u v hu huv hex => ?_⟩
    · by_cases hvb : v ≤ b
      · rw [tabV_cons_cons_mid hv hvb]
        unfold chord
        rw [← hs_def]
        have : Va + s * (v - a) - Va = s * (v - a) := by ring
        rw [this, abs_mul, abs_of_nonneg (sub_nonneg.2 hv.le)]
        exact mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hv.le)
      · rw [not_le] at hvb
        rw [tabV_cons_cons_gt hv hvb]
        have h1 := ih1 v hvb (exists_mem_tail_of_gt hab hvb hex)
        have h2 : |Vb - Va| ≤ M * (b - a) := by
          rw [hVb, abs_mul, abs_of_nonneg hba.le]
          exact mul_le_mul_of_nonneg_right hs hba.le
        calc |tabV ((b, Vb) :: _) sa v - Va| = |(tabV ((b, Vb) :: _) sa v - Vb) + (Vb - Va)| := by ring_nf
          _ ≤ |tabV ((b, Vb) :: _) sa v - Vb| + |Vb - Va| := abs_add_le _ _
          _ ≤ M * (v - b) + M * (b - a) := add_le_add h1 h2
          _ = M * (v - a) := by ring
    · have hv : a < v := lt_of_lt_of_le hu huv
      by_cases hvb : v ≤ b
      · rw [tabV_cons_cons_mid hv hvb, tabV_cons_cons_mid hu (huv.trans hvb)]
        unfold chord
        rw [← hs_def]
        have : Va + s * (v - a) - (Va + s * (u - a)) = s * (v - u) := by ring
        rw [this, abs_mul, abs_of_nonneg (sub_nonneg.2 huv)]
        exact mul_le_mul_of_nonneg_right hs (sub_nonneg.2 huv)
      · rw [not_le] at hvb
        rw [tabV_cons_cons_gt hv hvb]
        by_cases hub : u ≤ b
        · rw [tabV_cons_cons_mid hu hub]
          unfold chord
          rw [← hs_def]
          have h1 := ih1 v hvb (exists_mem_tail_of_gt hab hvb hex)
          have h2 : |Vb - (Va + s * (u - a))| ≤ M * (b - u) := by
            have : Vb - (Va + s * (u - a)) = s * (b - u) := by nlinarith
            rw [this, abs_mul, abs_of_nonneg (sub_nonneg.2 hub)]
            exact mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hub)
          calc |tabV ((b, Vb) :: _) sa v - (Va + s * (u - a))|
              = |(tabV ((b, Vb) :: _) sa v - Vb) + (Vb - (Va + s * (u - a)))| := by ring_nf
            _ ≤ |tabV ((b, Vb) :: _) sa v - Vb| + |Vb - (Va + s * (u - a))| := abs_add_le _ _
            _ ≤ M * (v - b) + M * (b - u) := add_le_add h1 h2
            _ = M * (v - u) := by ring
        · rw [not_le] at hub
          rw [tabV_cons_cons_gt hu hub]
          exact ih2 u v hub huv (exists_mem_tail_of_gt hab hvb hex)

/-- Global two-sided `M`-Lipschitz bound up to the last knot, when the first value is `0`. -/
theorem tabV_abs_lip {a Va M sa : ℝ} {rest : List (ℝ × ℝ)}
    (hinc : List.Pairwise (fun p q : ℝ × ℝ => p.1 < q.1) ((a, Va) :: rest))
    (hsl : ChordSlopesAbsLe ((a, Va) :: rest) M) (h0 : Va = 0) (hM : 0 ≤ M) {u v : ℝ} (huv : u ≤ v)
    (hex : ∃ q ∈ (a, Va) :: rest, v ≤ q.1) :
    |tabV ((a, Va) :: rest) sa v - tabV ((a, Va) :: rest) sa u| ≤ M * (v - u) := by
  obtain ⟨g1, g2⟩ := tabV_abs_aux M sa rest a Va hinc hsl
  have hz : ∀ x, x ≤ a → tabV ((a, Va) :: rest) sa x = 0 := by
    intro x hx
    cases rest with
    | nil => exact tabV_single_le hx
    | cons p r => obtain ⟨b, Vb⟩ := p; exact tabV_cons_cons_le hx
  by_cases hua : u ≤ a
  · rw [hz u hua]
    by_cases hva : v ≤ a
    · rw [hz v hva]; simp only [sub_zero, abs_zero]; nlinarith
    · rw [not_le] at hva
      have := g1 v hva hex
      subst h0
      rw [sub_zero]
      rw [sub_zero] at this
      nlinarith [abs_nonneg (tabV ((a, 0) :: rest) sa v)]
  · rw [not_le] at hua
    exact g2 u v hua huv hex

end FloodLeanSubgridHtabBias
