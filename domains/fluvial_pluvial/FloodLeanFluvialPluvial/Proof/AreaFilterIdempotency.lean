module

public import FloodLeanFluvialPluvial.Spec.AreaFilterIdempotency

/-!
Proof plan — `AreaFilterIdempotency` (`AF.1`–`AF.16`)
Strategy: On a frozen component partition, `flipFilter` applies the involution `Label.swap`
exactly on the sub-threshold components, a set that does not depend on the labels, so
`flip ∘ flip = id`; hence the filter is idempotent iff it changes nothing, and any sub-threshold
`fluvial`/`pluvial` component makes it oscillate (`C4`). The explicit 2-component witness and a
2-cell re-dissolved mesh (equal-label reachability computed exactly) show the oscillation
concretely. The absorption filter reads labels only from qualifying components, which it never
changes, so the qualifying-neighbour areas — and therefore its decision — are the same on its
own output (`qualNbrArea_absorb`), giving `F ∘ F = F`; non-negativity of areas turns a strict
majority into an actual qualifying neighbour carrying the adopted label.
Lemmas: `swap_swap` · `flipFilter_involutive` · `flipFilter_changes_small` ·
  `flipFilter_not_idempotent` · `flipFilter_idempotent_iff` · `flip_two_component_oscillation` ·
  `flipCells_two_cell_oscillation` · `absorb_preserves_qualifying` · `absorb_exempts_nonFP` ·
  `qualNbrArea_absorb` · `absorb_idempotent` · `absorb_iterate` · `absorb_majority` ·
  `absorb_no_invention` · `absorb_stable_isolated` · `absorb_breaks_c4_oscillation` (all proved)
Paired probes (standalone L1 model probes; compiled-engine L2 pending):
  `probe_af_flip_oscillation_c4`, `probe_af_absorb_idempotency_random`,
  `probe_af_redissolve_absorption_iteration`, `probe_af_ambiguous_exempt`
first_unjustified_step: Idempotency of the absorption filter is proved for one pass on a frozen component partition; after re-dissolution components merge and areas grow, so a single cell-level pass need not be idempotent and convergence of the iterated re-dissolved filter is only probed numerically, not kernel-checked.
-/

@[expose] public section

noncomputable section

namespace FloodLeanFluvialPluvial.AreaFilterIdempotency

open FloodLeanFluvialPluvial

variable {κ : Type*} [Fintype κ]

/-- AF.1 `Label.swap` is an involution. -/
theorem swap_swap (l : Label) : l.swap.swap = l := by
  cases l <;> rfl

omit [Fintype κ] in
/-- AF.2 On a frozen partition the unconditional flip is an involution: `flip (flip L) = L`. -/
theorem flipFilter_involutive (area : κ → ℝ) (A : ℝ) (L : κ → Label) :
    flipFilter area A (flipFilter area A L) = L := by
  funext c
  by_cases h : area c < A <;> simp [flipFilter, h, swap_swap]

omit [Fintype κ] in
/-- AF.3 The flip changes every sub-threshold `fluvial`/`pluvial` component. -/
theorem flipFilter_changes_small (area : κ → ℝ) (A : ℝ) (L : κ → Label) (c : κ)
    (h : SmallFPComponent area A L c) : flipFilter area A L c ≠ L c := by
  simp only [flipFilter, ite_eq_left h.hSmall]
  rcases h.hFP with e | e <;> rw [e] <;> decide

omit [Fintype κ] in
/-- AF.4 `C4`: whenever a sub-threshold `fluvial`/`pluvial` component exists, the unconditional
flip is not idempotent: `flip (flip L) = L ≠ flip L`. -/
theorem flipFilter_not_idempotent (area : κ → ℝ) (A : ℝ) (L : κ → Label) (c : κ)
    (h : SmallFPComponent area A L c) :
    flipFilter area A (flipFilter area A L) = L ∧
      flipFilter area A (flipFilter area A L) ≠ flipFilter area A L := by
  refine ⟨flipFilter_involutive area A L, ?_⟩
  rw [flipFilter_involutive]
  intro he
  exact flipFilter_changes_small area A L c h (congrFun he c).symm

omit [Fintype κ] in
/-- AF.5 The unconditional flip is idempotent on `L` iff `L` has no sub-threshold `fluvial` or
`pluvial` component (i.e. iff the filter is a no-op). -/
theorem flipFilter_idempotent_iff (area : κ → ℝ) (A : ℝ) (L : κ → Label) :
    flipFilter area A (flipFilter area A L) = flipFilter area A L ↔
      ∀ c, area c < A → L c ≠ .fluvial ∧ L c ≠ .pluvial := by
  rw [flipFilter_involutive]
  constructor
  · intro h c hc
    by_contra hcon
    have hfp : L c = .fluvial ∨ L c = .pluvial := by
      by_cases h1 : L c = .fluvial
      · exact Or.inl h1
      · exact Or.inr (by by_contra h2; exact hcon ⟨h1, h2⟩)
    exact flipFilter_changes_small area A L c ⟨hc, hfp⟩ (congrFun h c).symm
  · intro h
    funext c
    by_cases hc : area c < A
    · obtain ⟨h1, h2⟩ := h c hc
      simp only [flipFilter, ite_eq_left hc]
      cases e : L c
      · rfl
      · exact absurd e h1
      · exact absurd e h2
      · rfl
    · simp [flipFilter, hc]

/-- AF.6 Explicit `C4` two-component witness: components of area `1` labelled `fluvial` and
`pluvial` with threshold `2`; the flip swaps them and a second pass swaps them back. -/
theorem flip_two_component_oscillation :
    ∃ (area : Fin 2 → ℝ) (A : ℝ) (L : Fin 2 → Label),
      AreaFilterValid area A ∧ L = ![Label.fluvial, Label.pluvial] ∧
      flipFilter area A L = ![Label.pluvial, Label.fluvial] ∧
      flipFilter area A (flipFilter area A L) = L ∧
      flipFilter area A (flipFilter area A L) ≠ flipFilter area A L := by
  refine ⟨fun _ => 1, 2, ![Label.fluvial, Label.pluvial],
    ⟨by norm_num, fun _ => by norm_num⟩, rfl, ?_, flipFilter_involutive _ _ _,
    (flipFilter_not_idempotent _ _ _ 0 ⟨by norm_num, Or.inl rfl⟩).2⟩
  funext c
  fin_cases c <;> norm_num [flipFilter, Label.swap]

private lemma reflTransGen_eq_of_no_edges {ι : Type*} {r : ι → ι → Prop}
    (h : ∀ a b, ¬ r a b) {n m : ι} (hr : Relation.ReflTransGen r n m) : n = m := by
  induction hr with
  | refl => rfl
  | tail _ hbc _ => exact absurd hbc (h _ _)

private lemma compArea_of_no_edges {ι : Type*} [Fintype ι] (G : ι → ι → Bool)
    (cellArea : ι → ℝ) (L : ι → Label) (h : ∀ a b, ¬ sameLabelAdj G L a b) (n : ι) :
    compArea G cellArea L n = cellArea n := by
  classical
  unfold compArea
  have hs : (Finset.univ.filter fun m => Relation.ReflTransGen (sameLabelAdj G L) n m) =
      {n} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hr; exact (reflTransGen_eq_of_no_edges h hr).symm
    · rintro rfl; exact Relation.ReflTransGen.refl
  rw [Finset.sum_congr hs (fun _ _ => rfl), Finset.sum_singleton]

/-- AF.7 `C4` on a re-dissolved mesh: two adjacent unit cells labelled `fluvial` and `pluvial`
with threshold `2`. Re-dissolution never merges them (their labels always differ), so the
cell-level flip oscillates: it changes the labels and a second pass restores them. -/
theorem flipCells_two_cell_oscillation :
    ∃ (G : Fin 2 → Fin 2 → Bool) (cellArea : Fin 2 → ℝ) (A : ℝ) (L : Fin 2 → Label),
      G 0 1 = true ∧ G 1 0 = true ∧ L = ![Label.fluvial, Label.pluvial] ∧
      flipCells G cellArea A L = ![Label.pluvial, Label.fluvial] ∧
      flipCells G cellArea A (flipCells G cellArea A L) = L ∧
      flipCells G cellArea A L ≠ L := by
  let G : Fin 2 → Fin 2 → Bool := fun a b => decide (a ≠ b)
  have hne : ∀ L : Fin 2 → Label, L 0 ≠ L 1 → ∀ a b, ¬ sameLabelAdj G L a b := by
    intro L hL a b ⟨hG, hab⟩
    fin_cases a <;> fin_cases b <;> simp_all [G]
  have h1 : flipCells G (fun _ => 1) 2 ![Label.fluvial, Label.pluvial] =
      ![Label.pluvial, Label.fluvial] := by
    funext n
    unfold flipCells
    rw [compArea_of_no_edges G _ _ (hne _ (by decide)) n]
    fin_cases n <;> norm_num [Label.swap]
  have h2 : flipCells G (fun _ => 1) 2 ![Label.pluvial, Label.fluvial] =
      ![Label.fluvial, Label.pluvial] := by
    funext n
    unfold flipCells
    rw [compArea_of_no_edges G _ _ (hne _ (by decide)) n]
    fin_cases n <;> norm_num [Label.swap]
  refine ⟨G, fun _ => 1, 2, ![Label.fluvial, Label.pluvial], by decide, by decide, rfl, h1,
    by rw [h1, h2], ?_⟩
  rw [h1]
  intro h
  have := congrFun h 0
  simp at this

/-- Definitional unfolding of the absorption filter at one component. -/
private lemma absorbFilter_apply (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (M : κ → Label)
    (c : κ) : absorbFilter adj area A M c =
      if area c < A ∧ (M c = .fluvial ∨ M c = .pluvial) then
        if qualNbrArea adj area A M c .pluvial < qualNbrArea adj area A M c .fluvial then
          .fluvial
        else if qualNbrArea adj area A M c .fluvial < qualNbrArea adj area A M c .pluvial then
          .pluvial
        else M c
      else M c := rfl

/-- AF.8 Every qualifying component (`area ≥ A`) keeps its label. -/
theorem absorb_preserves_qualifying (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ)
    (L : κ → Label) (c : κ) (hc : A ≤ area c) : absorbFilter adj area A L c = L c := by
  rw [absorbFilter_apply, ite_eq_right (fun h => absurd h.1 (not_lt.2 hc))]

/-- AF.9 `ambiguous` and `unclassified` components are exempt from the absorption filter. -/
theorem absorb_exempts_nonFP (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label)
    (c : κ) (hc : L c ≠ .fluvial ∧ L c ≠ .pluvial) : absorbFilter adj area A L c = L c := by
  rw [absorbFilter_apply, ite_eq_right]
  rintro ⟨-, h | h⟩
  · exact hc.1 h
  · exact hc.2 h

/-- AF.10 The absorption filter leaves every qualifying-neighbour area unchanged. -/
theorem qualNbrArea_absorb (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label) :
    qualNbrArea adj area A (absorbFilter adj area A L) = qualNbrArea adj area A L := by
  funext c lab
  unfold qualNbrArea
  refine Finset.sum_congr (Finset.filter_congr fun d _ => ?_) fun _ _ => rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rwa [absorb_preserves_qualifying adj area A L d h2] at h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rwa [absorb_preserves_qualifying adj area A L d h2]⟩

/-- AF.11 The qualifying-neighbour absorption filter is idempotent: `F (F L) = F L`. -/
theorem absorb_idempotent (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label) :
    absorbFilter adj area A (absorbFilter adj area A L) = absorbFilter adj area A L := by
  funext c
  rw [absorbFilter_apply adj area A (absorbFilter adj area A L) c, qualNbrArea_absorb]
  by_cases hs : area c < A
  · by_cases hfp : L c = .fluvial ∨ L c = .pluvial
    · have hL := absorbFilter_apply adj area A L c
      rw [ite_eq_left ⟨hs, hfp⟩] at hL
      by_cases h1 : qualNbrArea adj area A L c .pluvial < qualNbrArea adj area A L c .fluvial
      · rw [ite_eq_left h1] at hL
        rw [hL]; simp [hs, h1]
      · by_cases h2 : qualNbrArea adj area A L c .fluvial < qualNbrArea adj area A L c .pluvial
        · rw [ite_eq_right h1, ite_eq_left h2] at hL
          rw [hL]; simp [hs, h1, h2]
        · rw [ite_eq_right h1, ite_eq_right h2] at hL
          rw [hL]; simp [h1, h2]
    · have hnf : L c ≠ .fluvial ∧ L c ≠ .pluvial := not_or.1 hfp
      rw [absorb_exempts_nonFP adj area A L c hnf, ite_eq_right (fun h => hfp h.2)]
  · rw [absorb_preserves_qualifying adj area A L c (not_lt.1 hs), ite_eq_right (fun h => hs h.1)]

/-- AF.12 Every number `k ≥ 1` of absorption passes gives the single-pass result. -/
theorem absorb_iterate (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label) :
    ∀ k : ℕ, (absorbFilter adj area A)^[k + 1] L = absorbFilter adj area A L := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, absorb_idempotent]

/-- AF.13 Majority: a changed component adopts the label whose qualifying-neighbour area
strictly exceeds that of the other source. -/
theorem absorb_majority (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label) (c : κ)
    (hc : absorbFilter adj area A L c ≠ L c) :
    qualNbrArea adj area A L c (absorbFilter adj area A L c).swap <
      qualNbrArea adj area A L c (absorbFilter adj area A L c) := by
  have hL := absorbFilter_apply adj area A L c
  by_cases hcond : area c < A ∧ (L c = .fluvial ∨ L c = .pluvial)
  · rw [ite_eq_left hcond] at hL
    by_cases h1 : qualNbrArea adj area A L c .pluvial < qualNbrArea adj area A L c .fluvial
    · rw [ite_eq_left h1] at hL; rw [hL]; exact h1
    · by_cases h2 : qualNbrArea adj area A L c .fluvial < qualNbrArea adj area A L c .pluvial
      · rw [ite_eq_right h1, ite_eq_left h2] at hL; rw [hL]; exact h2
      · rw [ite_eq_right h1, ite_eq_right h2] at hL; exact absurd hL hc
  · rw [ite_eq_right hcond] at hL; exact absurd hL hc

/-- AF.14 No invented flips: under a valid area filter, a component changes label only if it is
sub-threshold and an adjacent qualifying component already carries the adopted label. -/
theorem absorb_no_invention (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label)
    (hV : AreaFilterValid area A) (c : κ) (hc : absorbFilter adj area A L c ≠ L c) :
    area c < A ∧ ∃ d, adj c d = true ∧ A ≤ area d ∧ L d = absorbFilter adj area A L c := by
  have hs : area c < A := by
    by_contra h
    exact hc (absorb_preserves_qualifying adj area A L c (not_lt.1 h))
  refine ⟨hs, ?_⟩
  have hmaj := absorb_majority adj area A L c hc
  have hnn : 0 ≤ qualNbrArea adj area A L c (absorbFilter adj area A L c).swap :=
    Finset.sum_nonneg fun d _ => hV.hArea d
  have hpos : qualNbrArea adj area A L c (absorbFilter adj area A L c) ≠ 0 := by
    intro h0; rw [h0] at hmaj; linarith
  obtain ⟨d, hd⟩ := Finset.nonempty_of_sum_ne_zero hpos
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hd
  exact ⟨d, h1, h2, h3⟩

/-- AF.15 A sub-threshold component with no qualifying neighbour keeps its label. -/
theorem absorb_stable_isolated (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label)
    (c : κ) (hiso : ∀ d, adj c d = true → area d < A) : absorbFilter adj area A L c = L c := by
  have hz : ∀ lab, qualNbrArea adj area A L c lab = 0 := by
    intro lab
    unfold qualNbrArea
    rw [Finset.sum_eq_zero]
    intro d hd
    obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.1 hd
    exact absurd h2 (not_le.2 (hiso d h1))
  rw [absorbFilter_apply, hz, hz]
  simp

/-- AF.16 On the `C4` two-component witness the flip oscillates while the absorption filter is
a fixed point (neither component has a qualifying neighbour). -/
theorem absorb_breaks_c4_oscillation :
    ∃ (adj : Fin 2 → Fin 2 → Bool) (area : Fin 2 → ℝ) (A : ℝ) (L : Fin 2 → Label),
      AreaFilterValid area A ∧ adj 0 1 = true ∧
      flipFilter area A (flipFilter area A L) ≠ flipFilter area A L ∧
      absorbFilter adj area A L = L ∧
      absorbFilter adj area A (absorbFilter adj area A L) = absorbFilter adj area A L := by
  refine ⟨fun a b => decide (a ≠ b), fun _ => 1, 2, ![Label.fluvial, Label.pluvial],
    ⟨by norm_num, fun _ => by norm_num⟩, by decide,
    (flipFilter_not_idempotent _ _ _ 0 ⟨by norm_num, Or.inl rfl⟩).2, ?_,
    absorb_idempotent _ _ _ _⟩
  funext c
  exact absorb_stable_isolated _ _ _ _ c fun _ _ => by norm_num

end FloodLeanFluvialPluvial.AreaFilterIdempotency
