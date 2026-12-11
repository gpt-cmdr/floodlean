module

public import FloodLeanFluvialPluvial.Spec.AreaFilterIdempotency

/-! Frozen challenge statements for `AreaFilterIdempotency`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanFluvialPluvial.AreaFilterIdempotency

open FloodLeanFluvialPluvial

variable {κ : Type*} [Fintype κ]

/-- AF.1 `Label.swap` is an involution. -/
theorem swap_swap (l : Label) : l.swap.swap = l := sorry

omit [Fintype κ] in
/-- AF.2 On a frozen partition the unconditional flip is an involution: `flip (flip L) = L`. -/
theorem flipFilter_involutive (area : κ → ℝ) (A : ℝ) (L : κ → Label) :
    flipFilter area A (flipFilter area A L) = L := sorry

omit [Fintype κ] in
/-- AF.3 The flip changes every sub-threshold `fluvial`/`pluvial` component. -/
theorem flipFilter_changes_small (area : κ → ℝ) (A : ℝ) (L : κ → Label) (c : κ)
    (h : SmallFPComponent area A L c) : flipFilter area A L c ≠ L c := sorry

omit [Fintype κ] in
/-- AF.4 `C4`: whenever a sub-threshold `fluvial`/`pluvial` component exists, the unconditional
flip is not idempotent: `flip (flip L) = L ≠ flip L`. -/
theorem flipFilter_not_idempotent (area : κ → ℝ) (A : ℝ) (L : κ → Label) (c : κ)
    (h : SmallFPComponent area A L c) :
    flipFilter area A (flipFilter area A L) = L ∧
      flipFilter area A (flipFilter area A L) ≠ flipFilter area A L := sorry

omit [Fintype κ] in
/-- AF.5 The unconditional flip is idempotent on `L` iff `L` has no sub-threshold `fluvial` or
`pluvial` component (i.e. iff the filter is a no-op). -/
theorem flipFilter_idempotent_iff (area : κ → ℝ) (A : ℝ) (L : κ → Label) :
    flipFilter area A (flipFilter area A L) = flipFilter area A L ↔
      ∀ c, area c < A → L c ≠ .fluvial ∧ L c ≠ .pluvial := sorry

/-- AF.6 Explicit `C4` two-component witness: components of area `1` labelled `fluvial` and
`pluvial` with threshold `2`; the flip swaps them and a second pass swaps them back. -/
theorem flip_two_component_oscillation :
    ∃ (area : Fin 2 → ℝ) (A : ℝ) (L : Fin 2 → Label),
      AreaFilterValid area A ∧ L = ![Label.fluvial, Label.pluvial] ∧
      flipFilter area A L = ![Label.pluvial, Label.fluvial] ∧
      flipFilter area A (flipFilter area A L) = L ∧
      flipFilter area A (flipFilter area A L) ≠ flipFilter area A L := sorry

/-- AF.7 `C4` on a re-dissolved mesh: two adjacent unit cells labelled `fluvial` and `pluvial`
with threshold `2`. Re-dissolution never merges them (their labels always differ), so the
cell-level flip oscillates: it changes the labels and a second pass restores them. -/
theorem flipCells_two_cell_oscillation :
    ∃ (G : Fin 2 → Fin 2 → Bool) (cellArea : Fin 2 → ℝ) (A : ℝ) (L : Fin 2 → Label),
      G 0 1 = true ∧ G 1 0 = true ∧ L = ![Label.fluvial, Label.pluvial] ∧
      flipCells G cellArea A L = ![Label.pluvial, Label.fluvial] ∧
      flipCells G cellArea A (flipCells G cellArea A L) = L ∧
      flipCells G cellArea A L ≠ L := sorry

/-- AF.8 Every qualifying component (`area ≥ A`) keeps its label. -/
theorem absorb_preserves_qualifying (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ)
    (L : κ → Label) (c : κ) (hc : A ≤ area c) : absorbFilter adj area A L c = L c := sorry

/-- AF.9 `ambiguous` and `unclassified` components are exempt from the absorption filter. -/
theorem absorb_exempts_nonFP (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label)
    (c : κ) (hc : L c ≠ .fluvial ∧ L c ≠ .pluvial) : absorbFilter adj area A L c = L c := sorry

/-- AF.10 The absorption filter leaves every qualifying-neighbour area unchanged. -/
theorem qualNbrArea_absorb (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label) :
    qualNbrArea adj area A (absorbFilter adj area A L) = qualNbrArea adj area A L := sorry

/-- AF.11 The qualifying-neighbour absorption filter is idempotent: `F (F L) = F L`. -/
theorem absorb_idempotent (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label) :
    absorbFilter adj area A (absorbFilter adj area A L) = absorbFilter adj area A L := sorry

/-- AF.12 Every number `k ≥ 1` of absorption passes gives the single-pass result. -/
theorem absorb_iterate (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label) :
    ∀ k : ℕ, (absorbFilter adj area A)^[k + 1] L = absorbFilter adj area A L := sorry

/-- AF.13 Majority: a changed component adopts the label whose qualifying-neighbour area
strictly exceeds that of the other source. -/
theorem absorb_majority (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label) (c : κ)
    (hc : absorbFilter adj area A L c ≠ L c) :
    qualNbrArea adj area A L c (absorbFilter adj area A L c).swap <
      qualNbrArea adj area A L c (absorbFilter adj area A L c) := sorry

/-- AF.14 No invented flips: under a valid area filter, a component changes label only if it is
sub-threshold and an adjacent qualifying component already carries the adopted label. -/
theorem absorb_no_invention (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label)
    (hV : AreaFilterValid area A) (c : κ) (hc : absorbFilter adj area A L c ≠ L c) :
    area c < A ∧ ∃ d, adj c d = true ∧ A ≤ area d ∧ L d = absorbFilter adj area A L c := sorry

/-- AF.15 A sub-threshold component with no qualifying neighbour keeps its label. -/
theorem absorb_stable_isolated (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label)
    (c : κ) (hiso : ∀ d, adj c d = true → area d < A) : absorbFilter adj area A L c = L c := sorry

/-- AF.16 On the `C4` two-component witness the flip oscillates while the absorption filter is
a fixed point (neither component has a qualifying neighbour). -/
theorem absorb_breaks_c4_oscillation :
    ∃ (adj : Fin 2 → Fin 2 → Bool) (area : Fin 2 → ℝ) (A : ℝ) (L : Fin 2 → Label),
      AreaFilterValid area A ∧ adj 0 1 = true ∧
      flipFilter area A (flipFilter area A L) ≠ flipFilter area A L ∧
      absorbFilter adj area A L = L ∧
      absorbFilter adj area A (absorbFilter adj area A L) = absorbFilter adj area A L := sorry

end FloodLeanFluvialPluvial.AreaFilterIdempotency
