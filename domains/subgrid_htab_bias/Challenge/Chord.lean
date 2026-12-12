module

public import FloodLeanSubgridHtabBias.Spec.Table

/-! Frozen challenge statements for `Chord`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

noncomputable section

open Set

namespace FloodLeanSubgridHtabBias

/-- T3 Chord dominance (rule-independent): if `V` is convex, `T` is a nonempty strictly increasing
knot list lying on `V`, and `V` vanishes at the first knot, then the table lookup never falls below
`V` on `[z_first, z_last]`. No filter hypothesis: it holds for every retained knot subset. -/
theorem chord_dominates {V : ℝ → ℝ} {T : List (ℝ × ℝ)} {sa : ℝ} (h : ChordDominanceValid V T)
    {x : ℝ} (hx : x ∈ Icc (T.head h.nonempty).1 (T.getLast h.nonempty).1) :
    V x ≤ tabV T sa x := sorry

/-- T5 Sharp per-segment interpolation bound: for `V` convex on `[a, b]` with secant slopes in
`[m_lo, m_hi]`, `0 ≤ chord - V ≤ (b - a)(m_hi - m_lo) / 4`. -/
theorem chord_error_le_quarter {V : ℝ → ℝ} {a b m_lo m_hi x : ℝ}
    (h : ChordErrorValid V a b m_lo m_hi) (hx : x ∈ Icc a b) :
    0 ≤ chord a (V a) b (V b) x - V x ∧
      chord a (V a) b (V b) x - V x ≤ (b - a) * (m_hi - m_lo) / 4 := sorry

end FloodLeanSubgridHtabBias
