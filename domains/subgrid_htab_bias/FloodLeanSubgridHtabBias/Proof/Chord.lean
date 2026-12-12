module

public import FloodLeanSubgridHtabBias.Proof.TabV

/-!
Proof plan — D05-T3 `chord_dominates` and D05-T5 `chord_error_le_quarter`
Strategy (T3): at `x = z_first` both sides are `0` (`V z_first = 0`); above it induct on the knot
list — on each segment convexity of `V` puts `V` below the chord of the two knots, which is what
`tabV` returns. Strategy (T5): write `p = V x - V a`, `q = V b - V x`; the secant bounds give
`m_lo (x-a) ≤ p`, `q ≤ m_hi (b-x)`, then `(b-a)(chord - V x) = (x-a) q - (b-x) p` and
`(x-a)(b-x) ≤ (b-a)² / 4`.
Lemmas: `tabV_ge_aux` (proved) · `convex_le_chord` (proved) · `chord_dominates` (proved) ·
  `chord_error_le_quarter` (proved)
Paired model-level (L1) probes: `probe_chord_dominance_sweep`, `probe_chord_quarter_bound`
first_unjustified_step: that the stored knots lie **exactly** on the model's storage curve
(`OnCurve V T`, abstract input) — in the engine the stored values carry `float32` rounding, which
`T6` bounds only in parameters. The first-knot clause `V z_first = 0` is load-bearing (`V ≡ 1`
counterexample, `probe_first_knot_discontinuity`).
-/

@[expose] public section

noncomputable section

open Set

namespace FloodLeanSubgridHtabBias

/-- T3 Chord dominance (rule-independent): if `V` is convex, `T` is a nonempty strictly increasing
knot list lying on `V`, and `V` vanishes at the first knot, then the table lookup never falls below
`V` on `[z_first, z_last]`. No filter hypothesis: it holds for every retained knot subset. -/
theorem chord_dominates {V : ℝ → ℝ} {T : List (ℝ × ℝ)} {sa : ℝ} (h : ChordDominanceValid V T)
    {x : ℝ} (hx : x ∈ Icc (T.head h.nonempty).1 (T.getLast h.nonempty).1) :
    V x ≤ tabV T sa x := by
  obtain ⟨hconv, hne, hon, h0⟩ := h
  cases T with
  | nil => exact absurd rfl hne
  | cons p rest =>
    obtain ⟨a, Va⟩ := p
    have h0' : V a = 0 := h0
    have hx1 : a ≤ x := hx.1
    rcases eq_or_lt_of_le hx1 with hxa | hax
    · subst hxa
      have : tabV ((a, Va) :: rest) sa a = 0 := by
        cases rest with
        | nil => exact tabV_single_le le_rfl
        | cons q r => obtain ⟨b, Vb⟩ := q; exact tabV_cons_cons_le le_rfl
      rw [this, h0']
    · refine tabV_ge_aux hconv sa rest a Va hon x hax ?_
      exact ⟨(((a, Va) :: rest).getLast (List.cons_ne_nil _ _)), List.getLast_mem _, hx.2⟩

/-- T5 Sharp per-segment interpolation bound: for `V` convex on `[a, b]` with secant slopes in
`[m_lo, m_hi]`, `0 ≤ chord - V ≤ (b - a)(m_hi - m_lo) / 4`. -/
theorem chord_error_le_quarter {V : ℝ → ℝ} {a b m_lo m_hi x : ℝ}
    (h : ChordErrorValid V a b m_lo m_hi) (hx : x ∈ Icc a b) :
    0 ≤ chord a (V a) b (V b) x - V x ∧
      chord a (V a) b (V b) x - V x ≤ (b - a) * (m_hi - m_lo) / 4 := by
  obtain ⟨hab, hconv, hsec⟩ := h
  have hba : 0 < b - a := sub_pos.2 hab
  have hne : b - a ≠ 0 := hba.ne'
  refine ⟨sub_nonneg.2 (convex_le_chord hconv hab hx), ?_⟩
  have hsab := hsec a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ hab
  have hm : 0 ≤ m_hi - m_lo := by linarith [hsab.1.trans hsab.2]
  -- secant bounds on the two sub-intervals, also valid when `x` is an end point
  have hp : m_lo * (x - a) ≤ V x - V a := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h; simp
    · have := (hsec a ⟨le_rfl, hab.le⟩ x hx h).1
      rwa [le_div_iff₀ (sub_pos.2 h)] at this
  have hq : V b - V x ≤ m_hi * (b - x) := by
    rcases eq_or_lt_of_le hx.2 with h | h
    · subst h; simp
    · have := (hsec x hx b ⟨hab.le, le_rfl⟩ h).2
      rwa [div_le_iff₀ (sub_pos.2 h)] at this
  have hal : 0 ≤ x - a := by linarith [hx.1]
  have hbe : 0 ≤ b - x := by linarith [hx.2]
  have key : (b - a) * (chord a (V a) b (V b) x - V x)
      = (x - a) * (V b - V x) - (b - x) * (V x - V a) := by
    unfold chord; field_simp; ring
  have h1 : (x - a) * (V b - V x) - (b - x) * (V x - V a)
      ≤ (x - a) * (b - x) * (m_hi - m_lo) := by
    nlinarith [mul_le_mul_of_nonneg_left hq hal, mul_le_mul_of_nonneg_left hp hbe]
  have h2 : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (x - a - (b - x))]
  have h3 : (b - a) * (chord a (V a) b (V b) x - V x)
      ≤ (b - a) * ((b - a) * (m_hi - m_lo) / 4) := by
    rw [key]
    refine h1.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h2 hm]
  exact le_of_mul_le_mul_left h3 hba

end FloodLeanSubgridHtabBias
