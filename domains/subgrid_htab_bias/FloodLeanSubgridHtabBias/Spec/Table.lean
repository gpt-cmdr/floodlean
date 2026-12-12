module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Spec `Table` — chord interpolation of a stored volume–elevation table

Formal specification of runtime lookup in a stored cell volume–elevation table `T = [(z₀,V₀), …,
(z_n,V_n)]` (strictly increasing `z`): the volume is read **piecewise-linearly** between knots
(so the wetted area is the piecewise-constant chord slope), is `0` at or below the first knot, and
extrapolates above the last knot with the cell surface area `sa`.

Definitions and hypothesis bundles only. Trusted statement surface; provers never edit this file.

**Total-function hazards (audited, not hidden).**
* `chord a Va b Vb x` divides by `b - a`; Lean's `x / 0 = 0` would silently give slope `0` at
  `a = b`. Every use is guarded by `a < b` (strictly increasing knots).
* `tabV` returns `0` for `x ≤ z₀` **whatever `V₀` is**, so `tabV` jumps at the first knot unless
  `V₀ = 0`. Every theorem comparing `tabV` with `V` near the first knot therefore carries
  `V z₀ = 0` (without it chord dominance is false; see `Witness/Chord.lean`).
* `ChordSlopesLe` / `ChordSlopesAbsLe` use `x / 0 = 0`; they are only ever combined with
  `T.Pairwise (·.1 < ·.1)`.

## Abstraction & Placeholder Ledger — `Table`

| Item | Kind | Source pointer | Paired `L2` boundary probe |
| :--- | :--- | :--- | :--- |
| Initial knot placement before filtering is abstract: `OnCurve V T` only says the knots lie on `V` | abstract-input | Preprocessor knot placement is not documented; only the stored `(z, V)` values are observable | `probe_chord_dominance_sweep` |
| Cells with 1–2 knots: slope pairs absent, convexity vacuous | skipped-branch | Single-knot table: no upper knot, lookup extrapolates with `sa` | `probe_single_knot_branch` |
| Above-table slope `= sa` (`Cells Surface Area`) | startup-override | Table lookup above the last knot | `probe_above_table_slope` |
| Segment choice at a knot (the segment *ending* at the knot) | skipped-branch | Table lookup segment selection | `probe_knot_continuity` |
| `x / 0 = 0` total-function convention in `chord`, `ChordSlopesLe`, `ChordSlopesAbsLe` | abstract-input | Lean `Real` division | `probe_total_function_guard` |
| `V z₀ = 0` at the first knot (otherwise `tabV` jumps at `z₀`; counterexample `V ≡ 1`) | skipped-branch | First knot `(z_min, 0)` of every stored table | `probe_first_knot_discontinuity` |
| `NaN` elevation guard: `ℝ` has no `NaN` | skipped-branch | Table-lookup guard returning `(0, 0)` | `probe_nan_guard_not_modelled` |
| Non-zero slope returned while the volume is `0` at/below the first knot (volume only is modelled) | skipped-branch | Table-lookup dry branch | `probe_dry_branch_guard` |
-/

@[expose] public section

noncomputable section

open Set

namespace FloodLeanSubgridHtabBias

/-- Chord through the two knots `(a, Va)` and `(b, Vb)`, evaluated at `x`. -/
def chord (a Va b Vb x : ℝ) : ℝ :=
  Va + (Vb - Va) / (b - a) * (x - a)

/-- Table volume lookup `V̂ = tabV T sa`: `0` at or below the first knot, piecewise-linear between
knots (segment = first knot with `x ≤ z_{k+1}`), slope `sa` above the last knot. -/
def tabV : List (ℝ × ℝ) → ℝ → ℝ → ℝ
  | (a, Va) :: (b, Vb) :: rest, sa, x =>
      if x ≤ a then 0 else if x ≤ b then chord a Va b Vb x else tabV ((b, Vb) :: rest) sa x
  | [(a, Va)], sa, x => if x ≤ a then 0 else Va + sa * (x - a)
  | [], _, _ => 0

/-- A knot list lies *on* `V` and is strictly increasing in `z`. -/
def OnCurve (V : ℝ → ℝ) (T : List (ℝ × ℝ)) : Prop :=
  T.Pairwise (fun p q => p.1 < q.1) ∧ ∀ p ∈ T, p.2 = V p.1

/-- Every consecutive chord slope of the knot list is `≤ sa`. -/
def ChordSlopesLe (T : List (ℝ × ℝ)) (sa : ℝ) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < T.length),
    ((T[i + 1]'h).2 - (T[i]'(by omega)).2) / ((T[i + 1]'h).1 - (T[i]'(by omega)).1) ≤ sa

/-- Every consecutive chord slope of the knot list has absolute value `≤ M`. -/
def ChordSlopesAbsLe (T : List (ℝ × ℝ)) (M : ℝ) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < T.length),
    |((T[i + 1]'h).2 - (T[i]'(by omega)).2) / ((T[i + 1]'h).1 - (T[i]'(by omega)).1)| ≤ M

/-- Hypothesis bundle for chord dominance (`T3`): `V` convex, a nonempty strictly increasing
knot list lying on `V`, and `V` vanishes at the first knot. No filter hypothesis. -/
structure ChordDominanceValid (V : ℝ → ℝ) (T : List (ℝ × ℝ)) : Prop where
  convex : ConvexOn ℝ univ V
  nonempty : T ≠ []
  onCurve : OnCurve V T
  firstZero : V (T.head nonempty).1 = 0

/-- Hypothesis bundle for the sharp per-segment interpolation bound (`T5`): `a < b`, `V` convex on
`[a, b]`, and every secant slope of `V` on `[a, b]` lies in `[m_lo, m_hi]`. -/
structure ChordErrorValid (V : ℝ → ℝ) (a b m_lo m_hi : ℝ) : Prop where
  lt : a < b
  convex : ConvexOn ℝ (Icc a b) V
  secants : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v →
    m_lo ≤ (V v - V u) / (v - u) ∧ (V v - V u) / (v - u) ≤ m_hi

end FloodLeanSubgridHtabBias
