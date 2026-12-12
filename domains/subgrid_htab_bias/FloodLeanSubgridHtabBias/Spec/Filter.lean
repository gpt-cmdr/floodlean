module

public import Mathlib.Data.List.Forall2
public import FloodLeanSubgridHtabBias.Spec.Table

/-!
# Spec `Filter` — tolerance-filtered tables and `float32`-style knot perturbation

Formal specification of

* **`RuleE`**, the *elevation-direction filter hypothesis* (value form): the filtered table read at
  `x - τ` never exceeds the true storage `V x`. The real preprocessor's filter rule is
  undocumented; the Lean theorem is conditional on `RuleE` by construction.
* **`PerturbationValid`**, the bundle for a stored-table perturbation: two equal-length strictly
  increasing knot lists whose knots differ by at most `δz` (elevation) and `δV` (volume).
  This is a statement about *parameters* `δz, δV`; it is **not** an IEEE-754 model.

Definitions and hypothesis bundles only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `Filter`

| Item | Kind | Source pointer | Paired `L2` boundary probe |
| :--- | :--- | :--- | :--- |
| Filter rule behind `Cell Volume Tolerance`: `RuleE` is an abstract hypothesis (the real rule is undocumented; knot-level discharge `ruleE_of_knotcheck` is **open**) | abstract-input | Preprocessor tolerance filter (stored attribute `Cell Volume Tolerance`) | `probe_filter_bound_decimation` |
| Tolerance `τ` and surface-area slope bound `sa` are free real parameters | abstract-input | Stored attributes and `Cells Surface Area` | `probe_filter_bound_decimation` |
| `float32` storage with `float64` evaluation: `δz`, `δV` are abstract perturbation sizes | abstract-input | Table storage precision | `probe_f32_perturbation` |
| `2 δz < min knot spacing` (no knot collapse) is **not** assumed; only strict monotonicity of both lists | skipped-branch | Duplicate-knot handling after rounding | `probe_f32_knot_collapse` |
| Perturbed first value `Ṽ₀ = 0` is part of the stored-table bundle (not needed by the proof, kept for fidelity) | abstract-input | First knot `(z_min, 0)` of every stored table | `probe_f32_perturbation` |
-/

@[expose] public section

noncomputable section

open Set

namespace FloodLeanSubgridHtabBias

/-- Rule E (elevation-direction, value form): the filtered table, read at `x - τ`, never exceeds
`V x`. -/
def RuleE (V : ℝ → ℝ) (T : List (ℝ × ℝ)) (sa τ : ℝ) : Prop :=
  ∀ x, tabV T sa (x - τ) ≤ V x

/-- Hypothesis bundle for the filter bias bound (`T4`): everything in chord dominance, plus
`0 ≤ τ`, `0 ≤ sa`, `RuleE`, and every chord slope `≤ sa`. -/
structure FilterBiasValid (V : ℝ → ℝ) (T : List (ℝ × ℝ)) (sa τ : ℝ) : Prop
    extends ChordDominanceValid V T where
  tau_nonneg : 0 ≤ τ
  sa_nonneg : 0 ≤ sa
  ruleE : RuleE V T sa τ
  slopes : ChordSlopesLe T sa

/-- Hypothesis bundle for the `float32`-style knot-perturbation bound (`T6`): equal-length
(`Forall₂`) strictly increasing tables with knot errors `≤ δz`, `≤ δV`; first values `0`;
`0 ≤ M`; and every chord slope of `T` of absolute value `≤ M`. -/
structure PerturbationValid (T T' : List (ℝ × ℝ)) (δz δV M : ℝ) : Prop where
  nonempty : T ≠ []
  nonempty' : T' ≠ []
  close : List.Forall₂ (fun p q => |q.1 - p.1| ≤ δz ∧ |q.2 - p.2| ≤ δV) T T'
  increasing : T.Pairwise (fun p q => p.1 < q.1)
  increasing' : T'.Pairwise (fun p q => p.1 < q.1)
  firstZero : (T.head nonempty).2 = 0
  firstZero' : (T'.head nonempty').2 = 0
  M_nonneg : 0 ≤ M
  slopes : ChordSlopesAbsLe T M

end FloodLeanSubgridHtabBias
