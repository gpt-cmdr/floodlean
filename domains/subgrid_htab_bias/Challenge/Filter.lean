module

public import FloodLeanSubgridHtabBias.Spec.Filter

/-! Frozen challenge statements for `Filter`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

noncomputable section

open Set

namespace FloodLeanSubgridHtabBias

/-- T4 Filter bias bound: under Rule E with tolerance `τ ≥ 0`, convex `V`, `V z_first = 0`,
`0 ≤ sa` and every chord slope `≤ sa`, the table bias is one-sided and at most `τ · sa` on
`[z_first, z_last]`. -/
theorem filter_bias_le_tau_area {V : ℝ → ℝ} {T : List (ℝ × ℝ)} {sa τ : ℝ}
    (h : FilterBiasValid V T sa τ) {x : ℝ}
    (hx : x ∈ Icc (T.head h.nonempty).1 (T.getLast h.nonempty).1) :
    0 ≤ tabV T sa x - V x ∧ tabV T sa x - V x ≤ τ * sa := sorry

end FloodLeanSubgridHtabBias
