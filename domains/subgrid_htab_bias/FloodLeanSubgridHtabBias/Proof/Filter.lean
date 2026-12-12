module

public import FloodLeanSubgridHtabBias.Proof.TabV
public import FloodLeanSubgridHtabBias.Proof.Chord

/-!
Proof plan — D05-T4 `filter_bias_le_tau_area`
Strategy: non-negativity is `T3`. For the upper bound, `RuleE` gives `V̂(x - τ) ≤ V(x)`; the lookup
is continuous at `z_first` (first value `V z_first = 0`) and `sa`-Lipschitz upward because every
chord slope and the above-table slope is `≤ sa` (with `0 ≤ sa`), so
`V̂(x) - V(x) ≤ V̂(x) - V̂(x - τ) ≤ sa τ` (`0 ≤ τ` used to order `x - τ ≤ x`).
Lemmas: `tabV_up` (proved) · `chord_dominates` (proved) · `filter_bias_le_tau_area` (proved)
Paired model-level (L1) probes: `probe_filter_bound_decimation`
first_unjustified_step: that the **real** preprocessor filter satisfies `RuleE` — it is
undocumented, and the knot-level discharge (`ruleE_of_knotcheck`, `T4′`) is **open**.
The theorem is conditional on `RuleE` by construction.
-/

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
    0 ≤ tabV T sa x - V x ∧ tabV T sa x - V x ≤ τ * sa := by
  refine ⟨sub_nonneg.2 (chord_dominates h.toChordDominanceValid hx), ?_⟩
  obtain ⟨⟨hconv, hne, hon, h0⟩, hτ, hsa, hE, hsl⟩ := h
  cases T with
  | nil => exact absurd rfl hne
  | cons p rest =>
    obtain ⟨a, Va⟩ := p
    have hVa : Va = 0 := by
      have h1 : Va = V a := hon.2 (a, Va) (by simp)
      have h2 : V a = 0 := h0
      rw [h1, h2]
    have hlip := tabV_up (u := x - τ) (v := x) hon.1 hsl hVa hsa (by linarith)
    have hE' := hE x
    have : sa * (x - (x - τ)) = τ * sa := by ring
    linarith

end FloodLeanSubgridHtabBias
