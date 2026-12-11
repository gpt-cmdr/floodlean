module

public import FloodLeanSubdomainInterface.Spec.SchwarzOverlapContraction

/-! Frozen challenge statements for `SchwarzOverlapContraction`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanSubdomainInterface.SchwarzOverlapContraction

/-- SC.1 The alternating Schwarz factor is strictly positive. -/
theorem schwarzRho_pos (a b : ℝ) (h : OverlapValid a b) : 0 < schwarzRho a b := sorry

/-- SC.2 Genuine overlap (`a < b`) gives strict contraction `ρ < 1`. -/
theorem schwarzRho_lt_one (a b : ℝ) (h : OverlapValid a b) : schwarzRho a b < 1 := sorry

/-- SC.3 One alternating sweep multiplies the interface trace by `ρ`. -/
theorem schwarzSweep_eq (a b : ℝ) (h : OverlapValid a b) (g : ℝ) :
    schwarzSweep a b g = schwarzRho a b * g := sorry

/-- SC.4 Closed form of the Schwarz interface trace: `g_k = ρ^k g₀`. -/
theorem schwarzIter_eq (a b : ℝ) (h : OverlapValid a b) (g₀ : ℝ) :
    ∀ k : ℕ, schwarzIter a b g₀ k = schwarzRho a b ^ k * g₀ := sorry

/-- SC.5 Geometric error decay `|g_k| ≤ ρ^k |g₀|`. -/
theorem schwarz_geometric_decay (a b : ℝ) (h : OverlapValid a b) (g₀ : ℝ) :
    ∀ k : ℕ, |schwarzIter a b g₀ k| ≤ schwarzRho a b ^ k * |g₀| := sorry

/-- SC.6 Strict monotone error decrease for a nonzero initial interface error. -/
theorem schwarz_strict_decrease (a b : ℝ) (h : OverlapValid a b) (g₀ : ℝ) (hg : g₀ ≠ 0) :
    ∀ k : ℕ, |schwarzIter a b g₀ (k + 1)| < |schwarzIter a b g₀ k| := sorry

/-- SC.7 Field error bound: in sweep `k + 1`, the error on all of `Ω₁ = [0, b]` and on all of
`Ω₂ = [a, 1]` is bounded by `ρ^k |g₀|`. -/
theorem schwarz_field_error_bound (a b : ℝ) (h : OverlapValid a b) (g₀ : ℝ) (k : ℕ) :
    (∀ x, 0 ≤ x → x ≤ b → |harmonicLeft b (schwarzIter a b g₀ k) x| ≤
        schwarzRho a b ^ k * |g₀|) ∧
    (∀ x, a ≤ x → x ≤ 1 →
        |harmonicRight a (harmonicLeft b (schwarzIter a b g₀ k) a) x| ≤
          schwarzRho a b ^ k * |g₀|) := sorry

/-- SC.8 The Schwarz interface error falls below any positive tolerance after finitely many
sweeps. -/
theorem schwarz_error_eventually_below (a b : ℝ) (h : OverlapValid a b) (g₀ ε : ℝ)
    (hε : 0 < ε) : ∃ k : ℕ, |schwarzIter a b g₀ k| < ε := sorry

/-- SC.9 Widening the overlap by moving the right endpoint `b` outward strictly reduces `ρ`. -/
theorem schwarzRho_strictAnti_right (a b₁ b₂ : ℝ) (h₁ : OverlapValid a b₁)
    (h₂ : OverlapValid a b₂) (hb : b₁ < b₂) : schwarzRho a b₂ < schwarzRho a b₁ := sorry

/-- SC.10 Widening the overlap by moving the left endpoint `a` outward strictly reduces `ρ`. -/
theorem schwarzRho_strictMono_left (a₁ a₂ b : ℝ) (h₁ : OverlapValid a₁ b)
    (h₂ : OverlapValid a₂ b) (ha : a₁ < a₂) : schwarzRho a₁ b < schwarzRho a₂ b := sorry

/-- SC.11 Strict monotonicity in overlap width: a nested, strictly wider overlap
`[a₂, b₂] ⊇ [a₁, b₁]` with `b₂ - a₂ > b₁ - a₁` has a strictly smaller factor. -/
theorem schwarzRho_overlap_monotone (a₁ b₁ a₂ b₂ : ℝ) (h₁ : OverlapValid a₁ b₁)
    (h₂ : OverlapValid a₂ b₂) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hw : b₁ - a₁ < b₂ - a₂) :
    schwarzRho a₂ b₂ < schwarzRho a₁ b₁ := sorry

/-- SC.12 Zero overlap (`a = b`) gives `ρ = 1`: no contraction without overlap. -/
theorem schwarzRho_no_overlap (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : schwarzRho a a = 1 := sorry

/-- C5.1 Flow reversal: the actual interface flux is upstream-directed (`< 0`) while the
one-way breakout's design flux is downstream-directed (`> 0`). -/
theorem flow_reversal_flux_sign (K hU hT₀ hT xΓ : ℝ) (h : FlowReversalScenario K hU hT₀ hT xΓ) :
    reachFlux K hU hT < 0 ∧ 0 < reachFlux K hU hT₀ := sorry

/-- C5.2 Exact one-way interface stage error: `xΓ * (hT - hT₀)`. -/
theorem one_way_stage_error_exact (K hU hT₀ hT xΓ : ℝ)
    (h : FlowReversalScenario K hU hT₀ hT xΓ) :
    coupledInterfaceStage hU hT xΓ - oneWayInterfaceStage hU hT₀ xΓ = xΓ * (hT - hT₀) := sorry

/-- C5.3 Explicit positive lower bound on the one-way breakout stage error under flow reversal:
`0 < xΓ * (hT - hU) < |coupled - oneWay|`. -/
theorem one_way_stage_error_lower_bound (K hU hT₀ hT xΓ : ℝ)
    (h : FlowReversalScenario K hU hT₀ hT xΓ) :
    0 < xΓ * (hT - hU) ∧
      xΓ * (hT - hU) < |coupledInterfaceStage hU hT xΓ - oneWayInterfaceStage hU hT₀ xΓ| := sorry

/-- C5.4 Explicit counterexample: `K = 1`, `hU = 1`, design tailwater `hT₀ = 0`, actual
tailwater `hT = 2`, interface `xΓ = 1/2`. The interface flux reverses (`-1` vs design `+1`)
and the one-way breakout interface stage is wrong by `1` (`1/2` vs exact `3/2`). -/
theorem one_way_breakout_fails_explicit :
    ∃ K hU hT₀ hT xΓ : ℝ, FlowReversalScenario K hU hT₀ hT xΓ ∧
      reachFlux K hU hT = -1 ∧ reachFlux K hU hT₀ = 1 ∧
      coupledInterfaceStage hU hT xΓ = 3 / 2 ∧ oneWayInterfaceStage hU hT₀ xΓ = 1 / 2 ∧
      1 ≤ |coupledInterfaceStage hU hT xΓ - oneWayInterfaceStage hU hT₀ xΓ| := sorry

/-- C5.5 Iterated (overlapping Schwarz) coupling recovers what one-way breakout cannot: for any
overlap and any initial trace error `g₀`, finitely many Schwarz sweeps drive the Schwarz
interface trace error at `x = b` (`|schwarzIter a b g₀ k|`, and hence the reconstructed
two-subdomain field error everywhere via `SC.7`) below the one-way breakout's irreducible
flow-reversal stage error at physical cut `xΓ`. -/
theorem schwarz_beats_one_way_breakout (a b : ℝ) (hS : OverlapValid a b)
    (K hU hT₀ hT xΓ : ℝ) (hC : FlowReversalScenario K hU hT₀ hT xΓ) (g₀ : ℝ) :
    ∃ k : ℕ, |schwarzIter a b g₀ k| <
      |coupledInterfaceStage hU hT xΓ - oneWayInterfaceStage hU hT₀ xΓ| := sorry

end FloodLeanSubdomainInterface.SchwarzOverlapContraction
