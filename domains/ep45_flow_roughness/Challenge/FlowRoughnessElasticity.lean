module

public import FloodLeanEp45FlowRoughness.Spec.FlowRoughnessElasticity

/-! Frozen challenge statements for `FlowRoughnessElasticity`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanEp45FlowRoughness.FlowRoughnessElasticity

/-- FR.1 Product rule in elasticity form: `G'(Q) = f(Q) · (1 + ε_{f,Q})`. -/
theorem balanceMap_hasDerivAt (f : ℝ → ℝ) (f' Q : ℝ) (h : ElasticityPointValid f f' Q) :
    HasDerivAt (balanceMap f) (f Q * (1 + elasticity f f' Q)) Q := sorry

/-- FR.2 Sign criterion: for `f(Q) > 0`, `f(Q) · (1 + ε) > 0 ↔ ε > -1`. -/
theorem balanceMap_deriv_pos_iff (f : ℝ → ℝ) (f' Q : ℝ) (hPos : 0 < f Q) :
    0 < f Q * (1 + elasticity f f' Q) ↔ -1 < elasticity f f' Q := sorry

/-- FR.3 Flow-roughness elasticity criterion: `G'(Q) > 0 ↔ ε_{f,Q} > -1`. -/
theorem balanceMap_deriv_pos_iff_elasticity (f : ℝ → ℝ) (f' Q : ℝ)
    (h : ElasticityPointValid f f' Q) :
    0 < deriv (balanceMap f) Q ↔ -1 < elasticity f f' Q := sorry

/-- FR.4 Interval form: `ε > -1` throughout `[a, b]` makes `G` strictly increasing there, so at
most one discharge in `[a, b]` solves the balance for a given `(h, S_f)`. -/
theorem balanceMap_strictMonoOn_of_elasticity (f f' : ℝ → ℝ) (a b : ℝ)
    (h : ElasticityIntervalValid f f' a b) :
    StrictMonoOn (balanceMap f) (Set.Icc a b) := sorry

/-- FR.5a An affine table segment has derivative `s` everywhere. -/
theorem affineSeg_hasDerivAt (fi s Qi Q : ℝ) : HasDerivAt (affineSeg fi s Qi) s Q := sorry

/-- FR.5b Exact segment identity `G(Q₂) - G(Q₁) = (Q₂ - Q₁)(fᵢ - s Qᵢ + s (Q₁ + Q₂))`. -/
theorem affineSeg_balance_sub (fi s Qi Q₁ Q₂ : ℝ) :
    balanceMap (affineSeg fi s Qi) Q₂ - balanceMap (affineSeg fi s Qi) Q₁ =
      (Q₂ - Q₁) * (fi - s * Qi + s * (Q₁ + Q₂)) := sorry

/-- FR.6 Sharp piecewise-linear criterion: on a decreasing segment `[Qᵢ, Qⱼ]` the balance map is
strictly increasing iff `fᵢ - s Qᵢ + 2 s Qⱼ ≥ 0` (equality still strictly increasing). -/
theorem affineSeg_strictMonoOn_iff (fi s Qi Qj : ℝ) (h : AffineSegmentValid fi s Qi Qj) :
    StrictMonoOn (balanceMap (affineSeg fi s Qi)) (Set.Icc Qi Qj) ↔
      0 ≤ fi - s * Qi + 2 * s * Qj := sorry

/-- FR.6b The segment criterion is the left-limit elasticity criterion at the right knot:
`fᵢ - s Qᵢ + 2 s Qⱼ ≥ 0 ↔ ε_{f,Q}(Qⱼ⁻) ≥ -1`. -/
theorem affineSeg_criterion_iff_elasticity (fi s Qi Qj : ℝ) (h : AffineSegmentValid fi s Qi Qj) :
    0 ≤ fi - s * Qi + 2 * s * Qj ↔ -1 ≤ elasticity (affineSeg fi s Qi) s Qj := sorry

/-- FR.7 Lagged (Picard) discharge update `Q_{k+1} = C / f(Q_k)` has multiplier `-ε_{f,Q}` at a
fixed point, so `ε < -1` gives runaway (`λ > 1`). -/
theorem laggedFlowMap_hasDerivAt (f : ℝ → ℝ) (f' C Qs : ℝ) (h : LaggedFlowValid f f' C Qs) :
    HasDerivAt (laggedFlowMap f C) (-elasticity f f' Qs) Qs := sorry

/-- C4.1 Episode 45 demo table knots: `f(0) = 4`, `f(1) = 1`, `f(2) = 1/2`. -/
theorem ep45Factor_knots : ep45Factor 0 = 4 ∧ ep45Factor 1 = 1 ∧ ep45Factor 2 = 1 / 2 := sorry

/-- C4.2 The Episode 45 factor is a strictly positive roughness multiplier on `[0, 2]`. -/
theorem ep45Factor_pos : ∀ Q ∈ Set.Icc (0 : ℝ) 2, 0 < ep45Factor Q := sorry

/-- C4.3 The Episode 45 factor is the two affine segments `4 - 3 Q` on `[0, 1]` and
`1 - (Q - 1) / 2` on `[1, 2]`. -/
theorem ep45Factor_eq_affineSeg :
    (∀ Q ∈ Set.Icc (0 : ℝ) 1, ep45Factor Q = affineSeg 4 (-3) 0 Q) ∧
      (∀ Q ∈ Set.Icc (1 : ℝ) 2, ep45Factor Q = affineSeg 1 (-(1 / 2)) 1 Q) := sorry

/-- C4.4 Three distinct discharges `1/3`, `1`, `2` satisfy the same steady balance `G = 1`. -/
theorem ep45_three_discharges :
    balanceMap ep45Factor (1 / 3) = 1 ∧ balanceMap ep45Factor 1 = 1 ∧
      balanceMap ep45Factor 2 = 1 := sorry

/-- C4.5 Interior peak `G(2/3) = 4/3` of the first segment. -/
theorem ep45_balance_peak : balanceMap ep45Factor (2 / 3) = 4 / 3 := sorry

/-- C4.6 Non-injectivity on `[0, 2]`: `G(1) = G(2)` with `1 ≠ 2`. -/
theorem ep45_balance_not_injOn : ¬ Set.InjOn (balanceMap ep45Factor) (Set.Icc 0 2) := sorry

/-- C4.7 Non-monotonicity on `[0, 2]`: `2/3 ≤ 1` but `G(2/3) = 4/3 > 1 = G(1)`. -/
theorem ep45_balance_not_monotoneOn : ¬ MonotoneOn (balanceMap ep45Factor) (Set.Icc 0 2) := sorry

/-- C4.8 Both Episode 45 segments fail the sharp criterion (`-2 < 0` and `-1/2 < 0`), so neither
segment's balance map is strictly increasing. -/
theorem ep45_segments_not_strictMonoOn :
    ¬ StrictMonoOn (balanceMap (affineSeg 4 (-3) 0)) (Set.Icc 0 1) ∧
      ¬ StrictMonoOn (balanceMap (affineSeg 1 (-(1 / 2)) 1)) (Set.Icc 1 2) := sorry

/-- C4.9 At `Q = 9/10` the Episode 45 factor has `f' = -3` and elasticity
`ε = -27/13 < -1`, so `G'(9/10) = -7/5 < 0`. -/
theorem ep45_elasticity_lt_neg_one :
    HasDerivAt ep45Factor (-3) (9 / 10) ∧ elasticity ep45Factor (-3) (9 / 10) < -1 ∧
      deriv (balanceMap ep45Factor) (9 / 10) < 0 := sorry

/-- C4.10 Affine-extension runaway at `Q* = 2` (`C = 1`): because `ep45Factor` continues affinely
as `3/2 - Q/2` for `Q > 2`, it has two-sided derivative `f'(2) = -1/2` and elasticity `-2`, giving
two-sided lagged multiplier `+2`. For a table clamped to `f(Q) = 1/2` beyond `Q = 2`, `+2` is the
left-sided multiplier (right-sided slope is `0`; overshoot clamps back to `2`). -/
theorem ep45_lagged_runaway_at_two :
    HasDerivAt ep45Factor (-(1 / 2)) 2 ∧ HasDerivAt (laggedFlowMap ep45Factor 1) 2 2 := sorry

end FloodLeanEp45FlowRoughness.FlowRoughnessElasticity
