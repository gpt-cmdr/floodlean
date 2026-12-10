module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

/-!
# Spec `FlowRoughnessElasticity` (Full Momentum Episode 45 flow-adjusted `n`-factor)

Formal specification of flow-adjusted roughness `n(Q) = n₀ · f(Q)` under Manning friction. At a
fixed depth and friction slope the steady balance reads `G(Q) := Q · f(Q) = K₀(h) · √S_f`, so a
discharge is recovered uniquely from `(h, S_f)` only where `G` is strictly increasing. The
roughness-flow elasticity is `ε(Q) = Q · f'(Q) / f(Q)`.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `FlowRoughnessElasticity`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| `f : ℝ → ℝ` with `HasDerivAt f f' Q` (smooth or one-segment-at-a-time roughness factor) | abstract-input | HEC-RAS 6.6+ Flow Roughness Factor table (2D Calibration Regions; 1D cross sections) | `probe_elasticity_identity_finite_difference` |
| `ep45Factor` (piecewise-linear interpolation of the Episode 45 demo table on `[0, 2]`; extrapolation beyond the last knot not modelled) | abstract-input | Full Momentum Ep. 45 demo table `{(0, 4.0), (1.0, 1.0), (2.0, 0.5)}` | `probe_ep45_table_exact_sweep` |
| Kinks at interior table knots (no two-sided derivative at `Q = 1`) | skipped-branch | Piecewise-linear table interpolation | `probe_lagged_flow_fixed_point_runaway` |
| Regional outflow `Q_out = Σ max(0, Q_e · n̂_e)` replaced by a scalar `Q` (reversing-flow kink, Control `C5`) | skipped-branch | HEC-RAS manual (calibration-region perimeter outflow lookup) | `probe_c5_perimeter_outflow_kink` |
| Strict positivity `0 < f Q` (Lean's `x / 0 = 0` is not a hydraulic guard, Control `C3`) | startup-override | Roughness-factor table validation | `probe_c3_zero_factor_guard` |
| Exact real arithmetic instead of IEEE-754 `f32` table interpolation (fold detection under rounding, Control `C6`) | abstract-input | Solver `f32` roughness storage | `probe_c6_f32_fold_detection` |
| Native lag/update rule for the factor (previous step, Picard outer iteration or implicit) | skipped-branch | Native HEC-RAS 7.0.2 2D solver (unprobed) | `probe_lagged_flow_fixed_point_runaway` |
-/

@[expose] public section

noncomputable section

namespace FloodLeanEp45FlowRoughness.FlowRoughnessElasticity

/-- Steady friction-conveyance balance map `G(Q) = Q · f(Q)`. -/
def balanceMap (f : ℝ → ℝ) (Q : ℝ) : ℝ :=
  Q * f Q

/-- Roughness-flow elasticity `ε = Q · f' / f(Q)` for a derivative value `f'` at `Q`. -/
def elasticity (f : ℝ → ℝ) (f' Q : ℝ) : ℝ :=
  Q * f' / f Q

/-- Affine roughness segment `f(Q) = fᵢ + s · (Q - Qᵢ)` between two table knots. -/
def affineSeg (fi s Qi : ℝ) (Q : ℝ) : ℝ :=
  fi + s * (Q - Qi)

/-- Lagged (Picard) discharge update `Q_{k+1} = C / f(Q_k)`. -/
def laggedFlowMap (f : ℝ → ℝ) (C Q : ℝ) : ℝ :=
  C / f Q

/-- Piecewise-linear interpolation of the Full Momentum Episode 45 demo table
`{(0, 4.0), (1.0, 1.0), (2.0, 0.5)}` on `[0, 2]`. -/
def ep45Factor (Q : ℝ) : ℝ :=
  if Q ≤ 1 then 4 - 3 * Q else 3 / 2 - Q / 2

/-- Pointwise validity: `f` is differentiable at `Q` with derivative `f'` and `f Q > 0`. -/
structure ElasticityPointValid (f : ℝ → ℝ) (f' Q : ℝ) : Prop where
  hDeriv : HasDerivAt f f' Q
  hPos : 0 < f Q

/-- Interval validity on `[a, b]`: differentiable, positive, and elasticity strictly above `-1`. -/
structure ElasticityIntervalValid (f f' : ℝ → ℝ) (a b : ℝ) : Prop where
  hDeriv : ∀ Q ∈ Set.Icc a b, HasDerivAt f (f' Q) Q
  hPos : ∀ Q ∈ Set.Icc a b, 0 < f Q
  hElast : ∀ Q ∈ Set.Icc a b, -1 < elasticity f (f' Q) Q

/-- A physical decreasing-roughness table segment `[Qᵢ, Qⱼ]` with slope `s < 0`. -/
structure AffineSegmentValid (fi s Qi Qj : ℝ) : Prop where
  hSlope : s < 0
  hOrder : Qi < Qj
  hNonneg : 0 ≤ Qi
  hPosEnd : 0 < affineSeg fi s Qi Qj

/-- A positive fixed point `Q* = C / f(Q*)` of the lagged discharge update. -/
structure LaggedFlowValid (f : ℝ → ℝ) (f' C Qs : ℝ) : Prop where
  hDeriv : HasDerivAt f f' Qs
  hPos : 0 < f Qs
  hFixed : C = Qs * f Qs

end FloodLeanEp45FlowRoughness.FlowRoughnessElasticity
