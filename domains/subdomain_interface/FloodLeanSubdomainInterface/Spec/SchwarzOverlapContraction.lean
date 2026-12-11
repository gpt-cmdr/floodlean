module

public import Mathlib.Tactic

/-!
# Spec `SchwarzOverlapContraction` (alternating Schwarz overlap factor and `C5` flow reversal)

Formal specification of the classical alternating (multiplicative) Schwarz method
(Schwarz 1870; Lions 1988, "On the Schwarz alternating method I") for the 1D model problem
`-e'' = 0` on `(0, 1)` with homogeneous Dirichlet data, which is the error equation of a
linear diffusive-wave / elliptic stage problem. The subdomains are `Ω₁ = (0, b)` and
`Ω₂ = (a, 1)` with overlap `(a, b)`, `0 < a < b < 1`.

* `harmonicLeft b g x = g * (x / b)` is the harmonic (linear) error on `Ω₁` with `e(0) = 0`,
  `e(b) = g`.
* `harmonicRight a g x = g * ((1 - x) / (1 - a))` is the harmonic error on `Ω₂` with
  `e(1) = 0`, `e(a) = g`.
* One alternating sweep maps the interface trace `g` (error at `x = b`) to
  `schwarzSweep a b g = harmonicRight a (harmonicLeft b g a) b`.
* `schwarzRho a b = a * (1 - b) / (b * (1 - a))` is the contraction factor.

`C5` flow-reversal / backwater control: a steady linear diffusive-wave reach `x ∈ [0, 1]` with
upstream stage `hU` and downstream tailwater `hT` has exact interface stage
`coupledInterfaceStage hU hT xΓ = hU + (hT - hU) * xΓ` at `x = xΓ` and interface flux
`K * (hU - hT)` (positive = downstream). A one-way (non-iterated) breakout freezes the
tailwater at its design value `hT₀` and never feeds the actual tailwater back upstream.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `SchwarzOverlapContraction`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| 1D linear (Laplace) error equation with exact subdomain solves; 2D geometry, nonlinear diffusive-wave conductance, and inexact inner solves NOT modelled | abstract-input | Alternating Schwarz subdomain iteration (model-level; Lions 1988) | `probe_sc_discrete_schwarz_rate_exact` (standalone L1 model probe; compiled-engine L2 pending) |
| Overlap endpoints `0 < a < b < 1` (zero overlap `a = b` gives `ρ = 1`, no contraction) | abstract-input | Overlap width choice (model-level) | `probe_sc_overlap_width_sweep` (standalone L1 model probe; compiled-engine L2 pending) |
| Nonlinear diffusive-wave conductance `K(h)` (contraction factor no longer exactly `ρ`) | skipped-branch | Nonlinear diffusive-wave subdomain iteration (model-level) | `probe_sc_nonlinear_diffusive_wave_rate` (standalone L1 model probe; compiled-engine L2 pending) |
| `C5` steady linear stage profile, uniform conductance `K`, interface at `xΓ ∈ (0, 1)`, design tailwater `hT₀` frozen by the one-way breakout | abstract-input / startup-override | One-way breakout tailwater assumption (model-level) | `probe_c5_flow_reversal_backwater_counterexample` (standalone L1 model probe; compiled-engine L2 pending) |
-/

@[expose] public section

noncomputable section

namespace FloodLeanSubdomainInterface.SchwarzOverlapContraction

/-- Alternating Schwarz contraction factor `ρ = a (1 - b) / (b (1 - a))`. -/
def schwarzRho (a b : ℝ) : ℝ :=
  a * (1 - b) / (b * (1 - a))

/-- Harmonic error on `Ω₁ = (0, b)` with `e(0) = 0` and `e(b) = g`. -/
def harmonicLeft (b g x : ℝ) : ℝ :=
  g * (x / b)

/-- Harmonic error on `Ω₂ = (a, 1)` with `e(1) = 0` and `e(a) = g`. -/
def harmonicRight (a g x : ℝ) : ℝ :=
  g * ((1 - x) / (1 - a))

/-- One alternating Schwarz sweep acting on the interface trace `g` at `x = b`:
solve on `Ω₁` with data `g`, read the trace at `x = a`, solve on `Ω₂`, read the trace at `x = b`. -/
def schwarzSweep (a b g : ℝ) : ℝ :=
  harmonicRight a (harmonicLeft b g a) b

/-- Interface traces of the alternating Schwarz iteration started from `g₀`. -/
def schwarzIter (a b g₀ : ℝ) : ℕ → ℝ
  | 0 => g₀
  | k + 1 => schwarzSweep a b (schwarzIter a b g₀ k)

/-- Validity bundle for a genuinely overlapping two-subdomain split `0 < a < b < 1`. -/
structure OverlapValid (a b : ℝ) : Prop where
  hA : 0 < a
  hAB : a < b
  hB : b < 1

/-- `C5`: exact steady interface stage at `x = xΓ` of the coupled linear reach. -/
def coupledInterfaceStage (hU hT xΓ : ℝ) : ℝ :=
  hU + (hT - hU) * xΓ

/-- `C5`: interface stage of the one-way breakout, computed with the frozen design tailwater
`hT₀` (the actual tailwater is never fed back upstream). -/
def oneWayInterfaceStage (hU hT₀ xΓ : ℝ) : ℝ :=
  coupledInterfaceStage hU hT₀ xΓ

/-- `C5`: steady interface flux `K * (hU - hT)` (positive = downstream-directed). -/
def reachFlux (K hU hT : ℝ) : ℝ :=
  K * (hU - hT)

/-- Validity bundle for the `C5` flow-reversal / backwater scenario: positive conductance,
interior interface `0 < xΓ < 1`, a design tailwater below the upstream stage (downstream-directed
design flux), and an actual tailwater above the upstream stage (reversed interface flux). -/
structure FlowReversalScenario (K hU hT₀ hT xΓ : ℝ) : Prop where
  hK : 0 < K
  hXPos : 0 < xΓ
  hXLtOne : xΓ < 1
  hDesign : hT₀ < hU
  hReversal : hU < hT

end FloodLeanSubdomainInterface.SchwarzOverlapContraction
