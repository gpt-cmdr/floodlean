module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Spec `MuskingumPositivityCone` (L1)

Exact Muskingum recurrence with natural subreach count and consistent time units.
The coefficient on the new inflow is named `c0` here and C1 in HMS Commander.

## Abstraction & Placeholder Ledger

| Item | Kind | Source pointer | Standalone L1 boundary probe (compiled-engine L2 pending) |
| :--- | :--- | :--- | :--- |
| Fixed positive travel time and timestep, bounded weighting factor, exact arithmetic | abstract-input | `HmsBasinBuilder.compute_safe_muskingum_steps` | `probe_mk_coefficients` |
| Finite subreach interval, empty-cone warning, and capped fallback | skipped-branch | `HmsBasinBuilder.compute_safe_muskingum_steps` | `probe_mk_feasibility` |
| Prescribed inflows and initial outflow, without engine startup or clipping overrides | startup-override | `HmsBasinBuilder.write_basin_scaffold`, F-05 | `probe_mk_startup` |
| Single-subreach recurrence (`K_s = K / N`) rather than HEC-HMS's `N`-subreach cascade | skipped-branch | HEC-HMS TRM Muskingum cascade, `MK.13`–`MK.17` | `probe_mk_cascade` |
-/

@[expose] public section

noncomputable section

namespace FloodLeanHecHms.MuskingumPositivityCone

/-- Travel time per subreach. Physical uses require a positive count. -/
def subreach (K : ℝ) (N : ℕ) : ℝ := K / N

def denominator (K X dt : ℝ) (N : ℕ) : ℝ := 2 * subreach K N * (1 - X) + dt
def c0 (K X dt : ℝ) (N : ℕ) : ℝ := (dt - 2 * subreach K N * X) / denominator K X dt N
def c1 (K X dt : ℝ) (N : ℕ) : ℝ := (dt + 2 * subreach K N * X) / denominator K X dt N
def c2 (K X dt : ℝ) (N : ℕ) : ℝ := (2 * subreach K N * (1 - X) - dt) / denominator K X dt N

structure Physical (K X dt : ℝ) : Prop where
  travel_pos : 0 < K
  weight_nonneg : 0 ≤ X
  weight_le_half : X ≤ 1 / 2
  step_pos : 0 < dt

def coneLower (K X dt : ℝ) : ℝ := 2 * K * X / dt
def coneUpper (K X dt : ℝ) : ℝ := 2 * K * (1 - X) / dt

/-- The exact HEC-HMS 4.13 feasible set, written without divisions. -/
def feasible (K X dt : ℝ) : Set ℕ :=
  {N | 1 ≤ N ∧ N ≤ 100 ∧ 2 * K * X ≤ (N : ℝ) * dt ∧ (N : ℝ) * dt ≤ 2 * K * (1 - X)}

def lowerStep (K X dt : ℝ) : ℤ := max 1 ⌈coneLower K X dt⌉
def upperStep (K X dt : ℝ) : ℤ := min 100 ⌊coneUpper K X dt⌋

def routeStep (K X dt : ℝ) (N : ℕ) (newIn oldIn oldOut : ℝ) : ℝ :=
  c0 K X dt N * newIn + c1 K X dt N * oldIn + c2 K X dt N * oldOut

/-- Single-subreach Muskingum recurrence with subreach travel time `K / N`.
This models one subreach, not HEC-HMS's `N`-subreach cascade. -/
def routed (K X dt : ℝ) (N : ℕ) (inflow : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | t + 1 => routeStep K X dt N (inflow (t + 1)) (inflow t) (routed K X dt N inflow initial t)

structure RoutingInputs (inflow : ℕ → ℝ) (initial : ℝ) : Prop where
  inflow_nonneg : ∀ t, 0 ≤ inflow t
  initial_nonneg : 0 ≤ initial

def stepInflow (t : ℕ) : ℝ := if t = 0 then 0 else 1

end FloodLeanHecHms.MuskingumPositivityCone
