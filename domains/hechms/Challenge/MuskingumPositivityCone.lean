module

public import FloodLeanHecHms.Spec.MuskingumPositivityCone

/-! Frozen L1 statements for `MuskingumPositivityCone`.
Each intentional challenge hole has a corresponding theorem in the Solution library. -/

set_option warn.sorry false

@[expose] public section

namespace FloodLeanHecHms.MuskingumPositivityCone

/-- MK.1 The three routing weights sum to one. -/
theorem coefficient_sum (K X dt : ℝ) (N : ℕ) (hD : denominator K X dt N ≠ 0) :
    c0 K X dt N + c1 K X dt N + c2 K X dt N = 1 := sorry

/-- MK.2 Physical inputs and a positive count give a positive denominator. -/
theorem denominator_pos {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N) :
    0 < denominator K X dt N := sorry

/-- MK.3 The new-inflow weight gives the exact lower bound on the count. -/
theorem c0_nonneg_iff {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N) :
    0 ≤ c0 K X dt N ↔ coneLower K X dt ≤ (N : ℝ) := sorry

/-- MK.4 The old-inflow weight is strictly positive on physical inputs. -/
theorem c1_pos {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N) :
    0 < c1 K X dt N := sorry

/-- MK.5 The old-outflow weight gives the exact upper bound on the count. -/
theorem c2_nonneg_iff {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N) :
    0 ≤ c2 K X dt N ↔ (N : ℝ) ≤ coneUpper K X dt := sorry

/-- MK.6 The interval characterizes simultaneous non-negativity of all three weights. -/
theorem positivity_cone {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N) :
    (0 ≤ c0 K X dt N ∧ 0 ≤ c1 K X dt N ∧ 0 ≤ c2 K X dt N) ↔
      coneLower K X dt ≤ (N : ℝ) ∧ (N : ℝ) ≤ coneUpper K X dt := sorry

/-- MK.7 Feasible natural counts are exactly the integers in the capped interval. -/
theorem mem_feasible_iff {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) :
    N ∈ feasible K X dt ↔ lowerStep K X dt ≤ (N : ℤ) ∧ (N : ℤ) ≤ upperStep K X dt := sorry

/-- MK.8 The lower endpoint certifies a count whenever the interval is nonempty. -/
theorem lower_endpoint_feasible {K X dt : ℝ} (h : Physical K X dt)
    (hn : lowerStep K X dt ≤ upperStep K X dt) :
    (lowerStep K X dt).toNat ∈ feasible K X dt := sorry

/-- MK.9 The capped feasible set is nonempty exactly when its endpoints are ordered. -/
theorem feasible_iff {K X dt : ℝ} (h : Physical K X dt) :
    (feasible K X dt).Nonempty ↔ lowerStep K X dt ≤ upperStep K X dt := sorry

/-- MK.10 A lower cone bound above 100 makes the gate infeasible. -/
theorem infeasible_above_cap {K X dt : ℝ} (h : Physical K X dt)
    (hcap : 100 < coneLower K X dt) : ¬ (feasible K X dt).Nonempty := sorry

/-- MK.11 Each routing step lies between the minimum and maximum of its three inputs. -/
theorem route_step_bounds {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N)
    (hw : 0 ≤ c0 K X dt N ∧ 0 ≤ c1 K X dt N ∧ 0 ≤ c2 K X dt N)
    (a b c : ℝ) :
    min a (min b c) ≤ routeStep K X dt N a b c ∧
      routeStep K X dt N a b c ≤ max a (max b c) := sorry

/-- MK.12 Non-negative inflows and initial outflow give non-negative outflow at every step. -/
theorem routed_nonneg {K X dt : ℝ} {N : ℕ} {I : ℕ → ℝ} {initial : ℝ}
    (hw : 0 ≤ c0 K X dt N ∧ 0 ≤ c1 K X dt N ∧ 0 ≤ c2 K X dt N)
    (hi : RoutingInputs I initial) (t : ℕ) : 0 ≤ routed K X dt N I initial t := sorry

/-- MK.13 Every successor outflow is bounded by its local maximum when the gate passes. -/
theorem feasible_no_overshoot {K X dt : ℝ} {N : ℕ} (h : Physical K X dt)
    (hN : N ∈ feasible K X dt) (I : ℕ → ℝ) (initial : ℝ) (t : ℕ) :
    routed K X dt N I initial (t + 1) ≤ max (I (t + 1)) (max (I t) (routed K X dt N I initial t)) := sorry

/-- MK.14 At K = 1 hour the old count five passes the five-minute gate. -/
theorem one_hour_default_feasible : 5 ∈ feasible 1 (1 / 5) (1 / 12) := sorry

/-- MK.15 At K = 2 hours the old count five gives negative weight and negative step outflow. -/
theorem two_hour_default_negative :
    c0 2 (1 / 5) (1 / 12) 5 = -23 / 217 ∧
      routed 2 (1 / 5) (1 / 12) 5 stepInflow 0 1 = -23 / 217 ∧
      c0 2 (1 / 5) (1 / 12) 5 < 0 ∧ routed 2 (1 / 5) (1 / 12) 5 stepInflow 0 1 < 0 := sorry

/-- MK.16 At K = 2 hours the exact repair interval is 10 through 38. -/
theorem two_hour_feasible_interval (N : ℕ) :
    N ∈ feasible 2 (1 / 5) (1 / 12) ↔ 10 ≤ N ∧ N ≤ 38 := sorry

/-- MK.17 At K = 1 hour the full feasible interval is 5 through 19. -/
theorem one_hour_feasible_interval (N : ℕ) :
    N ∈ feasible 1 (1 / 5) (1 / 12) ↔ 5 ≤ N ∧ N ≤ 19 := sorry

end FloodLeanHecHms.MuskingumPositivityCone
