module

public import FloodLeanHecHms.Spec.MuskingumPositivityCone
import Mathlib.Tactic

/-!
Proof plan — L1 MK.1–MK.17
Strategy: clear the positive denominators, cast the interval endpoints through ceiling and floor,
and apply the normalized non-negative coefficients at each step of the recurrence.
Lemmas: MK.1–MK.17 (proved); supporting positive-count and numerator bounds (proved).
first_unjustified_step: `routed` models a single subreach (`K_s = K/N`) rather than HEC-HMS's `N`-subreach cascade, and parity with compiled routing startup, warnings, and clipping is pending.
Paired magnitude probes: `probe_mk_coefficients`, `probe_mk_feasibility`, `probe_mk_startup`, `probe_mk_cascade`.
-/

@[expose] public section

namespace FloodLeanHecHms.MuskingumPositivityCone

private theorem count_pos {N : ℕ} (hN : 1 ≤ N) : 0 < (N : ℝ) := by exact_mod_cast hN

/-- MK.1 The three routing weights sum to one. -/
theorem coefficient_sum (K X dt : ℝ) (N : ℕ) (hD : denominator K X dt N ≠ 0) :
    c0 K X dt N + c1 K X dt N + c2 K X dt N = 1 := by
  unfold c0 c1 c2
  rw [← add_div, ← add_div, div_eq_iff hD]
  unfold denominator
  ring

/-- MK.2 Physical inputs and a positive count give a positive denominator. -/
theorem denominator_pos {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N) :
    0 < denominator K X dt N := by
  have hx := h.weight_le_half
  have hs : 0 ≤ subreach K N := div_nonneg h.travel_pos.le (count_pos hN).le
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (by linarith)) h.step_pos

/-- MK.3 The new-inflow weight gives the exact lower bound on the count. -/
theorem c0_nonneg_iff {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N) :
    0 ≤ c0 K X dt N ↔ coneLower K X dt ≤ (N : ℝ) := by
  rw [c0, le_div_iff₀ (denominator_pos h hN), zero_mul, sub_nonneg, coneLower,
    div_le_iff₀ h.step_pos, subreach, ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_iff₀ (count_pos hN), mul_comm dt]

/-- MK.4 The old-inflow weight is strictly positive on physical inputs. -/
theorem c1_pos {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N) :
    0 < c1 K X dt N := by
  have hs : 0 ≤ subreach K N := div_nonneg h.travel_pos.le (count_pos hN).le
  exact div_pos (add_pos_of_pos_of_nonneg h.step_pos (mul_nonneg (by positivity) h.weight_nonneg))
    (denominator_pos h hN)

/-- MK.5 The old-outflow weight gives the exact upper bound on the count. -/
theorem c2_nonneg_iff {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N) :
    0 ≤ c2 K X dt N ↔ (N : ℝ) ≤ coneUpper K X dt := by
  rw [c2, le_div_iff₀ (denominator_pos h hN), zero_mul, sub_nonneg, coneUpper,
    le_div_iff₀ h.step_pos, subreach, ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ (count_pos hN), mul_comm dt]

/-- MK.6 The interval characterizes simultaneous non-negativity of all three weights. -/
theorem positivity_cone {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N) :
    (0 ≤ c0 K X dt N ∧ 0 ≤ c1 K X dt N ∧ 0 ≤ c2 K X dt N) ↔
      coneLower K X dt ≤ (N : ℝ) ∧ (N : ℝ) ≤ coneUpper K X dt := by
  simp only [c0_nonneg_iff h hN, (c1_pos h hN).le, true_and, c2_nonneg_iff h hN]

/-- MK.7 Feasible natural counts are exactly the integers in the capped interval. -/
theorem mem_feasible_iff {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) :
    N ∈ feasible K X dt ↔ lowerStep K X dt ≤ (N : ℤ) ∧ (N : ℤ) ≤ upperStep K X dt := by
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  rw [lowerStep, upperStep, max_le_iff, le_min_iff, Int.ceil_le, Int.le_floor]
  push_cast
  rw [coneLower, coneUpper, div_le_iff₀ h.step_pos, le_div_iff₀ h.step_pos]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨by exact_mod_cast a, c⟩, by exact_mod_cast b, d⟩
  · rintro ⟨⟨a, c⟩, b, d⟩
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, c, d⟩

/-- MK.8 The lower endpoint certifies a count whenever the interval is nonempty. -/
theorem lower_endpoint_feasible {K X dt : ℝ} (h : Physical K X dt)
    (hn : lowerStep K X dt ≤ upperStep K X dt) :
    (lowerStep K X dt).toNat ∈ feasible K X dt := by
  have hlo : 0 ≤ lowerStep K X dt := zero_le_one.trans (le_max_left _ _)
  rw [mem_feasible_iff h, Int.toNat_of_nonneg hlo]
  exact ⟨le_rfl, hn⟩

/-- MK.9 The capped feasible set is nonempty exactly when its endpoints are ordered. -/
theorem feasible_iff {K X dt : ℝ} (h : Physical K X dt) :
    (feasible K X dt).Nonempty ↔ lowerStep K X dt ≤ upperStep K X dt :=
  ⟨fun ⟨_, hn⟩ => ((mem_feasible_iff h).mp hn).1.trans ((mem_feasible_iff h).mp hn).2,
    fun hn => ⟨_, lower_endpoint_feasible h hn⟩⟩

/-- MK.10 A lower cone bound above 100 makes the gate infeasible. -/
theorem infeasible_above_cap {K X dt : ℝ} (h : Physical K X dt)
    (hcap : 100 < coneLower K X dt) : ¬ (feasible K X dt).Nonempty := by
  rintro ⟨N, hN⟩
  change 1 ≤ N ∧ N ≤ 100 ∧ _ ∧ _ at hN
  have hNcap : (N : ℝ) ≤ 100 := by exact_mod_cast hN.2.1
  exact (hcap.trans_le ((div_le_iff₀ h.step_pos).mpr hN.2.2.1)).not_ge hNcap

private theorem feasible_weights {K X dt : ℝ} {N : ℕ} (h : Physical K X dt)
    (hN : N ∈ feasible K X dt) : 0 ≤ c0 K X dt N ∧ 0 ≤ c1 K X dt N ∧ 0 ≤ c2 K X dt N := by
  change 1 ≤ N ∧ N ≤ 100 ∧ _ ∧ _ at hN
  exact (positivity_cone h hN.1).mpr
    ⟨(div_le_iff₀ h.step_pos).mpr hN.2.2.1, (le_div_iff₀ h.step_pos).mpr hN.2.2.2⟩

/-- MK.11 Each routing step lies between the minimum and maximum of its three inputs. -/
theorem route_step_bounds {K X dt : ℝ} {N : ℕ} (h : Physical K X dt) (hN : 1 ≤ N)
    (hw : 0 ≤ c0 K X dt N ∧ 0 ≤ c1 K X dt N ∧ 0 ≤ c2 K X dt N)
    (a b c : ℝ) :
    min a (min b c) ≤ routeStep K X dt N a b c ∧
      routeStep K X dt N a b c ≤ max a (max b c) := by
  have hsum := coefficient_sum K X dt N (denominator_pos h hN).ne'
  obtain ⟨h0, h1, h2⟩ := hw
  unfold routeStep
  constructor
  · calc
      min a (min b c) = (c0 K X dt N + c1 K X dt N + c2 K X dt N) * min a (min b c) := by rw [hsum, one_mul]
      _ ≤ _ := by
        rw [add_mul, add_mul]
        gcongr
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
  · calc
      _ ≤ (c0 K X dt N + c1 K X dt N + c2 K X dt N) * max a (max b c) := by
        rw [add_mul, add_mul]
        gcongr
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      _ = _ := by rw [hsum, one_mul]

/-- MK.12 Non-negative inflows and initial outflow give non-negative outflow at every step. -/
theorem routed_nonneg {K X dt : ℝ} {N : ℕ} {I : ℕ → ℝ} {initial : ℝ}
    (hw : 0 ≤ c0 K X dt N ∧ 0 ≤ c1 K X dt N ∧ 0 ≤ c2 K X dt N)
    (hi : RoutingInputs I initial) (t : ℕ) : 0 ≤ routed K X dt N I initial t := by
  obtain ⟨h0, h1, h2⟩ := hw
  induction t with
  | zero => exact hi.initial_nonneg
  | succ t ih =>
    exact add_nonneg (add_nonneg (mul_nonneg h0 (hi.inflow_nonneg _))
      (mul_nonneg h1 (hi.inflow_nonneg _))) (mul_nonneg h2 ih)

/-- MK.13 Every successor outflow is bounded by its local maximum when the gate passes. -/
theorem feasible_no_overshoot {K X dt : ℝ} {N : ℕ} (h : Physical K X dt)
    (hN : N ∈ feasible K X dt) (I : ℕ → ℝ) (initial : ℝ) (t : ℕ) :
    routed K X dt N I initial (t + 1) ≤ max (I (t + 1)) (max (I t) (routed K X dt N I initial t)) :=
  (route_step_bounds h (show 1 ≤ N from hN.1) (feasible_weights h hN) _ _ _).2

/-- MK.14 At K = 1 hour the old count five passes the five-minute gate. -/
theorem one_hour_default_feasible : 5 ∈ feasible 1 (1 / 5) (1 / 12) := by
  norm_num [feasible]

/-- MK.15 At K = 2 hours the old count five gives negative weight and negative step outflow. -/
theorem two_hour_default_negative :
    c0 2 (1 / 5) (1 / 12) 5 = -23 / 217 ∧
      routed 2 (1 / 5) (1 / 12) 5 stepInflow 0 1 = -23 / 217 ∧
      c0 2 (1 / 5) (1 / 12) 5 < 0 ∧ routed 2 (1 / 5) (1 / 12) 5 stepInflow 0 1 < 0 := by
  norm_num [c0, c1, c2, denominator, subreach, routed, stepInflow, routeStep]

/-- MK.16 At K = 2 hours the exact repair interval is 10 through 38. -/
theorem two_hour_feasible_interval (N : ℕ) :
    N ∈ feasible 2 (1 / 5) (1 / 12) ↔ 10 ≤ N ∧ N ≤ 38 := by
  have h : Physical 2 (1 / 5) (1 / 12) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [mem_feasible_iff h]
  norm_num [lowerStep, upperStep, coneLower, coneUpper]

/-- MK.17 At K = 1 hour the full feasible interval is 5 through 19. -/
theorem one_hour_feasible_interval (N : ℕ) :
    N ∈ feasible 1 (1 / 5) (1 / 12) ↔ 5 ≤ N ∧ N ≤ 19 := by
  have h : Physical 1 (1 / 5) (1 / 12) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [mem_feasible_iff h]
  norm_num [lowerStep, upperStep, coneLower, coneUpper]

end FloodLeanHecHms.MuskingumPositivityCone
