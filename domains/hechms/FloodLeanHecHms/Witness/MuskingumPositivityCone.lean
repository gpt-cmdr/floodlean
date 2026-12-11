module

public import FloodLeanHecHms.Proof.MuskingumPositivityCone
import Mathlib.Tactic

/-! Non-vacuity witnesses for the routing parameter and startup bundles. -/

@[expose] public section

namespace FloodLeanHecHms.MuskingumPositivityCone

/-- The two-hour reach has a nonempty cone, but the legacy count is unsafe. -/
theorem physical_witness :
    ∃ K X dt, Physical K X dt ∧ 10 ∈ feasible K X dt ∧ c0 K X dt 5 < 0 := by
  exact ⟨2, 1 / 5, 1 / 12, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    (two_hour_feasible_interval 10).mpr (by decide), two_hour_default_negative.2.2.1⟩

/-- Dry initial outflow and a positive next inflow realize the startup bundle. -/
theorem routing_inputs_witness :
    ∃ I initial, RoutingInputs I initial ∧ I 0 = 0 ∧ I 1 = 1 := by
  refine ⟨stepInflow, 0, ⟨fun t => ?_, le_rfl⟩, by simp [stepInflow], by simp [stepInflow]⟩
  unfold stepInflow
  split <;> norm_num

end FloodLeanHecHms.MuskingumPositivityCone
