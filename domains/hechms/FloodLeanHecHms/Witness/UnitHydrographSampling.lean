module

public import FloodLeanHecHms.Proof.UnitHydrographSampling
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! Non-vacuity witnesses with two active hydrograph ordinates and a sampling boundary. -/

@[expose] public section

noncomputable section

namespace FloodLeanHecHms.UnitHydrographSampling

open Polynomial

def twoPulse : Series := C (1 / 3) + monomial 1 (2 / 3)

private theorem twoPulse_nonneg : NonnegativeOrdinates twoPulse := by
  constructor
  intro k
  simp only [twoPulse, coeff_add, coeff_C, coeff_monomial, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- Both ordinates are positive, so the witness exercises a nontrivial tail. -/
theorem nonnegative_ordinates_witness :
    ∃ u, NonnegativeOrdinates u ∧ 0 < u.coeff 0 ∧ 0 < u.coeff 1 := by
  exact ⟨twoPulse, twoPulse_nonneg, by norm_num [twoPulse, coeff_add, coeff_C, coeff_monomial, Finsupp.single_apply],
    by norm_num [twoPulse, coeff_add, coeff_C, coeff_monomial, Finsupp.single_apply]⟩

/-- The two unequal pulses sum to one. -/
theorem unit_volume_witness :
    ∃ u, UnitVolume u ∧ 0 < u.coeff 0 ∧ 0 < u.coeff 1 := by
  refine ⟨twoPulse, ⟨twoPulse_nonneg, ?_⟩, ?_, ?_⟩
  · norm_num [volume_eq_eval_one, twoPulse, eval_add, eval_monomial]
  · norm_num [twoPulse, coeff_add, coeff_C, coeff_monomial, Finsupp.single_apply]
  · norm_num [twoPulse, coeff_add, coeff_C, coeff_monomial, Finsupp.single_apply]

/-- Five-minute lag and timestep satisfy the physical timing domain and fail the gate. -/
theorem positive_timing_witness :
    ∃ dt lag, PositiveTiming dt lag ∧ ¬ samplingReady dt lag :=
  ⟨5, 5, ⟨by norm_num, by norm_num⟩, five_minute_undersampled.1⟩

end FloodLeanHecHms.UnitHydrographSampling
