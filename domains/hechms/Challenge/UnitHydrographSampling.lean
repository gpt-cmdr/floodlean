module

public import FloodLeanHecHms.Spec.UnitHydrographSampling

/-! Frozen L1 statements for `UnitHydrographSampling`.
Each intentional challenge hole has a corresponding theorem in the Solution library. -/

set_option warn.sorry false

@[expose] public section

namespace FloodLeanHecHms.UnitHydrographSampling

/-- UH.1 The coefficient at k is the causal sum over rainfall indices 0 through k. -/
theorem convolve_coeff (P u : Series) (k : ℕ) :
    (convolve P u).coeff k = ∑ j ∈ Finset.range (k + 1), P.coeff j * u.coeff (k - j) := sorry

/-- UH.2 The finite sum of ordinates agrees with polynomial evaluation at one. -/
theorem volume_eq_eval_one (P : Series) : volume P = P.eval 1 := sorry

/-- UH.3 Full convolution volume is the product of the two input volumes. -/
theorem convolve_volume (P u : Series) : volume (convolve P u) = volume P * volume u := sorry

/-- UH.4 A unit-volume response preserves total excess precipitation volume. -/
theorem unit_volume_preserved (P u : Series) (hu : UnitVolume u) :
    volume (convolve P u) = volume P := sorry

/-- UH.5 Non-negative rainfall and UH ordinates yield a non-negative response. -/
theorem convolve_nonnegative (P u : Series) (hP : NonnegativeOrdinates P)
    (hu : NonnegativeOrdinates u) : NonnegativeOrdinates (convolve P u) := sorry

/-- UH.6 Pointwise increases in rainfall cannot decrease a response ordinate. -/
theorem convolve_monotone (P Q u : Series) (hu : NonnegativeOrdinates u)
    (hPQ : ∀ j, P.coeff j ≤ Q.coeff j) (k : ℕ) :
    (convolve P u).coeff k ≤ (convolve Q u).coeff k := sorry

/-- UH.7 The 2/7 criterion is exactly the four-interval peak-time bound. -/
theorem sampling_iff_peak (dt lag : ℝ) : samplingReady dt lag ↔ peakTime dt lag ≥ 4 * dt := sorry

/-- UH.8 With a positive timestep the same gate bounds the dimensionless interval count. -/
theorem sampling_iff_intervals {dt lag : ℝ} (h : PositiveTiming dt lag) :
    samplingReady dt lag ↔ 4 ≤ risingIntervals dt lag := sorry

/-- UH.9 Failure of the criterion gives strictly fewer than four rising-limb intervals. -/
theorem undersampled_of_not_ready {dt lag : ℝ} (h : PositiveTiming dt lag)
    (hfail : ¬ samplingReady dt lag) : risingIntervals dt lag < 4 := sorry

/-- UH.10 The legacy five-minute lag at a five-minute timestep gives 3/2 intervals. -/
theorem five_minute_undersampled :
    ¬ samplingReady 5 5 ∧ risingIntervals 5 5 = 3 / 2 ∧ risingIntervals 5 5 < 4 := sorry

end FloodLeanHecHms.UnitHydrographSampling
