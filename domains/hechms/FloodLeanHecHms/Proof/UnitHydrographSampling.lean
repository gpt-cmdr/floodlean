module

public import FloodLeanHecHms.Spec.UnitHydrographSampling
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
Proof plan — L1 UH.1–UH.10
Strategy: use polynomial coefficient multiplication for causal convolution and evaluation at one
for total volume. Compare summands for order bounds. Clear the positive timestep for sampling.
Lemmas: UH.1–UH.10 (proved).
first_unjustified_step: parity with compiled ordinate generation, truncation and sampling warnings is pending.
Paired magnitude probes: `probe_uh_convolution`, `probe_uh_tail`, `probe_uh_sampling`.
-/

@[expose] public section

namespace FloodLeanHecHms.UnitHydrographSampling

/-- UH.1 The coefficient at k is the causal sum over rainfall indices 0 through k. -/
theorem convolve_coeff (P u : Series) (k : ℕ) :
    (convolve P u).coeff k = ∑ j ∈ Finset.range (k + 1), P.coeff j * u.coeff (k - j) := by
  rw [convolve, Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l => P.coeff j * u.coeff l) k

/-- UH.2 The finite sum of ordinates agrees with polynomial evaluation at one. -/
theorem volume_eq_eval_one (P : Series) : volume P = P.eval 1 := by
  simp [volume, Polynomial.eval_eq_sum, Polynomial.sum]

/-- UH.3 Full convolution volume is the product of the two input volumes. -/
theorem convolve_volume (P u : Series) : volume (convolve P u) = volume P * volume u := by
  simp only [volume_eq_eval_one, convolve, Polynomial.eval_mul]

/-- UH.4 A unit-volume response preserves total excess precipitation volume. -/
theorem unit_volume_preserved (P u : Series) (hu : UnitVolume u) :
    volume (convolve P u) = volume P := by
  rw [convolve_volume, hu.normalized, mul_one]

/-- UH.5 Non-negative rainfall and UH ordinates yield a non-negative response. -/
theorem convolve_nonnegative (P u : Series) (hP : NonnegativeOrdinates P)
    (hu : NonnegativeOrdinates u) : NonnegativeOrdinates (convolve P u) := by
  constructor
  intro k
  rw [convolve_coeff]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hP.nonneg j) (hu.nonneg _)

/-- UH.6 Pointwise increases in rainfall cannot decrease a response ordinate. -/
theorem convolve_monotone (P Q u : Series) (hu : NonnegativeOrdinates u)
    (hPQ : ∀ j, P.coeff j ≤ Q.coeff j) (k : ℕ) :
    (convolve P u).coeff k ≤ (convolve Q u).coeff k := by
  simp only [convolve_coeff]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hPQ j) (hu.nonneg _)

/-- UH.7 The 2/7 criterion is exactly the four-interval peak-time bound. -/
theorem sampling_iff_peak (dt lag : ℝ) : samplingReady dt lag ↔ peakTime dt lag ≥ 4 * dt := by
  unfold samplingReady peakTime
  constructor <;> intro h <;> linarith

/-- UH.8 With a positive timestep the same gate bounds the dimensionless interval count. -/
theorem sampling_iff_intervals {dt lag : ℝ} (h : PositiveTiming dt lag) :
    samplingReady dt lag ↔ 4 ≤ risingIntervals dt lag := by
  rw [risingIntervals, le_div_iff₀ h.step_pos, sampling_iff_peak]

/-- UH.9 Failure of the criterion gives strictly fewer than four rising-limb intervals. -/
theorem undersampled_of_not_ready {dt lag : ℝ} (h : PositiveTiming dt lag)
    (hfail : ¬ samplingReady dt lag) : risingIntervals dt lag < 4 :=
  lt_of_not_ge fun hn => hfail ((sampling_iff_intervals h).mpr hn)

/-- UH.10 The legacy five-minute lag at a five-minute timestep gives 3/2 intervals. -/
theorem five_minute_undersampled :
    ¬ samplingReady 5 5 ∧ risingIntervals 5 5 = 3 / 2 ∧ risingIntervals 5 5 < 4 := by
  norm_num [samplingReady, risingIntervals, peakTime]

end FloodLeanHecHms.UnitHydrographSampling
