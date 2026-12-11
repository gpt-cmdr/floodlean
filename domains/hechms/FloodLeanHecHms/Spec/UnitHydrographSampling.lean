module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Spec `UnitHydrographSampling` (L1)

Finite, zero-extended series of volume-weighted ordinates are represented by polynomials.
Polynomial multiplication gives the causal convolution, including its full recession tail.
The peak-time relation is the SCS relation, or a readiness criterion for any supplied peak model
with the same lag convention. Clark's native time-of-concentration/storage model is outside it.

## Abstraction & Placeholder Ledger

| Item | Kind | Source pointer | Standalone L1 boundary probe (compiled-engine L2 pending) |
| :--- | :--- | :--- | :--- |
| Supplied finite excess-rain and UH volume ordinates, including zeros and normalization | abstract-input | T-HMS-03 discrete convolution, USACE SCS Unit Hydrograph Model | `probe_uh_convolution` |
| Full convolution tail from a dry start, without truncation or discharge-to-volume conversion | startup-override | T-HMS-03 finite event accounting | `probe_uh_tail` |
| SCS half-step peak offset and exact four-interval criterion versus 0.29 warning | abstract-input | `HmsBasinBuilder.SCS_LAG_TIMESTEP_RATIO`, F-05 | `probe_uh_sampling` |
-/

@[expose] public section

noncomputable section

namespace FloodLeanHecHms.UnitHydrographSampling

abbrev Series := Polynomial ℝ

def convolve (P u : Series) : Series := P * u

def volume (s : Series) : ℝ := ∑ k ∈ s.support, s.coeff k

structure NonnegativeOrdinates (s : Series) : Prop where
  nonneg : ∀ k, 0 ≤ s.coeff k

structure UnitVolume (u : Series) : Prop where
  ordinates : NonnegativeOrdinates u
  normalized : volume u = 1

def peakTime (dt lag : ℝ) : ℝ := dt / 2 + lag

def samplingReady (dt lag : ℝ) : Prop := dt ≤ (2 / 7) * lag

def risingIntervals (dt lag : ℝ) : ℝ := peakTime dt lag / dt

structure PositiveTiming (dt lag : ℝ) : Prop where
  step_pos : 0 < dt
  lag_pos : 0 < lag

end FloodLeanHecHms.UnitHydrographSampling
