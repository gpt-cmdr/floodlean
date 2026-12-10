module

public import FloodLeanEp45FlowRoughness.Spec.DepthRoughnessDichotomy

/-! Frozen challenge statements for `DepthRoughnessDichotomy`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanEp45FlowRoughness.DepthRoughnessDichotomy

/-- DR.1a General implicit-table monotonicity: positive strictly increasing area, positive
non-decreasing hydraulic radius and positive non-increasing roughness give strictly increasing
conveyance `K(h) = A R^(2/3) / n`. -/
theorem conveyance_strictMonoOn_of_monotone_radius (A R n : ℝ → ℝ) (S : Set ℝ)
    (hAPos : ∀ h ∈ S, 0 < A h) (hRPos : ∀ h ∈ S, 0 < R h) (hnPos : ∀ h ∈ S, 0 < n h)
    (hAMono : StrictMonoOn A S) (hRMono : MonotoneOn R S) (hnAnti : AntitoneOn n S) :
    StrictMonoOn (conveyance A R n) S := sorry

/-- DR.1 Goodell implicit face table: `K(h) = A(h) R(h)^(2/3) / n(h)` is unconditionally strictly
increasing for positive strictly increasing `A`, `R` and positive non-increasing `n`. -/
theorem implicit_conveyance_strictMonoOn (A R n : ℝ → ℝ) (S : Set ℝ)
    (h : ImplicitConveyanceValid A R n S) :
    StrictMonoOn (conveyance A R n) S := sorry

/-- DR.2 Power-law roughness `n₀ h^ε` with `n₀ > 0`, `ε ≤ 0` is positive and non-increasing on
`h > 0`, so it satisfies the roughness half of the implicit-table hypotheses. -/
theorem powerLawRoughness_pos_antitoneOn (n0 ε : ℝ) (hN0 : 0 < n0) (hε : ε ≤ 0) :
    (∀ h ∈ Set.Ioi (0 : ℝ), 0 < powerLawRoughness n0 ε h) ∧
      AntitoneOn (powerLawRoughness n0 ε) (Set.Ioi 0) := sorry

/-- DR.3 Chain rule for the lagged update: `Φ'(h) = (ε/β) · Φ(h) / h` for `h > 0`. -/
theorem laggedDepthMap_hasDerivAt (α n0 ε β h : ℝ) (hN0 : 0 < n0) (hBeta : β ≠ 0) (hh : 0 < h) :
    HasDerivAt (laggedDepthMap α n0 ε β) (ε / β * laggedDepthMap α n0 ε β h / h) h := sorry

/-- DR.4 Cary lagged update: at a positive fixed point `Φ(h*) = h*` the multiplier is
`Φ'(h*) = ε/β`. -/
theorem laggedDepth_multiplier_at_fixedPoint (α n0 ε β hs : ℝ) (h : LaggedDepthValid α n0 ε β hs) :
    HasDerivAt (laggedDepthMap α n0 ε β) (ε / β) hs := sorry

/-- DR.5 Flip threshold: for `β > 0`, `ε/β < -1 ↔ ε < -β`. -/
theorem laggedDepth_flip_iff (ε β : ℝ) (hBeta : 0 < β) : ε / β < -1 ↔ ε < -β := sorry

/-- DR.6 Instability: `ε < -β` forces `|Φ'(h*)| = |ε/β| > 1`. -/
theorem laggedDepth_abs_multiplier_gt_one (ε β : ℝ) (hBeta : 0 < β) (hε : ε < -β) :
    1 < |ε / β| := sorry

/-- DR.7 Wide-channel Manning (`β = 5/3`): the lagged multiplier drops below `-1` iff
`ε < -5/3`. -/
theorem manning_wide_channel_flip_iff (ε : ℝ) : ε / (5 / 3) < -1 ↔ ε < -(5 / 3) := sorry

/-- DR.8 Period-2 flip divergence of the linearized lagged update `e_{k+1} = λ e_k` with
`λ < -1`: consecutive deviations have opposite signs and strictly growing magnitude. -/
theorem linearized_flip_divergence (lam e0 : ℝ) (h : FlipValid lam e0) (k : ℕ) :
    linearDeviation lam e0 (k + 1) * linearDeviation lam e0 k < 0 ∧
      |linearDeviation lam e0 k| < |linearDeviation lam e0 (k + 1)| := sorry

/-- DR.9 Goodell-vs-Cary dichotomy for power-law depth roughness `n₀ h^ε` (`ε ≤ 0`): the implicit
face-table conveyance is strictly increasing on `h > 0` for every positive strictly increasing
`A`, `R`, while the lagged update has multiplier `ε/β`, below `-1` whenever `ε < -β`. -/
theorem goodell_cary_dichotomy (A R : ℝ → ℝ) (α n0 ε β hs : ℝ)
    (hAPos : ∀ h ∈ Set.Ioi (0 : ℝ), 0 < A h) (hRPos : ∀ h ∈ Set.Ioi (0 : ℝ), 0 < R h)
    (hAMono : StrictMonoOn A (Set.Ioi 0)) (hRMono : StrictMonoOn R (Set.Ioi 0))
    (h : LaggedDepthValid α n0 ε β hs) (hε : ε ≤ 0) :
    StrictMonoOn (conveyance A R (powerLawRoughness n0 ε)) (Set.Ioi 0) ∧
      HasDerivAt (laggedDepthMap α n0 ε β) (ε / β) hs ∧
      (ε < -β → ε / β < -1) := sorry

end FloodLeanEp45FlowRoughness.DepthRoughnessDichotomy
