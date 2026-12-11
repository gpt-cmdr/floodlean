module

public import FloodLeanEp45FlowRoughness.Spec.DepthRoughnessDichotomy

/-!
Proof plan — `DepthRoughnessDichotomy` (`DR.1`–`DR.9`)
Strategy: (a) Implicit table: `A` strictly increasing and `R^(2/3)` non-decreasing make the
numerator `A R^(2/3)` strictly increasing; a positive non-increasing `n` can only enlarge the
quotient, so `K` is strictly increasing with no condition on the steepness of `n`. (b) Lagged
update: chain rule for `Φ(h) = α (n₀ h^ε)^(1/β)` gives `Φ'(h) = (ε/β) Φ(h) / h`, which is `ε/β`
at a fixed point; `ε/β < -1 ↔ ε < -β`, and the linearized deviation `e_k = λ^k e₀` with `λ < -1`
alternates sign and grows in magnitude every step (period-2 flip divergence).
Lemmas: `conveyance_strictMonoOn_of_monotone_radius` (proved) ·
  `implicit_conveyance_strictMonoOn` (proved) · `powerLawRoughness_pos_antitoneOn` (proved) ·
  `laggedDepthMap_hasDerivAt` (proved) · `laggedDepth_multiplier_at_fixedPoint` (proved) ·
  `laggedDepth_flip_iff` (proved) · `laggedDepth_abs_multiplier_gt_one` (proved) ·
  `manning_wide_channel_flip_iff` (proved) · `linearized_flip_divergence` (proved) ·
  `goodell_cary_dichotomy` (proved)
Paired model-level (L1) magnitude/boundary probes: `probe_implicit_conveyance_monotone`,
  `probe_c4_overbank_radius_drop`, `probe_lagged_depth_flip`
first_unjustified_step: The lagged multiplier `ε/β` is a local linearization of a single wide-channel normal-depth relation `h = α n^(1/β)`, not of the HEC-RAS 2D diffusion-wave or SWE solve, and no bound on single-step magnitude `|Δh|` is proved (Control `C8`); the nonlinear period-2 divergence is shown only by the paired model-level (L1) probe `probe_lagged_depth_flip`, and compiled-engine `L2` differential verification against HEC-RAS remains pending.
-/

@[expose] public section

noncomputable section

namespace FloodLeanEp45FlowRoughness.DepthRoughnessDichotomy

-- ---- frozen statements (must match Challenge/DepthRoughnessDichotomy.lean verbatim)

/-- DR.1a General implicit-table monotonicity: positive strictly increasing area, positive
non-decreasing hydraulic radius and positive non-increasing roughness give strictly increasing
conveyance `K(h) = A R^(2/3) / n`. -/
theorem conveyance_strictMonoOn_of_monotone_radius (A R n : ℝ → ℝ) (S : Set ℝ)
    (hAPos : ∀ h ∈ S, 0 < A h) (hRPos : ∀ h ∈ S, 0 < R h) (hnPos : ∀ h ∈ S, 0 < n h)
    (hAMono : StrictMonoOn A S) (hRMono : MonotoneOn R S) (hnAnti : AntitoneOn n S) :
    StrictMonoOn (conveyance A R n) S := by
  intro x hx y hy hxy
  unfold conveyance
  have hA : A x < A y := hAMono hx hy hxy
  have hR : R x ≤ R y := hRMono hx hy hxy.le
  have hn : n y ≤ n x := hnAnti hx hy hxy.le
  have hRp : R x ^ ((2 : ℝ) / 3) ≤ R y ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (hRPos x hx).le hR (by norm_num)
  have hRxpos : 0 < R x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (hRPos x hx) _
  have hnum : A x * R x ^ ((2 : ℝ) / 3) < A y * R y ^ ((2 : ℝ) / 3) :=
    mul_lt_mul hA hRp hRxpos (hAPos y hy).le
  have hnumpos : 0 < A x * R x ^ ((2 : ℝ) / 3) := mul_pos (hAPos x hx) hRxpos
  calc A x * R x ^ ((2 : ℝ) / 3) / n x ≤ A x * R x ^ ((2 : ℝ) / 3) / n y :=
        div_le_div_of_nonneg_left hnumpos.le (hnPos y hy) hn
    _ < A y * R y ^ ((2 : ℝ) / 3) / n y := div_lt_div_of_pos_right hnum (hnPos y hy)

/-- DR.1 Goodell implicit face table: `K(h) = A(h) R(h)^(2/3) / n(h)` is unconditionally strictly
increasing for positive strictly increasing `A`, `R` and positive non-increasing `n`. -/
theorem implicit_conveyance_strictMonoOn (A R n : ℝ → ℝ) (S : Set ℝ)
    (h : ImplicitConveyanceValid A R n S) :
    StrictMonoOn (conveyance A R n) S :=
  conveyance_strictMonoOn_of_monotone_radius A R n S h.hAPos h.hRPos h.hnPos h.hAMono
    h.hRMono.monotoneOn h.hnAnti

/-- DR.2 Power-law roughness `n₀ h^ε` with `n₀ > 0`, `ε ≤ 0` is positive and non-increasing on
`h > 0`, so it satisfies the roughness half of the implicit-table hypotheses. -/
theorem powerLawRoughness_pos_antitoneOn (n0 ε : ℝ) (hN0 : 0 < n0) (hε : ε ≤ 0) :
    (∀ h ∈ Set.Ioi (0 : ℝ), 0 < powerLawRoughness n0 ε h) ∧
      AntitoneOn (powerLawRoughness n0 ε) (Set.Ioi 0) := by
  refine ⟨fun h hh => ?_, fun x hx y _ hxy => ?_⟩
  · unfold powerLawRoughness
    exact mul_pos hN0 (Real.rpow_pos_of_pos hh ε)
  · unfold powerLawRoughness
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy hε) hN0.le

/-- DR.3 Chain rule for the lagged update: `Φ'(h) = (ε/β) · Φ(h) / h` for `h > 0`. -/
theorem laggedDepthMap_hasDerivAt (α n0 ε β h : ℝ) (hN0 : 0 < n0) (hBeta : β ≠ 0) (hh : 0 < h) :
    HasDerivAt (laggedDepthMap α n0 ε β) (ε / β * laggedDepthMap α n0 ε β h / h) h := by
  have hhε : 0 < h ^ ε := Real.rpow_pos_of_pos hh ε
  have hgpos : 0 < n0 * h ^ ε := mul_pos hN0 hhε
  have hg : HasDerivAt (fun x => n0 * x ^ ε) (n0 * (ε * h ^ (ε - 1))) h :=
    (Real.hasDerivAt_rpow_const (Or.inl hh.ne')).const_mul n0
  have hk := (hg.rpow_const (p := 1 / β) (Or.inl hgpos.ne')).const_mul α
  have hfun : laggedDepthMap α n0 ε β = fun y => α * (n0 * y ^ ε) ^ (1 / β) := rfl
  rw [hfun]
  convert hk using 1
  rw [Real.rpow_sub_one hh.ne', Real.rpow_sub_one hgpos.ne']
  field_simp

/-- DR.4 Cary lagged update: at a positive fixed point `Φ(h*) = h*` the multiplier is
`Φ'(h*) = ε/β`. -/
theorem laggedDepth_multiplier_at_fixedPoint (α n0 ε β hs : ℝ) (h : LaggedDepthValid α n0 ε β hs) :
    HasDerivAt (laggedDepthMap α n0 ε β) (ε / β) hs := by
  have hd := laggedDepthMap_hasDerivAt α n0 ε β hs h.hN0 (ne_of_gt h.hBeta) h.hDepth
  rw [h.hFixed, mul_div_assoc, div_self (ne_of_gt h.hDepth), mul_one] at hd
  exact hd

/-- DR.5 Flip threshold: for `β > 0`, `ε/β < -1 ↔ ε < -β`. -/
theorem laggedDepth_flip_iff (ε β : ℝ) (hBeta : 0 < β) : ε / β < -1 ↔ ε < -β := by
  rw [div_lt_iff₀ hBeta]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- DR.6 Instability: `ε < -β` forces `|Φ'(h*)| = |ε/β| > 1`. -/
theorem laggedDepth_abs_multiplier_gt_one (ε β : ℝ) (hBeta : 0 < β) (hε : ε < -β) :
    1 < |ε / β| := by
  have hlt := (laggedDepth_flip_iff ε β hBeta).mpr hε
  rw [abs_of_neg (by linarith)]
  linarith

/-- DR.7 Wide-channel Manning (`β = 5/3`): the lagged multiplier drops below `-1` iff
`ε < -5/3`. -/
theorem manning_wide_channel_flip_iff (ε : ℝ) : ε / (5 / 3) < -1 ↔ ε < -(5 / 3) :=
  laggedDepth_flip_iff ε (5 / 3) (by norm_num)

/-- DR.8 Period-2 flip divergence of the linearized lagged update `e_{k+1} = λ e_k` with
`λ < -1`: consecutive deviations have opposite signs and strictly growing magnitude. -/
theorem linearized_flip_divergence (lam e0 : ℝ) (h : FlipValid lam e0) (k : ℕ) :
    linearDeviation lam e0 (k + 1) * linearDeviation lam e0 k < 0 ∧
      |linearDeviation lam e0 k| < |linearDeviation lam e0 (k + 1)| := by
  unfold linearDeviation
  have hlam0 : lam ≠ 0 := by
    have := h.hLam
    intro h0
    rw [h0] at this
    norm_num at this
  have hx : lam ^ k * e0 ≠ 0 := mul_ne_zero (pow_ne_zero k hlam0) h.hE0
  have hstep : lam ^ (k + 1) * e0 = lam * (lam ^ k * e0) := by
    rw [pow_succ]
    ring
  rw [hstep]
  constructor
  · have hsq : 0 < (lam ^ k * e0) * (lam ^ k * e0) := mul_self_pos.mpr hx
    have hneg : lam * ((lam ^ k * e0) * (lam ^ k * e0)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [h.hLam]) hsq
    calc lam * (lam ^ k * e0) * (lam ^ k * e0) =
          lam * ((lam ^ k * e0) * (lam ^ k * e0)) := by ring
      _ < 0 := hneg
  · rw [abs_mul lam (lam ^ k * e0)]
    have habs : 1 < |lam| := by
      rw [abs_of_neg (by linarith [h.hLam])]
      linarith [h.hLam]
    have hpos : 0 < |lam ^ k * e0| := abs_pos.mpr hx
    nlinarith

/-- DR.9 Goodell-vs-Cary dichotomy for power-law depth roughness `n₀ h^ε` (`ε ≤ 0`): the implicit
face-table conveyance is strictly increasing on `h > 0` for every positive strictly increasing
`A`, `R`, while the lagged update has multiplier `ε/β`, below `-1` whenever `ε < -β`. -/
theorem goodell_cary_dichotomy (A R : ℝ → ℝ) (α n0 ε β hs : ℝ)
    (hAPos : ∀ h ∈ Set.Ioi (0 : ℝ), 0 < A h) (hRPos : ∀ h ∈ Set.Ioi (0 : ℝ), 0 < R h)
    (hAMono : StrictMonoOn A (Set.Ioi 0)) (hRMono : StrictMonoOn R (Set.Ioi 0))
    (h : LaggedDepthValid α n0 ε β hs) (hε : ε ≤ 0) :
    StrictMonoOn (conveyance A R (powerLawRoughness n0 ε)) (Set.Ioi 0) ∧
      HasDerivAt (laggedDepthMap α n0 ε β) (ε / β) hs ∧
      (ε < -β → ε / β < -1) := by
  have hn := powerLawRoughness_pos_antitoneOn n0 ε h.hN0 hε
  refine ⟨implicit_conveyance_strictMonoOn A R (powerLawRoughness n0 ε) (Set.Ioi 0)
      ⟨hAPos, hRPos, hn.1, hAMono, hRMono, hn.2⟩,
    laggedDepth_multiplier_at_fixedPoint α n0 ε β hs h,
    (laggedDepth_flip_iff ε β h.hBeta).mpr⟩

end FloodLeanEp45FlowRoughness.DepthRoughnessDichotomy
