module

public import FloodLeanEp45FlowRoughness.Spec.FlowRoughnessElasticity
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Proof plan — `FlowRoughnessElasticity` (`FR.1`–`FR.7`, `C4.1`–`C4.10`)
Strategy: Product rule for `G(Q) = Q · f(Q)` gives `G' = f + Q f' = f (1 + ε)`; positivity of `f`
turns the sign of `G'` into `ε > -1`, and the mean-value theorem lifts it to strict monotonicity on
an interval. On an affine table segment the exact identity
`G(Q₂) - G(Q₁) = (Q₂ - Q₁)(fᵢ - s Qᵢ + s (Q₁ + Q₂))` gives a sharp endpoint criterion with no
calculus. The Episode 45 table is then evaluated exactly (`C4` counterexample witness).
Lemmas: `balanceMap_hasDerivAt` (proved) · `balanceMap_deriv_pos_iff` (proved) ·
  `balanceMap_deriv_pos_iff_elasticity` (proved) · `balanceMap_strictMonoOn_of_elasticity` (proved) ·
  `affineSeg_hasDerivAt` (proved) · `affineSeg_balance_sub` (proved) ·
  `affineSeg_strictMonoOn_iff` (proved) · `affineSeg_criterion_iff_elasticity` (proved) ·
  `laggedFlowMap_hasDerivAt` (proved) · `ep45Factor_knots` (proved) · `ep45Factor_pos` (proved) ·
  `ep45Factor_eq_affineSeg` (proved) · `ep45_three_discharges` (proved) · `ep45_balance_peak` (proved) ·
  `ep45_balance_not_injOn` (proved) · `ep45_balance_not_monotoneOn` (proved) ·
  `ep45_segments_not_strictMonoOn` (proved) · `ep45_elasticity_lt_neg_one` (proved) ·
  `ep45_lagged_runaway_at_two` (proved)
Paired model-level (L1) magnitude/boundary probes: `probe_native_n0_applicability_guard_model`,
  `probe_ep45_table_exact_sweep`, `probe_elasticity_identity_finite_difference`,
  `probe_affine_segment_criterion_sweep`, `probe_lagged_flow_fixed_point_runaway`,
  `probe_c3_zero_factor_guard`, `probe_c5_perimeter_outflow_kink`, `probe_c6_f32_fold_detection`
first_unjustified_step: `n(Q) = n₀ · f(Q)` omits HEC-RAS 2D's documented applicability guard (base Manning's `n > 0.09 s/m^(1/3)` is unscaled), the scalar `Q` stands in for the positive-perimeter-flux surrogate `Q_out = Σ max(0, Q_e · n̂_e)` whose exact native aggregation rule is unextracted, `ep45Factor` continues affinely beyond `Q = 2` rather than clamping, and the native lag/update rule is unprobed; bounded by the paired model-level (L1) probes above, while compiled-engine `L2` differential verification against HEC-RAS remains pending.
-/

@[expose] public section

noncomputable section

namespace FloodLeanEp45FlowRoughness.FlowRoughnessElasticity

-- ---- leaf lemmas

private lemma ep45Factor_of_le {Q : ℝ} (h : Q ≤ 1) : ep45Factor Q = 4 - 3 * Q := by
  unfold ep45Factor
  exact ite_eq_left h

private lemma ep45Factor_of_gt {Q : ℝ} (h : 1 < Q) : ep45Factor Q = 3 / 2 - Q / 2 := by
  unfold ep45Factor
  exact ite_eq_right (not_le.mpr h)

private lemma ep45Factor_hasDerivAt_lt {Q : ℝ} (hQ : Q < 1) : HasDerivAt ep45Factor (-3) Q := by
  have hlin : HasDerivAt (fun x : ℝ => 4 - 3 * x) (-3) Q := by
    have h := ((hasDerivAt_id' Q).const_mul (3 : ℝ)).const_sub (4 : ℝ)
    convert h using 1
    ring
  apply hlin.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hQ] with x hx
  exact ep45Factor_of_le (le_of_lt hx)

private lemma ep45Factor_hasDerivAt_gt {Q : ℝ} (hQ : 1 < Q) :
    HasDerivAt ep45Factor (-(1 / 2)) Q := by
  have hlin : HasDerivAt (fun x : ℝ => 3 / 2 - x / 2) (-(1 / 2)) Q := by
    have h := ((hasDerivAt_id' Q).div_const (2 : ℝ)).const_sub (3 / 2 : ℝ)
    convert h using 1
  apply hlin.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hQ] with x hx
  exact ep45Factor_of_gt hx

-- ---- frozen statements (must match Challenge/FlowRoughnessElasticity.lean verbatim)

/-- FR.1 Product rule in elasticity form: `G'(Q) = f(Q) · (1 + ε_{f,Q})`. -/
theorem balanceMap_hasDerivAt (f : ℝ → ℝ) (f' Q : ℝ) (h : ElasticityPointValid f f' Q) :
    HasDerivAt (balanceMap f) (f Q * (1 + elasticity f f' Q)) Q := by
  have hne : f Q ≠ 0 := ne_of_gt h.hPos
  have hprod : HasDerivAt (fun x => x * f x) (1 * f Q + Q * f') Q :=
    (hasDerivAt_id' Q).mul h.hDeriv
  have hval : f Q * (1 + elasticity f f' Q) = 1 * f Q + Q * f' := by
    unfold elasticity
    field_simp
  rw [hval]
  exact hprod

/-- FR.2 Sign criterion: for `f(Q) > 0`, `f(Q) · (1 + ε) > 0 ↔ ε > -1`. -/
theorem balanceMap_deriv_pos_iff (f : ℝ → ℝ) (f' Q : ℝ) (hPos : 0 < f Q) :
    0 < f Q * (1 + elasticity f f' Q) ↔ -1 < elasticity f f' Q := by
  constructor
  · intro h
    by_contra hc
    have h1 : 1 + elasticity f f' Q ≤ 0 := by linarith
    have h2 : f Q * (1 + elasticity f f' Q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPos.le h1
    linarith
  · intro h
    exact mul_pos hPos (by linarith)

/-- FR.3 Flow-roughness elasticity criterion: `G'(Q) > 0 ↔ ε_{f,Q} > -1`. -/
theorem balanceMap_deriv_pos_iff_elasticity (f : ℝ → ℝ) (f' Q : ℝ)
    (h : ElasticityPointValid f f' Q) :
    0 < deriv (balanceMap f) Q ↔ -1 < elasticity f f' Q := by
  rw [(balanceMap_hasDerivAt f f' Q h).deriv]
  exact balanceMap_deriv_pos_iff f f' Q h.hPos

/-- FR.4 Interval form: `ε > -1` throughout `[a, b]` makes `G` strictly increasing there, so the
discharge is recovered uniquely from `(h, S_f)`. -/
theorem balanceMap_strictMonoOn_of_elasticity (f f' : ℝ → ℝ) (a b : ℝ)
    (h : ElasticityIntervalValid f f' a b) :
    StrictMonoOn (balanceMap f) (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · intro x hx
    exact (balanceMap_hasDerivAt f (f' x) x
      ⟨h.hDeriv x hx, h.hPos x hx⟩).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hxI : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx
    exact (balanceMap_deriv_pos_iff_elasticity f (f' x) x
      ⟨h.hDeriv x hxI, h.hPos x hxI⟩).mpr (h.hElast x hxI)

/-- FR.5a An affine table segment has derivative `s` everywhere. -/
theorem affineSeg_hasDerivAt (fi s Qi Q : ℝ) : HasDerivAt (affineSeg fi s Qi) s Q := by
  have h := (((hasDerivAt_id' Q).sub_const Qi).const_mul s).const_add fi
  have hfun : affineSeg fi s Qi = fun x => fi + s * (x - Qi) := rfl
  rw [hfun]
  convert h using 1
  ring

/-- FR.5b Exact segment identity `G(Q₂) - G(Q₁) = (Q₂ - Q₁)(fᵢ - s Qᵢ + s (Q₁ + Q₂))`. -/
theorem affineSeg_balance_sub (fi s Qi Q₁ Q₂ : ℝ) :
    balanceMap (affineSeg fi s Qi) Q₂ - balanceMap (affineSeg fi s Qi) Q₁ =
      (Q₂ - Q₁) * (fi - s * Qi + s * (Q₁ + Q₂)) := by
  unfold balanceMap affineSeg
  ring

/-- FR.6 Sharp piecewise-linear criterion: on a decreasing segment `[Qᵢ, Qⱼ]` the balance map is
strictly increasing iff `fᵢ - s Qᵢ + 2 s Qⱼ ≥ 0` (equality still strictly increasing). -/
theorem affineSeg_strictMonoOn_iff (fi s Qi Qj : ℝ) (h : AffineSegmentValid fi s Qi Qj) :
    StrictMonoOn (balanceMap (affineSeg fi s Qi)) (Set.Icc Qi Qj) ↔
      0 ≤ fi - s * Qi + 2 * s * Qj := by
  have hs := h.hSlope
  have hij := h.hOrder
  have hs0 : s ≠ 0 := ne_of_lt hs
  constructor
  · intro hmono
    by_contra hc
    have hcneg : fi - s * Qi + 2 * s * Qj < 0 := lt_of_not_ge hc
    have hcs : 0 < (fi - s * Qi + 2 * s * Qj) / (2 * s) :=
      div_pos_of_neg_of_neg hcneg (by linarith)
    have hδpos : 0 < min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s)) :=
      lt_min (by linarith) hcs
    have hδle1 : min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s)) ≤ Qj - Qi :=
      min_le_left _ _
    have hδle2 : min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s)) ≤
        (fi - s * Qi + 2 * s * Qj) / (2 * s) :=
      min_le_right _ _
    have hsδ : s * ((fi - s * Qi + 2 * s * Qj) / (2 * s)) ≤
        s * min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s)) :=
      mul_le_mul_of_nonpos_left hδle2 hs.le
    have hsc : s * ((fi - s * Qi + 2 * s * Qj) / (2 * s)) = (fi - s * Qi + 2 * s * Qj) / 2 := by
      field_simp
    have hQ1 : Qj - min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s)) ∈ Set.Icc Qi Qj :=
      ⟨by linarith, by linarith⟩
    have hQ2 : Qj ∈ Set.Icc Qi Qj := ⟨hij.le, le_refl Qj⟩
    have hlt := hmono hQ1 hQ2 (by linarith)
    have hsub := affineSeg_balance_sub fi s Qi
      (Qj - min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s))) Qj
    have hfac : 0 < min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s)) *
        (fi - s * Qi + 2 * s * Qj - s * min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s))) := by
      have hrw : (Qj - (Qj - min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s)))) *
          (fi - s * Qi + s * ((Qj - min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s))) + Qj)) =
          min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s)) *
          (fi - s * Qi + 2 * s * Qj - s * min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s))) := by
        ring
      linarith
    have hneg : fi - s * Qi + 2 * s * Qj -
        s * min (Qj - Qi) ((fi - s * Qi + 2 * s * Qj) / (2 * s)) < 0 := by
      linarith
    have hprod := mul_neg_of_pos_of_neg hδpos hneg
    linarith
  · intro hc Q₁ hQ₁ Q₂ hQ₂ hlt
    have hsub := affineSeg_balance_sub fi s Qi Q₁ Q₂
    have h1 : 0 < s * (Q₁ + Q₂ - 2 * Qj) := mul_pos_of_neg_of_neg hs (by linarith [hQ₂.2])
    have h2 : 0 < fi - s * Qi + s * (Q₁ + Q₂) := by nlinarith
    have h3 : 0 < (Q₂ - Q₁) * (fi - s * Qi + s * (Q₁ + Q₂)) := mul_pos (by linarith) h2
    linarith

/-- FR.6b The segment criterion is the left-limit elasticity criterion at the right knot:
`fᵢ - s Qᵢ + 2 s Qⱼ ≥ 0 ↔ ε_{f,Q}(Qⱼ⁻) ≥ -1`. -/
theorem affineSeg_criterion_iff_elasticity (fi s Qi Qj : ℝ) (h : AffineSegmentValid fi s Qi Qj) :
    0 ≤ fi - s * Qi + 2 * s * Qj ↔ -1 ≤ elasticity (affineSeg fi s Qi) s Qj := by
  have hF := h.hPosEnd
  unfold elasticity
  rw [le_div_iff₀ hF]
  unfold affineSeg
  constructor
  · intro hc
    linarith
  · intro hc
    linarith

/-- FR.7 Lagged (Picard) discharge update `Q_{k+1} = C / f(Q_k)` has multiplier `-ε_{f,Q}` at a
fixed point, so `ε < -1` gives runaway (`λ > 1`). -/
theorem laggedFlowMap_hasDerivAt (f : ℝ → ℝ) (f' C Qs : ℝ) (h : LaggedFlowValid f f' C Qs) :
    HasDerivAt (laggedFlowMap f C) (-elasticity f f' Qs) Qs := by
  have hne : f Qs ≠ 0 := ne_of_gt h.hPos
  have hinv := (h.hDeriv.inv hne).const_mul C
  have hfun : laggedFlowMap f C = fun y => C * (f y)⁻¹ := by
    funext y
    unfold laggedFlowMap
    rw [div_eq_mul_inv]
  rw [hfun]
  convert hinv using 1
  unfold elasticity
  rw [h.hFixed]
  field_simp

/-- C4.1 Episode 45 demo table knots: `f(0) = 4`, `f(1) = 1`, `f(2) = 1/2`. -/
theorem ep45Factor_knots : ep45Factor 0 = 4 ∧ ep45Factor 1 = 1 ∧ ep45Factor 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ep45Factor_of_le (by norm_num)]
    norm_num
  · rw [ep45Factor_of_le (le_refl 1)]
    norm_num
  · rw [ep45Factor_of_gt (by norm_num)]
    norm_num

/-- C4.2 The Episode 45 factor is a strictly positive roughness multiplier on `[0, 2]`. -/
theorem ep45Factor_pos : ∀ Q ∈ Set.Icc (0 : ℝ) 2, 0 < ep45Factor Q := by
  intro Q hQ
  by_cases h : Q ≤ 1
  · rw [ep45Factor_of_le h]
    linarith
  · rw [ep45Factor_of_gt (lt_of_not_ge h)]
    linarith [hQ.2]

/-- C4.3 The Episode 45 factor is the two affine segments `4 - 3 Q` on `[0, 1]` and
`1 - (Q - 1) / 2` on `[1, 2]`. -/
theorem ep45Factor_eq_affineSeg :
    (∀ Q ∈ Set.Icc (0 : ℝ) 1, ep45Factor Q = affineSeg 4 (-3) 0 Q) ∧
      (∀ Q ∈ Set.Icc (1 : ℝ) 2, ep45Factor Q = affineSeg 1 (-(1 / 2)) 1 Q) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩
  · rw [ep45Factor_of_le hQ.2]
    unfold affineSeg
    ring
  · by_cases h : Q ≤ 1
    · have hQ1 : Q = 1 := le_antisymm h hQ.1
      rw [hQ1, ep45Factor_of_le (le_refl 1)]
      unfold affineSeg
      norm_num
    · rw [ep45Factor_of_gt (lt_of_not_ge h)]
      unfold affineSeg
      ring

/-- C4.4 Three distinct discharges `1/3`, `1`, `2` satisfy the same steady balance `G = 1`. -/
theorem ep45_three_discharges :
    balanceMap ep45Factor (1 / 3) = 1 ∧ balanceMap ep45Factor 1 = 1 ∧
      balanceMap ep45Factor 2 = 1 := by
  unfold balanceMap
  refine ⟨?_, ?_, ?_⟩
  · rw [ep45Factor_of_le (by norm_num)]
    norm_num
  · rw [ep45Factor_of_le (le_refl 1)]
    norm_num
  · rw [ep45Factor_of_gt (by norm_num)]
    norm_num

/-- C4.5 Interior peak `G(2/3) = 4/3` of the first segment. -/
theorem ep45_balance_peak : balanceMap ep45Factor (2 / 3) = 4 / 3 := by
  unfold balanceMap
  rw [ep45Factor_of_le (by norm_num)]
  norm_num

/-- C4.6 Non-injectivity on `[0, 2]`: `G(1) = G(2)` with `1 ≠ 2`. -/
theorem ep45_balance_not_injOn : ¬ Set.InjOn (balanceMap ep45Factor) (Set.Icc 0 2) := by
  intro hinj
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have heq : balanceMap ep45Factor 1 = balanceMap ep45Factor 2 := by
    rw [ep45_three_discharges.2.1, ep45_three_discharges.2.2]
  have := hinj h1 h2 heq
  norm_num at this

/-- C4.7 Non-monotonicity on `[0, 2]`: `2/3 ≤ 1` but `G(2/3) = 4/3 > 1 = G(1)`. -/
theorem ep45_balance_not_monotoneOn : ¬ MonotoneOn (balanceMap ep45Factor) (Set.Icc 0 2) := by
  intro hm
  have h1 : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h2 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hle := hm h1 h2 (by norm_num)
  rw [ep45_balance_peak, ep45_three_discharges.2.1] at hle
  norm_num at hle

/-- C4.8 Both Episode 45 segments fail the sharp criterion (`-2 < 0` and `-1/2 < 0`), so neither
segment's balance map is strictly increasing. -/
theorem ep45_segments_not_strictMonoOn :
    ¬ StrictMonoOn (balanceMap (affineSeg 4 (-3) 0)) (Set.Icc 0 1) ∧
      ¬ StrictMonoOn (balanceMap (affineSeg 1 (-(1 / 2)) 1)) (Set.Icc 1 2) := by
  have hv1 : AffineSegmentValid 4 (-3) 0 1 :=
    ⟨by norm_num, by norm_num, le_refl 0, by unfold affineSeg; norm_num⟩
  have hv2 : AffineSegmentValid 1 (-(1 / 2)) 1 2 :=
    ⟨by norm_num, by norm_num, by norm_num, by unfold affineSeg; norm_num⟩
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have := (affineSeg_strictMonoOn_iff 4 (-3) 0 1 hv1).mp hm
    norm_num at this
  · have := (affineSeg_strictMonoOn_iff 1 (-(1 / 2)) 1 2 hv2).mp hm
    norm_num at this

/-- C4.9 At `Q = 9/10` the Episode 45 factor has `f' = -3` and elasticity
`ε = -27/13 < -1`, so `G'(9/10) = -7/5 < 0`. -/
theorem ep45_elasticity_lt_neg_one :
    HasDerivAt ep45Factor (-3) (9 / 10) ∧ elasticity ep45Factor (-3) (9 / 10) < -1 ∧
      deriv (balanceMap ep45Factor) (9 / 10) < 0 := by
  have hd : HasDerivAt ep45Factor (-3) (9 / 10) := ep45Factor_hasDerivAt_lt (by norm_num)
  have hf : ep45Factor (9 / 10) = 13 / 10 := by
    rw [ep45Factor_of_le (by norm_num)]
    norm_num
  have hpos : 0 < ep45Factor (9 / 10) := by rw [hf]; norm_num
  have hel : elasticity ep45Factor (-3) (9 / 10) = -27 / 13 := by
    unfold elasticity
    rw [hf]
    norm_num
  refine ⟨hd, by rw [hel]; norm_num, ?_⟩
  rw [(balanceMap_hasDerivAt ep45Factor (-3) (9 / 10) ⟨hd, hpos⟩).deriv, hel, hf]
  norm_num

/-- C4.10 Affine-extension runaway at `Q* = 2` (`C = 1`): because `ep45Factor` continues affinely
as `3/2 - Q/2` for `Q > 2`, it has two-sided derivative `f'(2) = -1/2` and elasticity `-2`, giving
two-sided lagged multiplier `+2`. For a table clamped to `f(Q) = 1/2` beyond `Q = 2`, `+2` is the
left-sided multiplier (right-sided slope is `0`; overshoot clamps back to `2`). -/
theorem ep45_lagged_runaway_at_two :
    HasDerivAt ep45Factor (-(1 / 2)) 2 ∧ HasDerivAt (laggedFlowMap ep45Factor 1) 2 2 := by
  have hd : HasDerivAt ep45Factor (-(1 / 2)) 2 := ep45Factor_hasDerivAt_gt (by norm_num)
  have hf : ep45Factor 2 = 1 / 2 := ep45Factor_knots.2.2
  have hv : LaggedFlowValid ep45Factor (-(1 / 2)) 1 2 :=
    ⟨hd, by rw [hf]; norm_num, by rw [hf]; norm_num⟩
  have h := laggedFlowMap_hasDerivAt ep45Factor (-(1 / 2)) 1 2 hv
  have hel : -elasticity ep45Factor (-(1 / 2)) 2 = 2 := by
    unfold elasticity
    rw [hf]
    norm_num
  rw [hel] at h
  exact ⟨hd, h⟩

end FloodLeanEp45FlowRoughness.FlowRoughnessElasticity
