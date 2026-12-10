module

public import FloodLeanEp45FlowRoughness.Spec.FlowRoughnessElasticity
public import FloodLeanEp45FlowRoughness.Proof.FlowRoughnessElasticity

/-! Non-vacuity witnesses for `FlowRoughnessElasticity`: the Full Momentum Episode 45 demo table
`{(0, 4.0), (1.0, 1.0), (2.0, 0.5)}` (pointwise elasticity `-27/13` at `Q = 9/10`, runaway lagged
fixed point `Q* = 2`, failing segment `[0, 1]`) and the monotone control segment `f = 2 - Q/2` on
`[0, 1]` (elasticity at least `-1/3`). -/

@[expose] public section

noncomputable section

namespace FloodLeanEp45FlowRoughness.FlowRoughnessElasticity

/-- W.FR1 Non-vacuity witness for `ElasticityPointValid`: the Episode 45 factor at `Q = 9/10`,
where the elasticity `-27/13` lies below the `-1` threshold. -/
theorem elasticityPointValid_witness :
    ∃ (f : ℝ → ℝ) (f' Q : ℝ), ElasticityPointValid f f' Q ∧ elasticity f f' Q < -1 := by
  obtain ⟨hd, hel, _⟩ := ep45_elasticity_lt_neg_one
  exact ⟨ep45Factor, -3, 9 / 10,
    ⟨hd, ep45Factor_pos (9 / 10) ⟨by norm_num, by norm_num⟩⟩, hel⟩

/-- W.FR2 Non-vacuity witness for `ElasticityIntervalValid`: the decreasing control factor
`f(Q) = 2 - Q/2` on `[0, 1]`, whose balance map is strictly increasing. -/
theorem elasticityIntervalValid_witness :
    ∃ (f f' : ℝ → ℝ) (a b : ℝ), ElasticityIntervalValid f f' a b ∧ a < b ∧
      StrictMonoOn (balanceMap f) (Set.Icc a b) := by
  have hv : ElasticityIntervalValid (affineSeg 2 (-(1 / 2)) 0) (fun _ => -(1 / 2)) 0 1 := by
    refine ⟨fun Q _ => affineSeg_hasDerivAt 2 (-(1 / 2)) 0 Q, fun Q hQ => ?_, fun Q hQ => ?_⟩
    · unfold affineSeg
      linarith [hQ.2]
    · have hF : 0 < affineSeg 2 (-(1 / 2)) 0 Q := by
        unfold affineSeg
        linarith [hQ.2]
      unfold elasticity
      rw [lt_div_iff₀ hF]
      unfold affineSeg
      linarith [hQ.2]
  exact ⟨affineSeg 2 (-(1 / 2)) 0, fun _ => -(1 / 2), 0, 1, hv, by norm_num,
    balanceMap_strictMonoOn_of_elasticity _ _ 0 1 hv⟩

/-- W.FR3 Non-vacuity witness for `AffineSegmentValid`: the Episode 45 first segment
`f = 4 - 3 Q` on `[0, 1]` fails the criterion (`-2 < 0`), while the control segment
`f = 2 - Q/2` on `[0, 1]` passes it (`1 ≥ 0`). -/
theorem affineSegmentValid_witness :
    ∃ (fi s Qi Qj : ℝ), AffineSegmentValid fi s Qi Qj ∧ fi - s * Qi + 2 * s * Qj < 0 ∧
      (∃ (gi t Pi Pj : ℝ), AffineSegmentValid gi t Pi Pj ∧ 0 ≤ gi - t * Pi + 2 * t * Pj) := by
  refine ⟨4, -3, 0, 1, ⟨by norm_num, by norm_num, le_refl 0, by unfold affineSeg; norm_num⟩,
    by norm_num, 2, -(1 / 2), 0, 1,
    ⟨by norm_num, by norm_num, le_refl 0, by unfold affineSeg; norm_num⟩, by norm_num⟩

/-- W.FR4 Non-vacuity witness for `LaggedFlowValid`: the Episode 45 fixed point `Q* = 2` with
`C = 1`, whose lagged multiplier `-ε = 2` exceeds `1` (runaway). -/
theorem laggedFlowValid_witness :
    ∃ (f : ℝ → ℝ) (f' C Qs : ℝ), LaggedFlowValid f f' C Qs ∧ 1 < -elasticity f f' Qs := by
  have hf : ep45Factor 2 = 1 / 2 := ep45Factor_knots.2.2
  have hel : -elasticity ep45Factor (-(1 / 2)) 2 = 2 := by
    unfold elasticity
    rw [hf]
    norm_num
  refine ⟨ep45Factor, -(1 / 2), 1, 2,
    ⟨ep45_lagged_runaway_at_two.1, by rw [hf]; norm_num, by rw [hf]; norm_num⟩, ?_⟩
  rw [hel]
  norm_num

end FloodLeanEp45FlowRoughness.FlowRoughnessElasticity
