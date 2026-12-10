module

public import FloodLeanEp45FlowRoughness.Spec.DepthRoughnessDichotomy
public import FloodLeanEp45FlowRoughness.Proof.DepthRoughnessDichotomy

/-! Non-vacuity witnesses for `DepthRoughnessDichotomy` using the steep power-law roughness
`n(h) = h^(-2)` (elasticity `ε = -2 < -5/3`) on a normalized wide-channel witness (`A = R = h`,
as distinct from a finite unit-width rectangle where `R = h / (1 + 2 h)`):
the implicit table is strictly increasing, while the lagged update `Φ(h) = (h^(-2))^(3/5)` has the
fixed point `h* = 1` with multiplier `-6/5 < -1` (period-2 flip). -/

@[expose] public section

noncomputable section

namespace FloodLeanEp45FlowRoughness.DepthRoughnessDichotomy

/-- W.DR1 Non-vacuity witness for `ImplicitConveyanceValid`: `A = R = h` with the strictly
decreasing roughness `n = h^(-2)` on `h > 0` (`n(2) = 1/4 < 1 = n(1)`). -/
theorem implicitConveyanceValid_witness :
    ∃ (A R n : ℝ → ℝ), ImplicitConveyanceValid A R n (Set.Ioi 0) ∧ n 2 < n 1 := by
  have hn := powerLawRoughness_pos_antitoneOn 1 (-2) one_pos (by norm_num)
  have hn1 : powerLawRoughness 1 (-2) 1 = 1 := by
    unfold powerLawRoughness
    rw [Real.one_rpow, mul_one]
  have hn2 : powerLawRoughness 1 (-2) 2 = 1 / 4 := by
    unfold powerLawRoughness
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  refine ⟨fun h => h, fun h => h, powerLawRoughness 1 (-2),
    ⟨fun _ hh => hh, fun _ hh => hh, hn.1, fun _ _ _ _ hxy => hxy, fun _ _ _ _ hxy => hxy, hn.2⟩,
    ?_⟩
  rw [hn1, hn2]
  norm_num

/-- W.DR2 Non-vacuity witness for `LaggedDepthValid`: `α = n₀ = 1`, `ε = -2`, `β = 5/3` has the
fixed point `h* = 1`, `ε < -β`, and lagged multiplier `-6/5`. -/
theorem laggedDepthValid_witness :
    ∃ (α n0 ε β hs : ℝ), LaggedDepthValid α n0 ε β hs ∧ ε < -β ∧
      HasDerivAt (laggedDepthMap α n0 ε β) (-(6 / 5)) hs := by
  have hfix : laggedDepthMap 1 1 (-2) (5 / 3) 1 = 1 := by
    unfold laggedDepthMap powerLawRoughness
    rw [Real.one_rpow, mul_one, Real.one_rpow, mul_one]
  have hv : LaggedDepthValid 1 1 (-2) (5 / 3) 1 :=
    ⟨one_pos, one_pos, by norm_num, one_pos, hfix⟩
  have hd := laggedDepth_multiplier_at_fixedPoint 1 1 (-2) (5 / 3) 1 hv
  refine ⟨1, 1, -2, 5 / 3, 1, hv, by norm_num, ?_⟩
  convert hd using 1
  norm_num

/-- W.DR3 Non-vacuity witness for `FlipValid`: multiplier `λ = -6/5` (the witness above) with
initial deviation `e₀ = 1/100`; two lagged steps give `e₂ = 9/625`. -/
theorem flipValid_witness :
    ∃ (lam e0 : ℝ), FlipValid lam e0 ∧ linearDeviation lam e0 2 = 9 / 625 := by
  refine ⟨-(6 / 5), 1 / 100, ⟨by norm_num, by norm_num⟩, ?_⟩
  unfold linearDeviation
  norm_num

end FloodLeanEp45FlowRoughness.DepthRoughnessDichotomy
