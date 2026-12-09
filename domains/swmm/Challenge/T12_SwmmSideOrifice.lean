module

public import FloodLeanSwmm.Spec.T12_SwmmSideOrifice

/-! T12 challenge `SwmmSideOrifice`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

namespace FloodLeanSwmm.SwmmSideOrifice

/-- T12.1 [H] At `r = 97 / 100` (the #248 reproducer), unpatched SWMM strictly drops across the crown. -/
theorem unpatched_crown_drop :
    Q_weir 1 (97 / 100) > Q_orif 1 (97 / 100) := sorry

/-- T12.2 [H] At `r = 1 / 2` (moderate tailwater), unpatched SWMM jumps upward across the crown. -/
theorem unpatched_crown_jump_up :
    Q_weir 1 (1 / 2) < Q_orif 1 (1 / 2) := sorry

/-- T12.3 [H] Under free-flow tailwater (`r ≤ 0`), the crown mismatch vanishes identically and the
blend agrees identically with pure orifice flow for all `x ≥ 1`. -/
theorem blend_free_flow_exact {r : ℝ} (hr : r ≤ 0) :
    deltaQ r = 0 ∧ ∀ x, 1 ≤ x → Q_blend x r = Q_orif x r := sorry

/-- T12.4 [H] Under crown-submerged tailwater (`r ≥ 1`), the crown mismatch vanishes identically,
the blend agrees with orifice flow for all `x ≥ 1`, and zero head difference yields zero flow. -/
theorem blend_submerged_exact {r : ℝ} (hr : 1 ≤ r) :
    deltaQ r = 0 ∧ (∀ x, 1 ≤ x → Q_blend x r = Q_orif x r) ∧
      (∀ x, 0 ≤ x → Q_blend x x = 0) := sorry

/-- T12.5 [H] For every `r ∈ ℝ`, `x ↦ Q_blend x r` is continuous on `[0, ∞)` and matches
`Q_weir` at `x = 1` and `Q_orif` at `x = 5 / 4`. -/
theorem blend_continuous_in_x (r : ℝ) :
    ContinuousOn (fun x => Q_blend x r) (Set.Ici 0) ∧
    Q_blend 1 r = Q_weir 1 r ∧
    Q_blend (5 / 4) r = Q_orif (5 / 4) r := sorry

/-- T12.6a [H] Inside the blend band `x ∈ (1, 5 / 4)` for `r ∈ (0, 1)`, `Q_blend` has exact
positive `x`-derivative matching SWMM's stored `Link[j].dqdh` (summed into `Xnode[i].sumdqdh`
in `dynwave.c`). -/
theorem blend_deriv_x_pos {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Ioo (1 : ℝ) (5 / 4)) :
    HasDerivAt (fun t => Q_blend t r)
      (1 / (2 * Real.sqrt (x - max r (1 / 2))) - 4 * deltaQ r) x ∧
    0 < 1 / (2 * Real.sqrt (x - max r (1 / 2))) - 4 * deltaQ r := sorry

/-- T12.6b [H] For every `r ∈ ℝ`, `x ↦ Q_blend x r` is strictly increasing on `[max 0 r, ∞)`. -/
theorem blend_strictMonoOn_x (r : ℝ) :
    StrictMonoOn (fun x => Q_blend x r) (Set.Ici (max 0 r)) := sorry

/-- T12.7a [H] For `x ∈ [1, 5 / 4]`, `r ↦ Q_blend x r` has exact `r`-derivative `≤ 0` on
`(0, 1 / 2)` and strictly `< 0` on `(1 / 2, 1)`. -/
theorem blend_deriv_r_nonpos {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) (5 / 4)) :
    (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s => Q_blend x s) (dQ_blend_dr_low x r) r ∧ dQ_blend_dr_low x r ≤ 0) ∧
    (∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1,
      HasDerivAt (fun s => Q_blend x s) (dQ_blend_dr_high x r) r ∧ dQ_blend_dr_high x r < 0) := sorry

/-- T12.7c [H] For `x ∈ [1, 5 / 4]`, `r ↦ Q_blend x r` is continuous on `[0, 1]`. -/
theorem blend_continuous_in_r {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) (5 / 4)) :
    ContinuousOn (fun r => Q_blend x r) (Set.Icc (0 : ℝ) 1) := sorry

/-- T12.7b [H] For `x ∈ [1, 5 / 4]`, `r ↦ Q_blend x r` is antitone on `[0, 1]`. -/
theorem blend_antitoneOn_r {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) (5 / 4)) :
    AntitoneOn (fun r => Q_blend x r) (Set.Icc (0 : ℝ) 1) := sorry

/-- T12.8 [H] Dimensional scale invariance: for any valid side orifice (no flap gate) and any
gate setting `s ∈ (0, 1]`, scaling by `C_d, A_eff, g, D_full` preserves exact scaling, crown
continuity, free-flow/submerged agreement, strict `h1`-monotonicity, `h2`-antitonicity, and
strictly positive SWMM stored `Link[j].dqdh` (`Xnode[i].sumdqdh` denominator in `dynwave.c`). -/
theorem blend_dimensional_scale_invariance (p : SideOrificeParams) (hp : p.Valid) :
    (∀ h1 h2, Q_blend_dim p h1 h2 =
        p.cOrif * Real.sqrt p.D_eff *
          Q_blend ((h1 - p.hcrest) / p.D_eff) ((h2 - p.hcrest) / p.D_eff)) ∧
    (∀ h2, ContinuousOn (fun h1 => Q_blend_dim p h1 h2) (Set.Ici p.hcrest) ∧
        Q_blend_dim p p.hcrown h2 = Q_weir_dim p p.hcrown h2 ∧
        Q_blend_dim p (p.hcrown + p.blendSpan) h2 = Q_orif_dim p (p.hcrown + p.blendSpan) h2) ∧
    (∀ h2, h2 ≤ p.hcrest ∨ p.hcrown ≤ h2 →
        deltaQ_dim p h2 = 0 ∧ ∀ h1, p.hcrown ≤ h1 → Q_blend_dim p h1 h2 = Q_orif_dim p h1 h2) ∧
    (∀ h2, StrictMonoOn (fun h1 => Q_blend_dim p h1 h2) (Set.Ici (max p.hcrest h2))) ∧
    (∀ h1 ∈ Set.Icc p.hcrown (p.hcrown + p.blendSpan),
        AntitoneOn (fun h2 => Q_blend_dim p h1 h2) (Set.Icc p.hcrest p.hcrown)) ∧
    (∀ h2 ∈ Set.Ioo p.hcrest p.hcrown, ∀ h1 ∈ Set.Ioo p.hcrown (p.hcrown + p.blendSpan),
        HasDerivAt (fun h => Q_blend_dim p h h2) (dqdh_blend_dim p h1 h2) h1 ∧
        0 < dqdh_blend_dim p h1 h2) := sorry

/-- T12.9a [H] The cubic smoothstep blend variant (not in the C patch; `C^1` at `x = 5 / 4`
only) also has strictly positive `x`-derivative across `(1, 5 / 4)` for all `r ∈ (0, 1)`. -/
theorem smoothstep_deriv_x_pos {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ioo (1 : ℝ) (5 / 4)) :
    HasDerivAt (fun t => Q_smooth t r) (dQ_smooth_dx x r) x ∧ 0 < dQ_smooth_dx x r := sorry

/-- T12.9b [H] At the top of the blend band `x = 5 / 4`, the cubic smoothstep blend matches both
the value and the first derivative of `Q_orif`. -/
theorem smoothstep_c1_at_top {r : ℝ} (hr : r < 5 / 4) :
    Q_smooth (5 / 4) r = Q_orif (5 / 4) r ∧
    HasDerivAt (fun t => Q_smooth t r) (1 / (2 * Real.sqrt (5 / 4 - max r (1 / 2)))) (5 / 4) ∧
    HasDerivAt (fun t => Q_orif t r) (1 / (2 * Real.sqrt (5 / 4 - max r (1 / 2)))) (5 / 4) := sorry

end FloodLeanSwmm.SwmmSideOrifice
