module

public import FloodLeanSwmm.Spec.T12_SwmmSideOrifice
public import FloodLeanSwmm.Proof.T12_SwmmSideOrifice

/-! T12 non-vacuity witnesses for `SwmmSideOrifice`. -/

@[expose] public section

namespace FloodLeanSwmm.SwmmSideOrifice

/-- W12. Non-vacuity witness for `SideOrificeParams.Valid`: a partially gated circular side
orifice (`C_d = 13/20`, `A_eff = 1/2`, `g = 32174/1000`, `D_full = 1`, `setting = 1/2`,
`hcrest = 10`) together with a full-open rectangular side orifice (`setting = 1`) — both
satisfy `SideOrificeParams.Valid` with distinct shapes and strictly positive discharge coefficients. -/
theorem sideOrificeParams_witness :
    ∃ p : SideOrificeParams, p.Valid ∧
      p.shape = OrificeShape.circular ∧
      p.setting = 1 / 2 ∧
      0 < p.cOrif ∧
      ∃ q : SideOrificeParams, q.Valid ∧ q.shape = OrificeShape.rectClosed ∧ q.setting = 1 := by
  refine ⟨⟨OrificeShape.circular, 13 / 20, 1 / 2, 32174 / 1000, 1, 1 / 2, 10⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    rfl, rfl, ?_,
    ⟨OrificeShape.rectClosed, 13 / 20, 1, 32174 / 1000, 1, 1, 10⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    rfl, rfl⟩
  unfold SideOrificeParams.cOrif
  positivity

end FloodLeanSwmm.SwmmSideOrifice
