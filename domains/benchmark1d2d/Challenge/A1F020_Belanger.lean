module

public import FloodLeanBenchmark1d2d.Spec.A1F020_Belanger

/-! A1F-020 challenge `Belanger`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Belanger

/-- B1 [H] The upstream state has Froude number `Fr1`: `q^2 = Fr1^2 g h1^3`, i.e.
`froudeSq g q h1 = Fr1^2`. -/
theorem upstream_froude (p : JumpParams) (hp : p.Valid) :
    froudeSq p.g p.q p.h1 = p.Fr1 ^ 2 := sorry

/-- B2 [H] The sequent depth is deeper: `h1 < h2`. -/
theorem sequent_deeper (p : JumpParams) (hp : p.Valid) :
    p.h1 < p.h2 := sorry

/-- B3 [H] Momentum is conserved across the jump: `M(h1) = M(h2)`. -/
theorem momentum_conserved (p : JumpParams) (hp : p.Valid) :
    momentumFn p.g p.q p.h1 = momentumFn p.g p.q p.h2 := sorry

/-- B4 [H] Head loss across the jump: `E(h1) - E(h2) = (h2 - h1)^3 / (4 h1 h2)`. -/
theorem head_loss_formula (p : JumpParams) (hp : p.Valid) :
    specificEnergy p.g p.q p.h1 - specificEnergy p.g p.q p.h2 =
      (p.h2 - p.h1) ^ 3 / (4 * p.h1 * p.h2) := sorry

/-- B5 [H] The jump dissipates energy: `E(h2) < E(h1)`. -/
theorem dissipates_energy (p : JumpParams) (hp : p.Valid) :
    specificEnergy p.g p.q p.h2 < specificEnergy p.g p.q p.h1 := sorry

/-- B6 [H] The downstream state is subcritical: `Fr2^2 < 1`. -/
theorem downstream_subcritical (p : JumpParams) (hp : p.Valid) :
    froudeSq p.g p.q p.h2 < 1 := sorry

/-- B7 [H] Uniqueness: the only positive depths with the upstream momentum are `h1` and `h2`. -/
theorem momentum_conjugates_unique (p : JumpParams) (hp : p.Valid) (h : ℝ) (hpos : 0 < h)
    (hM : momentumFn p.g p.q h = momentumFn p.g p.q p.h1) :
    h = p.h1 ∨ h = p.h2 := sorry

/-- B8 For `Fr ≥ 0`, the ratio exceeds one exactly when the flow is supercritical:
`1 < sequentRatio Fr ↔ 1 < Fr` (no rising jump from subcritical or critical flow). -/
theorem sequentRatio_gt_one_iff {Fr : ℝ} (hFr : 0 ≤ Fr) :
    1 < sequentRatio Fr ↔ 1 < Fr := sorry

/-- B9 The A1F-020 numbers: `a1f020` is valid, `3.0707 < h2 / h1 < 3.0708` and
`0.61414 < h2 < 0.61415` m. -/
theorem a1f020_sequent_depth :
    a1f020.Valid ∧
      30707 / 10000 < sequentRatio a1f020.Fr1 ∧ sequentRatio a1f020.Fr1 < 30708 / 10000 ∧
      61414 / 100000 < a1f020.h2 ∧ a1f020.h2 < 61415 / 100000 := sorry

end FloodLeanBenchmark1d2d.Belanger
