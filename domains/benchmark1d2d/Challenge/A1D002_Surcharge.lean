module

public import FloodLeanBenchmark1d2d.Spec.A1D002_Surcharge

/-! A1D-002 challenge `Surcharge`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.Surcharge

/-- G1 [H] The grade-line fall is Manning's law for a full pipe with friction slope
`headLoss / L`: `Q = A R^(2/3) (headLoss / L)^(1/2) / n`. -/
theorem full_pipe_manning (p : ChainParams) (hp : p.Valid) :
    p.Q = fullArea p.D * fullRadius p.D ^ ((2 : ℝ) / 3) * Real.sqrt (headLoss p / p.L) / p.n :=
  sorry

/-- G2 [H] If the friction slope is at least the bed slope and the outfall stage is at or above
the outfall crown, the grade line is at or above the crown at every node, so every pipe runs
full. -/
theorem grade_line_above_crowns (p : ChainParams) (hp : p.Valid) (hf : p.s * p.L ≤ headLoss p)
    (hout : p.zOut + p.D ≤ p.HOut) (k : ℕ) : crown p k ≤ head p k := sorry

/-- G3 The A1D-002 numbers: the fall per pipe is in `(0.23871, 0.23873)` m, the conditions of
G2 hold, and the depth at the inflow manhole `S0` (five pipes up, invert 100.5 m) is in
`(2.19355, 2.19365)` m. -/
theorem a1d002_numbers :
    23871 / 100000 < headLoss a1d002 ∧ headLoss a1d002 < 23873 / 100000 ∧
      a1d002.s * a1d002.L ≤ headLoss a1d002 ∧ a1d002.zOut + a1d002.D ≤ a1d002.HOut ∧
      219355 / 100000 < head a1d002 5 - 201 / 2 ∧ head a1d002 5 - 201 / 2 < 219365 / 100000 :=
  sorry

end FloodLeanBenchmark1d2d.Surcharge
