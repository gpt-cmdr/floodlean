module

public import FloodLeanFaerDirectAccel.Spec.SymmetricEquilibration
public import FloodLeanFaerDirectAccel.Proof.SymmetricEquilibration

/-! Non-vacuity witnesses for `SymmetricEquilibration` using the concrete 2x2 SPD M-matrix
`A = [[4, -1], [-1, 9]]` with exact scaling `s = (1 / 2, 1 / 3)` and equilibrated matrix
`A_hat = [[1, -1 / 6], [-1 / 6, 1]]`. -/

@[expose] public section

noncomputable section

namespace FloodLeanFaerDirectAccel.SymmetricEquilibration

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨val, hlt⟩
  have hv : val = 0 ∨ val = 1 := by omega
  rcases hv with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

/-- Concrete 2x2 SPD M-matrix `[[4, -1], [-1, 9]]`. -/
private def witnessMat : Fin 2 → Fin 2 → ℝ := fun i j =>
  if i = j then (if i = 0 then 4 else 9) else -1

/-- Exact inverse-square-root diagonal scaling `(1 / 2, 1 / 3)` for `witnessMat`. -/
private def witnessScale : Fin 2 → ℝ := fun i =>
  if i = 0 then 1 / 2 else 1 / 3

private lemma witnessMat_00 : witnessMat 0 0 = 4 := by
  unfold witnessMat
  rw [ite_eq_left rfl, ite_eq_left rfl]

private lemma witnessMat_11 : witnessMat 1 1 = 9 := by
  unfold witnessMat
  rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

private lemma witnessMat_01 : witnessMat 0 1 = -1 := by
  unfold witnessMat
  rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]

private lemma witnessMat_10 : witnessMat 1 0 = -1 := by
  unfold witnessMat
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

private lemma witnessScale_0 : witnessScale 0 = 1 / 2 := by
  unfold witnessScale
  rw [ite_eq_left rfl]

private lemma witnessScale_1 : witnessScale 1 = 1 / 3 := by
  unfold witnessScale
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

private lemma witness_equilValid : EquilibrationValid witnessMat witnessScale := by
  refine
    { hSymm := fun i j => by
        by_cases h : i = j
        · subst h; rfl
        · unfold witnessMat
          rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      hDiagPos := fun i => by
        unfold witnessMat
        rw [ite_eq_left rfl]
        by_cases hi : i = 0
        · rw [ite_eq_left hi]; norm_num
        · rw [ite_eq_right hi]; norm_num
      hScalePos := fun i => by
        unfold witnessScale
        by_cases hi : i = 0
        · rw [ite_eq_left hi]; norm_num
        · rw [ite_eq_right hi]; norm_num
      hScaleSq := fun i => by
        unfold witnessScale witnessMat
        rw [ite_eq_left rfl]
        by_cases hi : i = 0
        · rw [ite_eq_left hi, ite_eq_left hi]; norm_num
        · rw [ite_eq_right hi, ite_eq_right hi]; norm_num }

private lemma witness_diagCongruence_01 : diagCongruence witnessMat witnessScale 0 1 = -(1 / 6) := by
  unfold diagCongruence
  rw [witnessScale_0, witnessMat_01, witnessScale_1]
  norm_num

/-- W.EQ1 Non-vacuity witness for `EquilibrationValid`: 2x2 SPD M-matrix with distinct
diagonal entries (`4` and `9`), negative off-diagonal (`-1`), and equilibrated off-diagonal
`-1 / 6`. -/
theorem equilibrationValid_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (s : Fin 2 → ℝ),
      EquilibrationValid A s ∧
      A 0 0 = 4 ∧ A 1 1 = 9 ∧ diagCongruence A s 0 1 = -(1 / 6) :=
  ⟨witnessMat, witnessScale, witness_equilValid, witnessMat_00, witnessMat_11,
    witness_diagCongruence_01⟩

/-- W.EQ2 Non-vacuity witness for `MMatrixEquilibrationValid`: verifies off-diagonal
non-positivity and strict positive-definiteness (`3 x₀² + (x₀ - x₁)² + 8 x₁² > 0`) for
the concrete 2x2 SPD M-matrix `[[4, -1], [-1, 9]]`. -/
theorem mMatrixEquilibrationValid_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (s : Fin 2 → ℝ),
      MMatrixEquilibrationValid A s ∧
      diagCongruence A s 0 0 = 1 ∧ diagCongruence A s 0 1 = -(1 / 6) := by
  refine ⟨witnessMat, witnessScale, ?_,
    diagCongruence_unit_diag witnessMat witnessScale witness_equilValid 0,
    witness_diagCongruence_01⟩
  refine
    { hEquil := witness_equilValid
      hOffDiag := fun i j hij => by
        unfold witnessMat
        rw [ite_eq_right hij]
        norm_num
      hSPD := fun x ⟨i, hxi⟩ => by
        unfold quadForm
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        rw [witnessMat_00, witnessMat_01, witnessMat_10, witnessMat_11]
        have hdecomp :
            x 0 * 4 * x 0 + x 0 * (-1) * x 1 + (x 1 * (-1) * x 0 + x 1 * 9 * x 1) =
              3 * x 0 ^ 2 + (x 0 - x 1) ^ 2 + 8 * x 1 ^ 2 := by ring
        rw [hdecomp]
        have hdiff : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg (x 0 - x 1)
        rcases fin2_cases i with rfl | rfl
        · have hx0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hxi
          have hx1 : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
          linarith
        · have hx1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hxi
          have hx0 : 0 ≤ x 0 ^ 2 := sq_nonneg (x 0)
          linarith }

end FloodLeanFaerDirectAccel.SymmetricEquilibration
