module

public import FloodLeanFaerDirectAccel.Spec.SymmetricEquilibration
public import FloodLeanFaerDirectAccel.Proof.SymmetricEquilibration

/-! Non-vacuity witnesses for `SymmetricEquilibration` using the concrete 2x2 SPD M-matrix
`A = [[4, -1], [-1, 9]]` with exact scaling `s = (1 / 2, 1 / 3)` and equilibrated matrix
`A_hat = [[1, -1 / 6], [-1 / 6, 1]]`. -/

@[expose] public section

noncomputable section

namespace FloodLeanFaerDirectAccel.SymmetricEquilibration

/-- Concrete 2x2 SPD M-matrix `[[4, -1], [-1, 9]]`. -/
private def witnessMat : Fin 2 → Fin 2 → ℝ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 4
  | 1, 1 => 9
  | _, _ => -1

/-- Exact inverse-square-root diagonal scaling `(1 / 2, 1 / 3)` for `witnessMat`. -/
private def witnessScale : Fin 2 → ℝ := fun i =>
  match i.val with
  | 0 => 1 / 2
  | _ => 1 / 3

private lemma witness_equilValid : EquilibrationValid witnessMat witnessScale := by
  refine
    { hSymm := fun i j => by fin_cases i <;> fin_cases j <;> simp [witnessMat]
      hDiagPos := fun i => by fin_cases i <;> (simp [witnessMat]; norm_num)
      hScalePos := fun i => by fin_cases i <;> (simp [witnessScale]; norm_num)
      hScaleSq := fun i => by fin_cases i <;> (simp [witnessMat, witnessScale]; norm_num) }

/-- W.EQ1 Non-vacuity witness for `EquilibrationValid`: 2x2 SPD M-matrix with distinct
diagonal entries (`4` and `9`), negative off-diagonal (`-1`), and equilibrated off-diagonal
`-1 / 6`. -/
theorem equilibrationValid_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (s : Fin 2 → ℝ),
      EquilibrationValid A s ∧
      A 0 0 = 4 ∧ A 1 1 = 9 ∧ diagCongruence A s 0 1 = -(1 / 6) := by
  refine ⟨witnessMat, witnessScale, witness_equilValid, by simp [witnessMat],
    by simp [witnessMat], by unfold diagCongruence; simp [witnessMat, witnessScale]; norm_num⟩

/-- W.EQ2 Non-vacuity witness for `MMatrixEquilibrationValid`: verifies off-diagonal
non-positivity and strict positive-definiteness (`3 x₀² + (x₀ - x₁)² + 8 x₁² > 0`) for
the concrete 2x2 SPD M-matrix `[[4, -1], [-1, 9]]`. -/
theorem mMatrixEquilibrationValid_witness :
    ∃ (A : Fin 2 → Fin 2 → ℝ) (s : Fin 2 → ℝ),
      MMatrixEquilibrationValid A s ∧
      diagCongruence A s 0 0 = 1 ∧ diagCongruence A s 0 1 = -(1 / 6) := by
  refine ⟨witnessMat, witnessScale, ?_,
    diagCongruence_unit_diag witnessMat witnessScale witness_equilValid 0,
    by unfold diagCongruence; simp [witnessMat, witnessScale]; norm_num⟩
  refine
    { hEquil := witness_equilValid
      hOffDiag := fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simp [witnessMat]
        · simp [witnessMat]
        · exact absurd rfl hij
      hSPD := fun x ⟨i, hxi⟩ => by
        unfold quadForm
        simp only [Fin.sum_univ_two]
        have h00 : witnessMat 0 0 = 4 := by simp [witnessMat]
        have h01 : witnessMat 0 1 = -1 := by simp [witnessMat]
        have h10 : witnessMat 1 0 = -1 := by simp [witnessMat]
        have h11 : witnessMat 1 1 = 9 := by simp [witnessMat]
        rw [h00, h01, h10, h11]
        have hdecomp :
            x 0 * 4 * x 0 + x 0 * (-1) * x 1 + (x 1 * (-1) * x 0 + x 1 * 9 * x 1) =
              3 * x 0 ^ 2 + (x 0 - x 1) ^ 2 + 8 * x 1 ^ 2 := by ring
        rw [hdecomp]
        have hdiff : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg (x 0 - x 1)
        fin_cases i
        · have hx0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hxi
          have hx1 : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1)
          linarith
        · have hx1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hxi
          have hx0 : 0 ≤ x 0 ^ 2 := sq_nonneg (x 0)
          linarith }

end FloodLeanFaerDirectAccel.SymmetricEquilibration
