module

public import FloodLeanFaerDirectAccel.Spec.ChordNewtonRootEquivalence
public import FloodLeanFaerDirectAccel.Proof.ChordNewtonRootEquivalence

/-! Non-vacuity witnesses for `ChordNewtonRootEquivalence`. -/

@[expose] public section

noncomputable section

namespace FloodLeanFaerDirectAccel.ChordNewtonRootEquivalence

/-- W.CN1 Non-vacuity witness for `ResidualGateValid`: 2-cell mass-balance system with
exact root `z = (1, 1)` passing tolerance `ε = 1 / 1000`. -/
theorem residualGateValid_witness :
    ∃ (F storageDiff netFlux source : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (z : Fin 2 → ℝ) (ε : ℝ),
      ResidualGateValid F storageDiff netFlux source z ε ∧
      ε = 1 / 1000 ∧ globalMassDefect (F z) = 0 := by
  let storageDiff : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i => u i
  let netFlux : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ => 0
  let source : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ => 1
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i => cellMassDefect storageDiff netFlux source u i
  let z : Fin 2 → ℝ := fun _ => 1
  refine ⟨F, storageDiff, netFlux, source, z, 1 / 1000, ?_, rfl, ?_⟩
  · refine
      { hEpsNonneg := by norm_num
        hBalance := fun _ _ => rfl
        hGate := fun i => by
          dsimp [F, cellMassDefect, storageDiff, netFlux, source, z]
          norm_num }
  · unfold globalMassDefect
    simp [F, cellMassDefect, storageDiff, netFlux, source, z]

/-- W.CN2 Non-vacuity witness for `ChordContractionValid`: scalar contraction
`E x = (1 / 2) * x`, `ν x = |x|`, `e k = (1 / 2) ^ k`, `ρ = 1 / 2`. -/
theorem chordContractionValid_witness :
    ∃ (E : ℝ → ℝ) (ν : ℝ → ℝ) (e : ℕ → ℝ) (ρ : ℝ),
      ChordContractionValid E ν e ρ ∧ ρ = 1 / 2 ∧ ν (e 0) = 1 := by
  let E : ℝ → ℝ := fun x => (1 / 2 : ℝ) * x
  let ν : ℝ → ℝ := fun x => |x|
  let e : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
  refine ⟨E, ν, e, 1 / 2, ?_, rfl, by simp [ν, e]⟩
  refine
    { hRhoNonneg := by norm_num
      hRhoLtOne := by norm_num
      hNormNonneg := fun v => abs_nonneg v
      hStep := fun k => by dsimp [E, e]; ring
      hContract := fun v => by
        dsimp [E, ν]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] }

/-- W.CN3 Non-vacuity witness for `MatrixChordContractionValid`: 2x2 diagonal stale-factor
preconditioner `M⁻¹ = diag(1 / 2, 1 / 2)` with updated Jacobian `J = diag(3 / 2, 5 / 2)`,
yielding `I - M⁻¹ J = diag(1 / 4, -1 / 4)` and exact `l_inf` contraction factor `ρ = 1 / 4`. -/
theorem matrixChordContractionValid_witness :
    ∃ (MInv J : Fin 2 → Fin 2 → ℝ) (ρ : ℝ),
      MatrixChordContractionValid MInv J ρ ∧ ρ = 1 / 4 := by
  let MInv : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 / 2 else 0
  let J : Fin 2 → Fin 2 → ℝ := fun i j =>
    match i.val, j.val with
    | 0, 0 => 3 / 2
    | 1, 1 => 5 / 2
    | _, _ => 0
  refine ⟨MInv, J, 1 / 4, ?_, rfl⟩
  refine
    { hRhoNonneg := by norm_num
      hRhoLtOne := by norm_num
      hRowInf := fun i => by
        fin_cases i
        · simp [Fin.sum_univ_two, errMatrix, MInv, J]; norm_num
        · simp [Fin.sum_univ_two, errMatrix, MInv, J]; norm_num }

end FloodLeanFaerDirectAccel.ChordNewtonRootEquivalence
