module

public import FloodLeanFaerDirectAccel.Spec.ChordNewtonRootEquivalence
public import FloodLeanFaerDirectAccel.Proof.ChordNewtonRootEquivalence

/-! Non-vacuity witnesses for `ChordNewtonRootEquivalence`. -/

@[expose] public section

noncomputable section

namespace FloodLeanFaerDirectAccel.ChordNewtonRootEquivalence

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨val, hlt⟩
  have hv : val = 0 ∨ val = 1 := by omega
  rcases hv with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

private lemma abs_le_bounds {x δ : ℝ} (h : |x| ≤ δ) : -δ ≤ x ∧ x ≤ δ := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at h
    exact ⟨by linarith, h⟩
  · rw [abs_of_nonpos (le_of_not_ge hx)] at h
    exact ⟨by linarith, by linarith⟩

/-- W.CN1 Non-vacuity witness for `ResidualGateValid`: 2-cell mass-balance system with
exact root `z = (1, 1)` inhabiting both positive tolerance `ε = 1 / 1000` and exact
zero tolerance `ε = 0`. -/
theorem residualGateValid_witness :
    ∃ (F storageDiff netFlux source : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (z : Fin 2 → ℝ) (ε : ℝ),
      ResidualGateValid F storageDiff netFlux source z ε ∧
      ResidualGateValid F storageDiff netFlux source z 0 ∧
      ε = 1 / 1000 ∧ globalMassDefect (F z) = 0 := by
  let storageDiff : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i => u i
  let netFlux : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ => 0
  let source : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ => 1
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i => cellMassDefect storageDiff netFlux source u i
  let z : Fin 2 → ℝ := fun _ => 1
  refine ⟨F, storageDiff, netFlux, source, z, 1 / 1000, ?_, ?_, rfl, ?_⟩
  · refine
      { hEpsNonneg := by norm_num
        hBalance := fun _ _ => rfl
        hGate := fun i => by
          dsimp [F, cellMassDefect, storageDiff, netFlux, source, z]
          norm_num }
  · refine
      { hEpsNonneg := by norm_num
        hBalance := fun _ _ => rfl
        hGate := fun i => by
          dsimp [F, cellMassDefect, storageDiff, netFlux, source, z]
          norm_num }
  · unfold globalMassDefect
    simp [F, cellMassDefect, storageDiff, netFlux, source, z]

/-- Concrete coupled 2-cell strictly diagonally dominant M-matrix residual
`F(u) = [[2, -1/2], [-1/2, 2]] u - [3/2, 3/2]` with coercivity modulus `α = 3/2`
and exact root `u = (1, 1)`. -/
private def witnessCoerciveF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u i =>
  if i = 0 then 2 * u 0 - (1 / 2) * u 1 - 3 / 2
  else -(1 / 2) * u 0 + 2 * u 1 - 3 / 2

/-- W.CN1b Non-vacuity witness for `CoerciveResidualValid`: genuinely coupled 2-cell
strictly diagonally dominant residual with modulus `α = 3 / 2` and exact root `(1, 1)`. -/
theorem coerciveResidualValid_witness :
    ∃ (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (α : ℝ),
      CoerciveResidualValid F α ∧
      α = 3 / 2 ∧ F (fun _ => 1) 0 = 0 ∧ F (fun _ => 1) 1 = 0 := by
  refine ⟨witnessCoerciveF, 3 / 2, ?_, rfl, ?_, ?_⟩
  · refine
      { hAlphaPos := by norm_num
        hCoercive := fun z₁ z₂ δ hF i => by
          have h0_raw := hF 0
          have h1_raw := hF 1
          have h0_eq :
              witnessCoerciveF z₁ 0 - witnessCoerciveF z₂ 0 =
                2 * (z₁ 0 - z₂ 0) - (1 / 2) * (z₁ 1 - z₂ 1) := by
            unfold witnessCoerciveF
            rw [ite_eq_left rfl, ite_eq_left rfl]
            ring
          have h1_eq :
              witnessCoerciveF z₁ 1 - witnessCoerciveF z₂ 1 =
                -(1 / 2) * (z₁ 0 - z₂ 0) + 2 * (z₁ 1 - z₂ 1) := by
            unfold witnessCoerciveF
            rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
            ring
          rw [h0_eq] at h0_raw
          rw [h1_eq] at h1_raw
          have ⟨h0l, h0u⟩ := abs_le_bounds h0_raw
          have ⟨h1l, h1u⟩ := abs_le_bounds h1_raw
          rcases fin2_cases i with rfl | rfl
          · by_cases hd : 0 ≤ z₁ 0 - z₂ 0
            · rw [abs_of_nonneg hd]; linarith
            · rw [abs_of_nonpos (le_of_not_ge hd)]; linarith
          · by_cases hd : 0 ≤ z₁ 1 - z₂ 1
            · rw [abs_of_nonneg hd]; linarith
            · rw [abs_of_nonpos (le_of_not_ge hd)]; linarith }
  · unfold witnessCoerciveF
    rw [ite_eq_left rfl]
    norm_num
  · unfold witnessCoerciveF
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    norm_num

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
      hContract := fun v => le_of_eq (by
        dsimp [E, ν]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]) }

private def witnessMInv : Fin 2 → Fin 2 → ℝ := fun i j =>
  if i = j then 1 / 2 else 0

private def witnessJ : Fin 2 → Fin 2 → ℝ := fun i j =>
  if i = j then (if i = 0 then 3 / 2 else 5 / 2) else 0

private lemma witnessMInv_00 : witnessMInv 0 0 = 1 / 2 := by
  unfold witnessMInv; rw [ite_eq_left rfl]

private lemma witnessMInv_01 : witnessMInv 0 1 = 0 := by
  unfold witnessMInv; rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]

private lemma witnessMInv_10 : witnessMInv 1 0 = 0 := by
  unfold witnessMInv; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

private lemma witnessMInv_11 : witnessMInv 1 1 = 1 / 2 := by
  unfold witnessMInv; rw [ite_eq_left rfl]

private lemma witnessJ_00 : witnessJ 0 0 = 3 / 2 := by
  unfold witnessJ; rw [ite_eq_left rfl, ite_eq_left rfl]

private lemma witnessJ_01 : witnessJ 0 1 = 0 := by
  unfold witnessJ; rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]

private lemma witnessJ_10 : witnessJ 1 0 = 0 := by
  unfold witnessJ; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

private lemma witnessJ_11 : witnessJ 1 1 = 5 / 2 := by
  unfold witnessJ; rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

/-- W.CN3 Non-vacuity witness for `MatrixChordContractionValid`: 2x2 diagonal stale-factor
preconditioner `M⁻¹ = diag(1 / 2, 1 / 2)` with updated Jacobian `J = diag(3 / 2, 5 / 2)`,
yielding `I - M⁻¹ J = diag(1 / 4, -1 / 4)` and exact `l_inf` contraction factor `ρ = 1 / 4`. -/
theorem matrixChordContractionValid_witness :
    ∃ (MInv J : Fin 2 → Fin 2 → ℝ) (ρ : ℝ),
      MatrixChordContractionValid MInv J ρ ∧ ρ = 1 / 4 := by
  refine ⟨witnessMInv, witnessJ, 1 / 4, ?_, rfl⟩
  refine
    { hRhoNonneg := by norm_num
      hRhoLtOne := by norm_num
      hRowInf := fun i => by
        rcases fin2_cases i with rfl | rfl
        · unfold errMatrix
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
            ite_eq_left rfl, ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
            witnessMInv_00, witnessMInv_01, witnessJ_00, witnessJ_01, witnessJ_10, witnessJ_11]
          norm_num
        · unfold errMatrix
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
            ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left rfl,
            witnessMInv_10, witnessMInv_11, witnessJ_00, witnessJ_01, witnessJ_10, witnessJ_11]
          norm_num }

end FloodLeanFaerDirectAccel.ChordNewtonRootEquivalence
