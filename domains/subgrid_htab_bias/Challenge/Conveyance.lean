module

public import FloodLeanSubgridHtabBias.Spec.Conveyance

/-! Frozen challenge statements for `Conveyance`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

noncomputable section

open Set

namespace FloodLeanSubgridHtabBias

/-- T9 Binary sub-additivity of uniform-`n` conveyance under an equal-WSE split with no interior
interface perimeter: `K(A₁ + A₂, P₁ + P₂) ≤ K(A₁, P₁) + K(A₂, P₂)`. -/
theorem conveyance_subadditive {A₁ A₂ P₁ P₂ : ℝ} (h : FacePairValid A₁ A₂ P₁ P₂) :
    K (A₁ + A₂) (P₁ + P₂) ≤ K A₁ P₁ + K A₂ P₂ := sorry

/-- T9-F Finite-family form allowing dry sub-faces (`P i = 0 → A i = 0`, `K 0 0 = 0`). -/
theorem conveyance_subadditive_finset {ι : Type*} (s : Finset ι) (A P : ι → ℝ)
    (h : DrySubfacesValid s A P) :
    K (∑ i ∈ s, A i) (∑ i ∈ s, P i) ≤ ∑ i ∈ s, K (A i) (P i) := sorry

/-- T9-HE Sub-additivity under the Horton–Einstein composite roughness of the coarse face. -/
theorem conveyance_subadditive_HE {ι : Type*} (s : Finset ι) (A P n : ι → ℝ)
    (h : HortonEinsteinValid s A P n) :
    Kn (∑ i ∈ s, A i) (∑ i ∈ s, P i) (nHE s P n) ≤ ∑ i ∈ s, Kn (A i) (P i) (n i) := sorry

/-- T9-lin Scope guard: under **linear** wetted-perimeter-weighted roughness the inequality is
false. Sub-faces `(A, P, n) = (10, 1, 1/10)` and `(1, 10, 1/100)` give `n_P = 1/55` and a coarse
conveyance of exactly `605`, which exceeds the sum of the sub-face conveyances. -/
theorem conveyance_not_subadditive_linear_nP :
    nLin Finset.univ ![(1 : ℝ), 10] ![1 / 10, 1 / 100] = 1 / 55 ∧
      Kn (∑ i : Fin 2, ![(10 : ℝ), 1] i) (∑ i : Fin 2, ![(1 : ℝ), 10] i)
        (nLin Finset.univ ![(1 : ℝ), 10] ![1 / 10, 1 / 100]) = 605 ∧
      ∑ i : Fin 2, Kn (![(10 : ℝ), 1] i) (![(1 : ℝ), 10] i) (![(1 / 10 : ℝ), 1 / 100] i) < 605 :=
  sorry

/-- T9-int Scope guard: if the two sub-faces share an interior interface so that the coarse
perimeter is **less** than `P₁ + P₂`, sub-additivity fails
(`A₁ = A₂ = P₁ = P₂ = 1`, coarse `P = 1`: `ΣK = 2 < K(2, 1) = 2^(5/3)`). -/
theorem conveyance_not_subadditive_interior_perimeter :
    K 1 1 + K 1 1 < K (1 + 1) 1 := sorry

end FloodLeanSubgridHtabBias
