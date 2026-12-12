module

public import FloodLeanSubgridHtabBias.Spec.Budget

/-! Frozen challenge statements for `Budget`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FloodLeanSubgridHtabBias

/-- T8 Exact telescoping storage error budget with per-term bounds (conditional on the term bounds
delivered by `T3`–`T7`): `E = I + F + Q + G` and
`-(δV + M δz) - Gb ≤ E ≤ Ib + τ sa + (δV + M δz) + Gb`. There is no sign statement for `E`. -/
theorem storage_error_budget (S : StageValues) {τ sa δz δV M Ib Gb : ℝ}
    (h : BudgetValid S τ sa δz δV M Ib Gb) :
    S.E = S.I + S.F + S.Q + S.G ∧
      -(δV + M * δz) - Gb ≤ S.E ∧
      S.E ≤ Ib + τ * sa + (δV + M * δz) + Gb := sorry

/-- T8-wired The budget on concrete objects, discharging the filter, quantisation and `∇z` terms
from `T4`, `T6` and `T7` (interpolation and filter terms merged against exact storage). -/
theorem storage_error_budget_wired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {b z : Ω → ℝ}
    {zbar : ℝ} {Tτ Tf : List (ℝ × ℝ)} {sa τ δz δV M : ℝ}
    (h : BudgetWiredValid μ b z zbar Tτ Tf sa τ δz δV M) :
    tabV Tf sa zbar - ∫ ω, max 0 (z ω - b ω) ∂μ =
        (tabV Tτ sa zbar - storage μ b zbar) + (tabV Tf sa zbar - tabV Tτ sa zbar) +
          gradzTerm μ b z zbar ∧
      -(δV + M * δz) - ∫ ω, |z ω - zbar| ∂μ ≤
        tabV Tf sa zbar - ∫ ω, max 0 (z ω - b ω) ∂μ ∧
      tabV Tf sa zbar - ∫ ω, max 0 (z ω - b ω) ∂μ ≤
        τ * sa + (δV + M * δz) + ∫ ω, |z ω - zbar| ∂μ := sorry

/-- T8-sign The total storage error has no sign: two instances satisfying every hypothesis of the
wired budget have `E = +1/2` and `E = -1/2`. -/
theorem storage_error_not_signed :
    ∃ (T : List (ℝ × ℝ)) (sa τ δz δV M zbar : ℝ) (b₁ b₂ z : Fin 2 → ℝ),
      BudgetWiredValid (pixelMeasure 2 (1 / 2)) b₁ z zbar T T sa τ δz δV M ∧
      BudgetWiredValid (pixelMeasure 2 (1 / 2)) b₂ z zbar T T sa τ δz δV M ∧
      tabV T sa zbar - ∫ ω, max 0 (z ω - b₁ ω) ∂(pixelMeasure 2 (1 / 2)) = 1 / 2 ∧
      tabV T sa zbar - ∫ ω, max 0 (z ω - b₂ ω) ∂(pixelMeasure 2 (1 / 2)) = -(1 / 2) := sorry

end FloodLeanSubgridHtabBias
