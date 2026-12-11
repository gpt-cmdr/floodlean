module

public import FloodLeanSubdomainInterface.Spec.InterfaceFluxConservation
public import FloodLeanSubdomainInterface.Proof.InterfaceFluxConservation

/-! Non-vacuity witnesses for `InterfaceFluxConservation`. -/

@[expose] public section

noncomputable section

namespace FloodLeanSubdomainInterface.InterfaceFluxConservation

/-- W.IF Non-vacuity witness for `SkewInterfaceExchange`: a 2-cell mesh split into two
subdomains (`cell 0 ∈ A`, `cell 1 ∈ B`) with a nonzero interface flux `q 0 1 = 3/2`,
`q 1 0 = -3/2`, and unit time step. -/
theorem skewInterfaceExchange_witness :
    ∃ (q : Fin 2 → Fin 2 → ℝ) (dt : ℝ), SkewInterfaceExchange q dt ∧
      dt = 1 ∧ q 0 1 = 3 / 2 ∧ q 1 0 = -(3 / 2) := by
  refine ⟨fun i j => if i = 0 ∧ j = 1 then 3 / 2 else if i = 1 ∧ j = 0 then -(3 / 2) else 0,
    1, ⟨?_, by norm_num⟩, rfl, by simp, by simp⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

end FloodLeanSubdomainInterface.InterfaceFluxConservation
