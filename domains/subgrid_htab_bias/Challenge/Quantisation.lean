module

public import FloodLeanSubgridHtabBias.Spec.Filter

/-! Frozen challenge statements for `Quantisation`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

noncomputable section

open Set

namespace FloodLeanSubgridHtabBias

/-- T6 Knot perturbation bound: equal-length strictly increasing tables with knot errors
`|z̃ - z| ≤ δz`, `|Ṽ - V| ≤ δV`, first values `0`, and `|chord slope| ≤ M` for `T` (`M ≥ 0`) give
`|V̂_T̃(x) - V̂_T(x)| ≤ δV + M δz` on the common range. No `2 δz < min spacing` hypothesis. -/
theorem f32_perturbation_bound {T T' : List (ℝ × ℝ)} {δz δV M : ℝ}
    (h : PerturbationValid T T' δz δV M) (sa : ℝ) {x : ℝ}
    (hx : x ∈ Icc (max (T.head h.nonempty).1 (T'.head h.nonempty').1)
      (min (T.getLast h.nonempty).1 (T'.getLast h.nonempty').1)) :
    |tabV T' sa x - tabV T sa x| ≤ δV + M * δz := sorry

end FloodLeanSubgridHtabBias
