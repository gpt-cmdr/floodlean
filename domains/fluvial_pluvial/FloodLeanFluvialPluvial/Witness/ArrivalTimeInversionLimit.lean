module

public import FloodLeanFluvialPluvial.Spec.ArrivalTimeInversionLimit
public import FloodLeanFluvialPluvial.Proof.ArrivalTimeInversionLimit

/-! Non-vacuity witnesses for `ArrivalTimeInversionLimit`. -/

@[expose] public section

noncomputable section

namespace FloodLeanFluvialPluvial.ArrivalTimeInversionLimit

open FloodLeanFluvialPluvial

private lemma bump_nonneg (t₀ t : ℝ) : 0 ≤ bump t₀ t := le_max_left _ _

private lemma bump_eq_zero (t₀ t : ℝ) (h : 1 ≤ |t - t₀|) : bump t₀ t = 0 :=
  max_eq_left (by linarith)

/-- W.AT1 Non-vacuity witness for `SeparatedRegime` (jointly with `WetAtPeak`): cell `0` is a
pluvial pond `bump 0` that has receded after `τ = 1`, cell `1` a fluvial wave `bump 3` that
arrives after `τ = 1`; peaks at `0` and `3` are wet and the physical labels are `pluvial` and
`fluvial`. -/
theorem separatedRegime_witness :
    ∃ (dF dP : Fin 2 → ℝ → ℝ) (τ : ℝ), SeparatedRegime dF dP τ ∧
      ∃ tpk : Fin 2 → ℝ, WetAtPeak dF dP tpk ∧
        physLabel dF dP tpk 0 = .pluvial ∧ physLabel dF dP tpk 1 = .fluvial := by
  refine ⟨fun c t => if c = 0 then 0 else bump 3 t, fun c t => if c = 0 then bump 0 t else 0, 1,
    ⟨fun c t => ?_, fun c t => ?_, fun c t ht => ?_, fun c t ht => ?_⟩,
    fun c => if c = 0 then 0 else 3, ⟨fun c => ?_⟩, ?_, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact bump_nonneg _ _
  · split_ifs
    · exact bump_nonneg _ _
    · exact le_rfl
  · split_ifs
    · rfl
    · have h3 : (1 : ℝ) ≤ 3 - t := by linarith
      exact bump_eq_zero 3 t (by rw [abs_sub_comm]; exact h3.trans (le_abs_self _))
  · split_ifs
    · exact bump_eq_zero 0 t (by rw [sub_zero]; exact ht.le.trans (le_abs_self _))
    · rfl
  · fin_cases c <;> simp [totalDepth, bump_self]
  · simp [physLabel, bump_self]
  · simp [physLabel, bump_self]

/-- W.AT2 Non-vacuity witness for `WetAtPeak` (jointly with `SeparatedRegime`). -/
theorem wetAtPeak_witness :
    ∃ (dF dP : Fin 2 → ℝ → ℝ) (tpk : Fin 2 → ℝ), WetAtPeak dF dP tpk ∧
      ∃ τ, SeparatedRegime dF dP τ := by
  obtain ⟨dF, dP, τ, hS, tpk, hW, -⟩ := separatedRegime_witness
  exact ⟨dF, dP, tpk, hW, τ, hS⟩

/-- W.AT3 Non-vacuity witness for `TimingInversion`: a pluvial cell peaking at `2` and a
fluvial cell peaking at `1`. -/
theorem timingInversion_witness :
    ∃ (phys : Fin 2 → Label) (tpk : Fin 2 → ℝ) (a b : Fin 2),
      TimingInversion phys tpk a b ∧ a ≠ b :=
  ⟨![Label.pluvial, Label.fluvial], ![2, 1], 0, 1, ⟨rfl, rfl, by norm_num⟩, by decide⟩

end FloodLeanFluvialPluvial.ArrivalTimeInversionLimit
