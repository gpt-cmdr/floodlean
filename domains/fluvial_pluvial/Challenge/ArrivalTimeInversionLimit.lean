module

public import FloodLeanFluvialPluvial.Spec.ArrivalTimeInversionLimit

/-! Frozen challenge statements for `ArrivalTimeInversionLimit`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanFluvialPluvial.ArrivalTimeInversionLimit

open FloodLeanFluvialPluvial

/-- AT.1 In a separated regime at most one source is active at any time. -/
theorem separated_one_source_active {ι : Type*} (dF dP : ι → ℝ → ℝ) (τ : ℝ)
    (hS : SeparatedRegime dF dP τ) (c : ι) (t : ℝ) : dF c t = 0 ∨ dP c t = 0 := sorry

/-- AT.2 Soundness: in a separated regime with wet peaks the arrival-time classifier recovers
the physical source of every cell. -/
theorem arrival_sound {ι : Type*} (dF dP : ι → ℝ → ℝ) (τ : ℝ) (tpk : ι → ℝ)
    (hS : SeparatedRegime dF dP τ) (hW : WetAtPeak dF dP tpk) (c : ι) :
    arrivalClassify τ tpk c = physLabel dF dP tpk c := sorry

/-- AT.3 In a separated regime with wet peaks the classifier has zero misclassification. -/
theorem arrival_zero_error {ι : Type*} [Fintype ι] (dF dP : ι → ℝ → ℝ) (τ : ℝ) (tpk : ι → ℝ)
    (hS : SeparatedRegime dF dP τ) (hW : WetAtPeak dF dP tpk) :
    misclassified (physLabel dF dP tpk) τ tpk = ∅ := sorry

/-- AT.4 In a separated regime with wet peaks every pluvial peak strictly precedes every fluvial
peak. -/
theorem separated_peak_order {ι : Type*} (dF dP : ι → ℝ → ℝ) (τ : ℝ) (tpk : ι → ℝ)
    (hS : SeparatedRegime dF dP τ) (hW : WetAtPeak dF dP tpk) (a b : ι)
    (ha : physLabel dF dP tpk a = .pluvial) (hb : physLabel dF dP tpk b = .fluvial) :
    tpk a < tpk b := sorry

/-- AT.5 `C5`: under a timing inversion every threshold misclassifies the pluvial cell or the
fluvial cell. -/
theorem timing_inversion_misclassifies {ι : Type*} (phys : ι → Label) (tpk : ι → ℝ) (a b : ι)
    (h : TimingInversion phys tpk a b) (τ : ℝ) :
    arrivalClassify τ tpk a ≠ phys a ∨ arrivalClassify τ tpk b ≠ phys b := sorry

/-- AT.6 `C5`: under a timing inversion every single-threshold classifier has at least one
misclassified cell. -/
theorem timing_inversion_error_pos {ι : Type*} [Fintype ι] (phys : ι → Label) (tpk : ι → ℝ)
    (a b : ι) (h : TimingInversion phys tpk a b) (τ : ℝ) :
    1 ≤ (misclassified phys τ tpk).card := sorry

/-- AT.7 `C5`: under a timing inversion no threshold is error-free. -/
theorem no_perfect_threshold_of_inversion {ι : Type*} [Fintype ι] (phys : ι → Label)
    (tpk : ι → ℝ) (a b : ι) (h : TimingInversion phys tpk a b) :
    ¬ ∃ τ, misclassified phys τ tpk = ∅ := sorry

/-- AT.8 Exact characterisation: for a `fluvial`/`pluvial` labelling, an error-free threshold
exists iff every pluvial peak strictly precedes every fluvial peak. -/
theorem perfect_threshold_iff {ι : Type*} [Fintype ι] (phys : ι → Label) (tpk : ι → ℝ)
    (hFP : ∀ c, phys c = .fluvial ∨ phys c = .pluvial) :
    (∃ τ, misclassified phys τ tpk = ∅) ↔
      ∀ a b, phys a = .pluvial → phys b = .fluvial → tpk a < tpk b := sorry

/-- AT.9 The unit triangular hydrograph equals `1` at its peak time. -/
theorem bump_self (t₀ : ℝ) : bump t₀ t₀ = 1 := sorry

/-- AT.10 The unit triangular hydrograph never exceeds `1`. -/
theorem bump_le_one (t₀ s : ℝ) : bump t₀ s ≤ 1 := sorry

/-- AT.11 `t₀` is a global peak time of `bump t₀`. -/
theorem bump_isPeakTime (t₀ : ℝ) : IsPeakTime (bump t₀) t₀ := sorry

/-- AT.12 `C5` slow-draining pluvial depression: purely pluvial depth peaking at `t = 2` after
the threshold `τ = 1` is classified `fluvial`. -/
theorem c5_slow_pluvial_depression :
    ∃ (dF dP : Fin 1 → ℝ → ℝ) (tpk : Fin 1 → ℝ) (τ : ℝ),
      WetAtPeak dF dP tpk ∧ (∀ c, IsPeakTime (totalDepth dF dP c) (tpk c)) ∧
      physLabel dF dP tpk 0 = .pluvial ∧ arrivalClassify τ tpk 0 = .fluvial := sorry

/-- AT.13 `C5` fast tributary: purely fluvial depth peaking at `t = 1/2`, before the threshold
`τ = 1`, is classified `pluvial`. -/
theorem c5_fast_tributary :
    ∃ (dF dP : Fin 1 → ℝ → ℝ) (tpk : Fin 1 → ℝ) (τ : ℝ),
      WetAtPeak dF dP tpk ∧ (∀ c, IsPeakTime (totalDepth dF dP c) (tpk c)) ∧
      physLabel dF dP tpk 0 = .fluvial ∧ arrivalClassify τ tpk 0 = .pluvial := sorry

/-- AT.14 `C5` physical scope theorem: a two-cell field — a slow-draining pluvial depression
peaking at `t = 2` and a fast fluvial tributary peaking at `t = 1` — with wet, genuine peaks is a
timing inversion; every single threshold misclassifies at least one cell, and no separated
regime exists for any `τ`. -/
theorem c5_any_threshold_fails :
    ∃ (dF dP : Fin 2 → ℝ → ℝ) (tpk : Fin 2 → ℝ),
      WetAtPeak dF dP tpk ∧ (∀ c, IsPeakTime (totalDepth dF dP c) (tpk c)) ∧
      TimingInversion (physLabel dF dP tpk) tpk 0 1 ∧
      (∀ τ, 1 ≤ (misclassified (physLabel dF dP tpk) τ tpk).card) ∧
      (∀ τ, ¬ SeparatedRegime dF dP τ) := sorry

end FloodLeanFluvialPluvial.ArrivalTimeInversionLimit
