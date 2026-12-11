module

public import FloodLeanFluvialPluvial.Spec.ArrivalTimeInversionLimit

/-!
Proof plan — `ArrivalTimeInversionLimit` (`AT.1`–`AT.14`)
Strategy: In a separated regime at most one source is active at any time, so a cell peaking
after `τ` has only fluvial depth (positive, because it is wet) and a cell peaking at or before
`τ` has only pluvial depth: the threshold classifier reproduces the physical label exactly, and
pluvial peaks strictly precede fluvial peaks. Conversely, for a two-valued labelling a perfect
threshold exists iff every pluvial peak precedes every fluvial peak (take `τ` as the latest
pluvial peak, or below every peak when there is none); a timing inversion therefore forces at
least one misclassified cell for every `τ` (`C5`). Explicit triangular hydrographs give the
slow-draining depression, the fast tributary, and a two-cell field on which every threshold
fails and no separated regime exists.
Lemmas: `separated_one_source_active` · `arrival_sound` · `arrival_zero_error` ·
  `separated_peak_order` · `timing_inversion_misclassifies` · `timing_inversion_error_pos` ·
  `no_perfect_threshold_of_inversion` · `perfect_threshold_iff` · `bump_self` · `bump_le_one` ·
  `bump_isPeakTime` · `c5_slow_pluvial_depression` · `c5_fast_tributary` ·
  `c5_any_threshold_fails` (all proved)
Paired probes (standalone L1 model probes; compiled-engine L2 pending):
  `probe_at_separated_regime_exact`, `probe_at_pairwise_delta_t_vs_threshold`,
  `probe_at_threshold_sweep_error_floor`, `probe_c5_timing_inversion_counterexample`
first_unjustified_step: That a hydraulic model's tracer or two-run differential output equals an exact additive decomposition `dF + dP` of the simulated depth (nonlinear interaction of the two sources ignored), and that the reference pairwise `delta_t` seeding behaves like a single global threshold on the cells concerned, is assumed rather than kernel-checked.
-/

@[expose] public section

noncomputable section

namespace FloodLeanFluvialPluvial.ArrivalTimeInversionLimit

open FloodLeanFluvialPluvial

/-- AT.1 In a separated regime at most one source is active at any time. -/
theorem separated_one_source_active {ι : Type*} (dF dP : ι → ℝ → ℝ) (τ : ℝ)
    (hS : SeparatedRegime dF dP τ) (c : ι) (t : ℝ) : dF c t = 0 ∨ dP c t = 0 := by
  by_cases h : t ≤ τ
  · exact Or.inl (hS.fluvialLate c t h)
  · exact Or.inr (hS.pluvialEarly c t (not_le.1 h))

/-- AT.2 Soundness: in a separated regime with wet peaks the arrival-time classifier recovers
the physical source of every cell. -/
theorem arrival_sound {ι : Type*} (dF dP : ι → ℝ → ℝ) (τ : ℝ) (tpk : ι → ℝ)
    (hS : SeparatedRegime dF dP τ) (hW : WetAtPeak dF dP tpk) (c : ι) :
    arrivalClassify τ tpk c = physLabel dF dP tpk c := by
  unfold arrivalClassify physLabel
  by_cases h : τ < tpk c
  · have hP : dP c (tpk c) = 0 := hS.pluvialEarly c (tpk c) h
    have hw := hW.wet c
    unfold totalDepth at hw
    rw [hP] at hw ⊢
    rw [ite_eq_left h, ite_eq_left (by linarith)]
  · have hF : dF c (tpk c) = 0 := hS.fluvialLate c (tpk c) (not_lt.1 h)
    rw [hF, ite_eq_right h, ite_eq_right (not_lt.2 (hS.pNonneg c (tpk c)))]

/-- AT.3 In a separated regime with wet peaks the classifier has zero misclassification. -/
theorem arrival_zero_error {ι : Type*} [Fintype ι] (dF dP : ι → ℝ → ℝ) (τ : ℝ) (tpk : ι → ℝ)
    (hS : SeparatedRegime dF dP τ) (hW : WetAtPeak dF dP tpk) :
    misclassified (physLabel dF dP tpk) τ tpk = ∅ := by
  unfold misclassified
  rw [Finset.filter_eq_empty_iff]
  intro c _ h
  exact h (arrival_sound dF dP τ tpk hS hW c)

/-- AT.4 In a separated regime with wet peaks every pluvial peak strictly precedes every fluvial
peak. -/
theorem separated_peak_order {ι : Type*} (dF dP : ι → ℝ → ℝ) (τ : ℝ) (tpk : ι → ℝ)
    (hS : SeparatedRegime dF dP τ) (hW : WetAtPeak dF dP tpk) (a b : ι)
    (ha : physLabel dF dP tpk a = .pluvial) (hb : physLabel dF dP tpk b = .fluvial) :
    tpk a < tpk b := by
  have ha' := (arrival_sound dF dP τ tpk hS hW a).trans ha
  have hb' := (arrival_sound dF dP τ tpk hS hW b).trans hb
  unfold arrivalClassify at ha' hb'
  have h1 : ¬ τ < tpk a := fun h => by rw [ite_eq_left h] at ha'; exact Label.noConfusion ha'
  have h2 : τ < tpk b := by
    by_contra h; rw [ite_eq_right h] at hb'; exact Label.noConfusion hb'
  linarith [not_lt.1 h1]

/-- AT.5 `C5`: under a timing inversion every threshold misclassifies the pluvial cell or the
fluvial cell. -/
theorem timing_inversion_misclassifies {ι : Type*} (phys : ι → Label) (tpk : ι → ℝ) (a b : ι)
    (h : TimingInversion phys tpk a b) (τ : ℝ) :
    arrivalClassify τ tpk a ≠ phys a ∨ arrivalClassify τ tpk b ≠ phys b := by
  unfold arrivalClassify
  rw [h.pluvialCell, h.fluvialCell]
  by_cases ha : τ < tpk a
  · left; rw [ite_eq_left ha]; exact Label.noConfusion
  · right
    have hb : ¬ τ < tpk b := fun hb => ha (lt_of_lt_of_le hb h.inverted)
    rw [ite_eq_right hb]; exact Label.noConfusion

/-- AT.6 `C5`: under a timing inversion every single-threshold classifier has at least one
misclassified cell. -/
theorem timing_inversion_error_pos {ι : Type*} [Fintype ι] (phys : ι → Label) (tpk : ι → ℝ)
    (a b : ι) (h : TimingInversion phys tpk a b) (τ : ℝ) :
    1 ≤ (misclassified phys τ tpk).card := by
  apply Finset.card_pos.2
  rcases timing_inversion_misclassifies phys tpk a b h τ with h1 | h1
  · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
  · exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩

/-- AT.7 `C5`: under a timing inversion no threshold is error-free. -/
theorem no_perfect_threshold_of_inversion {ι : Type*} [Fintype ι] (phys : ι → Label)
    (tpk : ι → ℝ) (a b : ι) (h : TimingInversion phys tpk a b) :
    ¬ ∃ τ, misclassified phys τ tpk = ∅ := by
  rintro ⟨τ, hτ⟩
  have := timing_inversion_error_pos phys tpk a b h τ
  rw [hτ, Finset.card_empty] at this
  exact absurd this (by norm_num)

/-- AT.8 Exact characterisation: for a `fluvial`/`pluvial` labelling, an error-free threshold
exists iff every pluvial peak strictly precedes every fluvial peak. -/
theorem perfect_threshold_iff {ι : Type*} [Fintype ι] (phys : ι → Label) (tpk : ι → ℝ)
    (hFP : ∀ c, phys c = .fluvial ∨ phys c = .pluvial) :
    (∃ τ, misclassified phys τ tpk = ∅) ↔
      ∀ a b, phys a = .pluvial → phys b = .fluvial → tpk a < tpk b := by
  have hzero : ∀ τ, misclassified phys τ tpk = ∅ ↔ ∀ c, arrivalClassify τ tpk c = phys c := by
    intro τ
    unfold misclassified
    rw [Finset.filter_eq_empty_iff]
    exact ⟨fun h c => not_not.1 (h (Finset.mem_univ c)), fun h c _ hc => hc (h c)⟩
  constructor
  · rintro ⟨τ, hτ⟩ a b ha hb
    have hc := (hzero τ).1 hτ
    have ha' := hc a
    have hb' := hc b
    rw [ha] at ha'
    rw [hb] at hb'
    unfold arrivalClassify at ha' hb'
    have h1 : ¬ τ < tpk a := fun h => by rw [ite_eq_left h] at ha'; exact Label.noConfusion ha'
    have h2 : τ < tpk b := by
      by_contra h; rw [ite_eq_right h] at hb'; exact Label.noConfusion hb'
    linarith [not_lt.1 h1]
  · intro hsep
    set S := Finset.univ.filter fun c => phys c = .pluvial with hS
    by_cases hne : S.Nonempty
    · refine ⟨S.sup' hne tpk, (hzero _).2 fun c => ?_⟩
      unfold arrivalClassify
      rcases hFP c with hc | hc
      · rw [hc, ite_eq_left]
        rw [Finset.sup'_lt_iff]
        intro a ha
        exact hsep a c (Finset.mem_filter.1 ha).2 hc
      · rw [hc, ite_eq_right]
        exact not_lt.2 (Finset.le_sup' tpk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩))
    · refine ⟨-(∑ c, |tpk c|) - 1, (hzero _).2 fun c => ?_⟩
      have hcF : phys c = .fluvial := by
        rcases hFP c with hc | hc
        · exact hc
        · exact absurd ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩ hne
      unfold arrivalClassify
      rw [hcF, ite_eq_left]
      have h1 : |tpk c| ≤ ∑ c, |tpk c| :=
        Finset.single_le_sum (f := fun c => |tpk c|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ c)
      linarith [neg_abs_le (tpk c)]

/-- AT.9 The unit triangular hydrograph equals `1` at its peak time. -/
theorem bump_self (t₀ : ℝ) : bump t₀ t₀ = 1 := by
  simp [bump]

/-- AT.10 The unit triangular hydrograph never exceeds `1`. -/
theorem bump_le_one (t₀ s : ℝ) : bump t₀ s ≤ 1 :=
  max_le (by norm_num) (by linarith [abs_nonneg (s - t₀)])

/-- AT.11 `t₀` is a global peak time of `bump t₀`. -/
theorem bump_isPeakTime (t₀ : ℝ) : IsPeakTime (bump t₀) t₀ := fun s => by
  rw [bump_self]; exact bump_le_one t₀ s

/-- AT.12 `C5` slow-draining pluvial depression: purely pluvial depth peaking at `t = 2` after
the threshold `τ = 1` is classified `fluvial`. -/
theorem c5_slow_pluvial_depression :
    ∃ (dF dP : Fin 1 → ℝ → ℝ) (tpk : Fin 1 → ℝ) (τ : ℝ),
      WetAtPeak dF dP tpk ∧ (∀ c, IsPeakTime (totalDepth dF dP c) (tpk c)) ∧
      physLabel dF dP tpk 0 = .pluvial ∧ arrivalClassify τ tpk 0 = .fluvial := by
  refine ⟨fun _ _ => 0, fun _ t => bump 2 t, fun _ => 2, 1, ⟨fun c => ?_⟩, fun c s => ?_, ?_, ?_⟩
  · simp only [totalDepth, zero_add, bump_self]; norm_num
  · simp only [totalDepth, zero_add]; exact bump_isPeakTime 2 s
  · simp only [physLabel, bump_self]; norm_num
  · simp only [arrivalClassify]; norm_num

/-- AT.13 `C5` fast tributary: purely fluvial depth peaking at `t = 1/2`, before the threshold
`τ = 1`, is classified `pluvial`. -/
theorem c5_fast_tributary :
    ∃ (dF dP : Fin 1 → ℝ → ℝ) (tpk : Fin 1 → ℝ) (τ : ℝ),
      WetAtPeak dF dP tpk ∧ (∀ c, IsPeakTime (totalDepth dF dP c) (tpk c)) ∧
      physLabel dF dP tpk 0 = .fluvial ∧ arrivalClassify τ tpk 0 = .pluvial := by
  refine ⟨fun _ t => bump (1 / 2) t, fun _ _ => 0, fun _ => 1 / 2, 1, ⟨fun c => ?_⟩,
    fun c s => ?_, ?_, ?_⟩
  · simp only [totalDepth, add_zero, bump_self]; norm_num
  · simp only [totalDepth, add_zero]; exact bump_isPeakTime (1 / 2) s
  · simp only [physLabel, bump_self]; norm_num
  · simp only [arrivalClassify]; norm_num

/-- AT.14 `C5` physical scope theorem: a two-cell field — a slow-draining pluvial depression
peaking at `t = 2` and a fast fluvial tributary peaking at `t = 1` — with wet, genuine peaks is a
timing inversion; every single threshold misclassifies at least one cell, and no separated
regime exists for any `τ`. -/
theorem c5_any_threshold_fails :
    ∃ (dF dP : Fin 2 → ℝ → ℝ) (tpk : Fin 2 → ℝ),
      WetAtPeak dF dP tpk ∧ (∀ c, IsPeakTime (totalDepth dF dP c) (tpk c)) ∧
      TimingInversion (physLabel dF dP tpk) tpk 0 1 ∧
      (∀ τ, 1 ≤ (misclassified (physLabel dF dP tpk) τ tpk).card) ∧
      (∀ τ, ¬ SeparatedRegime dF dP τ) := by
  let dF : Fin 2 → ℝ → ℝ := fun c t => if c = 0 then 0 else bump 1 t
  let dP : Fin 2 → ℝ → ℝ := fun c t => if c = 0 then bump 2 t else 0
  let tpk : Fin 2 → ℝ := fun c => if c = 0 then 2 else 1
  have hW : WetAtPeak dF dP tpk := ⟨fun c => by
    fin_cases c <;> simp [dF, dP, tpk, totalDepth, bump_self]⟩
  have hPk : ∀ c, IsPeakTime (totalDepth dF dP c) (tpk c) := by
    intro c s
    fin_cases c
    · simp only [dF, dP, tpk, totalDepth]; simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte,
        zero_add]; exact bump_isPeakTime 2 s
    · simp only [dF, dP, tpk, totalDepth]; simp only [Fin.mk_one, Fin.isValue, one_ne_zero,
        ↓reduceIte, add_zero]; exact bump_isPeakTime 1 s
  have hI : TimingInversion (physLabel dF dP tpk) tpk 0 1 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [physLabel, dF, dP, tpk, bump_self]
    · simp [physLabel, dF, dP, tpk, bump_self]
    · simp only [tpk]; norm_num
  refine ⟨dF, dP, tpk, hW, hPk, hI, timing_inversion_error_pos _ tpk 0 1 hI, ?_⟩
  intro τ hS
  exact no_perfect_threshold_of_inversion _ tpk 0 1 hI ⟨τ, arrival_zero_error dF dP τ tpk hS hW⟩

end FloodLeanFluvialPluvial.ArrivalTimeInversionLimit
