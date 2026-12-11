module

public import FloodLeanFluvialPluvial.Spec.Labels

/-!
# Spec `ArrivalTimeInversionLimit` (arrival-time separation vs a 2-source depth decomposition)

Formal specification of the arrival-time flood-source rule against a physical two-source depth
decomposition on a finite set of cells `ι`.

* `dF c t`, `dP c t` are idealised additive fluvial and pluvial depth contributions of cell `c` at
  time `t`; `totalDepth` is their sum and `IsPeakTime h t` says `t` is a global maximiser of `h`.
  (By contrast, Perrini et al. 2024/2025 use a passive tracer for model-based source-presence
  mapping rather than an additive peak-depth decomposition; validating `physLabel` against a
  hydrodynamic model requires an explicit peak-time depth decomposition or bounded-interaction
  differential runs.)
* `tpk c` is the observed peak time of cell `c`. The single-threshold arrival-time classifier
  `arrivalClassify τ tpk` labels a cell `fluvial` iff `τ < tpk c` (later peak) and `pluvial`
  otherwise.
* `physLabel dF dP tpk c` is the physical ground truth: `fluvial` iff the fluvial contribution
  strictly dominates the depth at the observed peak, otherwise `pluvial`.
* `SeparatedRegime dF dP τ`: non-negative contributions, the fluvial wave has not arrived by
  `τ` and the pluvial ponding has receded after `τ`. `WetAtPeak dF dP tpk`: every cell is wet at
  its observed peak.
* `TimingInversion phys tpk a b`: a pluvial cell `a` peaks no earlier than a fluvial cell `b`
  (slow-draining ponded depression, or a fast tributary peaking before local ponding).
* `misclassified phys τ tpk` is the set of cells the classifier gets wrong; `bump t₀` is the unit
  triangular hydrograph peaking at `t₀`.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `ArrivalTimeInversionLimit`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Two-source additive depth decomposition `dF`, `dP` as exact given data; nonlinear hydrodynamic interaction and tracer-presence vs peak-depth mapping (cf. Perrini et al. 2024/2025 source-presence framework) NOT modelled | abstract-input | Model-level additive depth decomposition (not directly produced by Perrini tracer presence) | `probe_at_separated_regime_exact` (standalone L1 model probe; compiled-engine L2 pending) |
| Single global threshold `τ` on peak time; the reference implementation instead seeds on pairwise peak-time differences `>= delta_t` and grows regions | abstract-input | `HdfFluvialPluvial.py` pairwise seeding & region growth (`_find_boundary_pairs`, `_grow_regions`) | `probe_at_pairwise_delta_t_vs_threshold` (standalone L1 model probe; compiled-engine L2 pending) |
| Reference label `physLabel` = source strictly dominating depth at observed peak (ties go to `pluvial`); tracer-presence, volume- or duration-weighted attribution NOT modelled | abstract-input | Peak-depth dominance definition (model-level) | `probe_at_separated_regime_exact` (standalone L1 model probe; compiled-engine L2 pending) |
| Slow-draining pluvial depression peaking after `τ` | skipped-branch | `C5` timing inversion (model-level) | `probe_c5_timing_inversion_counterexample` (standalone L1 model probe; compiled-engine L2 pending) |
| Fast tributary peaking before local ponding | skipped-branch | `C5` timing inversion (model-level) | `probe_c5_timing_inversion_counterexample` (standalone L1 model probe; compiled-engine L2 pending) |
| Triangular unit hydrographs `bump t₀` for the explicit `C5` witnesses | abstract-input | Idealised hydrograph shape (model-level) | `probe_c5_timing_inversion_counterexample` (instantiates `bump` triangles & checks peaks/labels; standalone L1) |
| Exact threshold-separability criterion `AT.8` across general finite binary peak-time fields | abstract-input | Finite-field threshold sweep (model-level) | `probe_at_threshold_sweep_error_floor` (standalone L1 model probe; compiled-engine L2 pending) |
-/

@[expose] public section

noncomputable section

namespace FloodLeanFluvialPluvial.ArrivalTimeInversionLimit

open FloodLeanFluvialPluvial

/-- Single-threshold arrival-time classifier: later peak (`τ < tpk c`) is `fluvial`. -/
def arrivalClassify {ι : Type*} (τ : ℝ) (tpk : ι → ℝ) (c : ι) : Label :=
  if τ < tpk c then .fluvial else .pluvial

/-- Total depth of the two-source decomposition. -/
def totalDepth {ι : Type*} (dF dP : ι → ℝ → ℝ) (c : ι) (t : ℝ) : ℝ :=
  dF c t + dP c t

/-- `t` is a global peak time of the hydrograph `h`. -/
def IsPeakTime (h : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ s, h s ≤ h t

/-- Model-level reference label: `fluvial` iff the additive fluvial depth strictly dominates
pluvial depth at the observed peak, otherwise `pluvial`. -/
def physLabel {ι : Type*} (dF dP : ι → ℝ → ℝ) (tpk : ι → ℝ) (c : ι) : Label :=
  if dP c (tpk c) < dF c (tpk c) then .fluvial else .pluvial

/-- Cells misclassified by the threshold classifier against the labelling `phys`. -/
def misclassified {ι : Type*} [Fintype ι] (phys : ι → Label) (τ : ℝ) (tpk : ι → ℝ) :
    Finset ι :=
  Finset.univ.filter fun c => arrivalClassify τ tpk c ≠ phys c

/-- Unit triangular hydrograph peaking at `t₀`. -/
def bump (t₀ t : ℝ) : ℝ :=
  max 0 (1 - |t - t₀|)

/-- Separated timing regime: non-negative contributions, no fluvial depth up to `τ`, no pluvial
depth after `τ`. -/
structure SeparatedRegime {ι : Type*} (dF dP : ι → ℝ → ℝ) (τ : ℝ) : Prop where
  fNonneg : ∀ c t, 0 ≤ dF c t
  pNonneg : ∀ c t, 0 ≤ dP c t
  fluvialLate : ∀ c t, t ≤ τ → dF c t = 0
  pluvialEarly : ∀ c t, τ < t → dP c t = 0

/-- Every cell is wet at its observed peak time. -/
structure WetAtPeak {ι : Type*} (dF dP : ι → ℝ → ℝ) (tpk : ι → ℝ) : Prop where
  wet : ∀ c, 0 < totalDepth dF dP c (tpk c)

/-- Timing inversion: a pluvial cell `a` peaks no earlier than a fluvial cell `b`. -/
structure TimingInversion {ι : Type*} (phys : ι → Label) (tpk : ι → ℝ) (a b : ι) : Prop where
  pluvialCell : phys a = .pluvial
  fluvialCell : phys b = .fluvial
  inverted : tpk b ≤ tpk a

end FloodLeanFluvialPluvial.ArrivalTimeInversionLimit
