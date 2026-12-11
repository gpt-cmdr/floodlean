module

public import FloodLeanFluvialPluvial.Spec.Labels

/-!
# Spec `AreaFilterIdempotency` (minimum-area post-filter: `C4` flip oscillation vs absorption)

Formal specification of the minimum-polygon-area post-filter (`min_polygon_area_acres`) applied
to the dissolved flood-source components of a fluvial–pluvial delineation.

Component level (frozen partition): `κ` is the finite set of dissolved components, `area c` the
component area and `A` the threshold.
* `flipFilter` models the historical/legacy unconditional simultaneous blind-flip post-filter
  (`C4` counterexample): every sub-threshold `fluvial` or `pluvial` component swaps label;
  `ambiguous` and `unclassified` are exempt.
* `qualNbrArea adj area A L c lab` is the total area of qualifying (`area ≥ A`) neighbours of `c`
  that carry label `lab`.
* `absorbFilter` is the frozen-graph monotone qualifying-neighbour (majority) absorption filter: a
  sub-threshold `fluvial`/`pluvial` component takes the label with the strictly larger
  qualifying-neighbour area, and keeps its own label on a tie (including when it has no
  qualifying neighbour). On a maximally dissolved shared-edge partition (no same-label adjacent
  components) with `A > 0`, own-label qualifying-neighbour area is `0`, so a single exact pass of
  `absorbFilter` reduces to existence of a qualifying opposite-class edge neighbour (matching one
  pass of the production eligibility rule before re-dissolution). Qualifying components and
  `ambiguous`/`unclassified` components are never changed.
* `AreaFilterValid area A` (positive threshold, non-negative areas) and `SmallFPComponent`
  (a sub-threshold `fluvial`/`pluvial` component exists) are the hypothesis bundles.

Cell level (re-dissolved): `ι` is the finite set of cells with adjacency `G`, cell areas
`cellArea`; the component of a cell is everything reachable through equal-label adjacent cells
(`Relation.ReflTransGen` of `sameLabelAdj`), `compArea` its area, and `flipCells` the flip filter
evaluated on the re-dissolved components.

Definitions only. Trusted statement surface; provers never edit this file.

## Abstraction & Placeholder Ledger — `AreaFilterIdempotency`

| Item | Kind | Source pointer | Paired L2 boundary probe |
| :--- | :--- | :--- | :--- |
| Component partition and areas frozen during one filter pass (`flipFilter`, `absorbFilter`); polygon geometry, CRS unit conversion, maximally-dissolved shared-edge partition assumption, and acreage arithmetic NOT modelled | abstract-input | `HdfFluvialPluvial.py` (`_find_reclassifiable_small_polygons`, `_swap_small_polygons`) | `probe_af_flip_oscillation_c4` (standalone L1 model probe; compiled-engine L2 pending) |
| Re-dissolution after a pass (components merge, areas change; production iterates to a fixed point) for the absorption filter | skipped-branch | `HdfFluvialPluvial.py` (`_swap_small_polygons` multi-pass dissolve loop) | `probe_af_redissolve_absorption_iteration` (standalone L1 model probe; compiled-engine L2 pending) |
| Cell-level re-dissolved flip on an explicit 2-cell mesh (`flipCells`) | abstract-input | Legacy blind-flip then re-dissolve (model-level) | `probe_af_flip_oscillation_c4` (standalone L1 model probe; compiled-engine L2 pending) |
| Qualifying-neighbour adjacency `adj` between components as abstract Boolean data (shared-edge only in production) | abstract-input | `HdfFluvialPluvial.py` (`relate_pattern(..., "F***1****")`, same-mesh guard) | `probe_af_absorb_idempotency_random` (includes active strict-flip, tie, and `area = A` oracle checks; standalone L1; compiled-engine L2 pending) |
| Tie rule of the majority filter (keep own label on equal qualifying area) | abstract-input | Deterministic tie-break choice (reduces to opposite-class existence on maximally dissolved partitions) | `probe_af_absorb_idempotency_random` (active tie & strict-majority oracle; standalone L1; compiled-engine L2 pending) |
| `ambiguous` components exempt from area filtering | skipped-branch | `HdfFluvialPluvial.py` (`_find_reclassifiable_small_polygons` ambiguous exemption) | `probe_af_ambiguous_exempt` (standalone L1 model probe; compiled-engine L2 pending) |
-/

@[expose] public section

noncomputable section

namespace FloodLeanFluvialPluvial.AreaFilterIdempotency

open FloodLeanFluvialPluvial

variable {κ : Type*} [Fintype κ]

/-- Unconditional simultaneous flip of every sub-threshold `fluvial`/`pluvial` component
(`Label.swap` fixes `ambiguous` and `unclassified`). -/
def flipFilter (area : κ → ℝ) (A : ℝ) (L : κ → Label) : κ → Label := fun c =>
  if area c < A then (L c).swap else L c

/-- Total area of qualifying (`area ≥ A`) neighbours of `c` carrying label `lab`. -/
def qualNbrArea (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label) (c : κ)
    (lab : Label) : ℝ :=
  ∑ d ∈ Finset.univ.filter (fun d => adj c d = true ∧ A ≤ area d ∧ L d = lab), area d

/-- Monotone qualifying-neighbour majority absorption filter. -/
def absorbFilter (adj : κ → κ → Bool) (area : κ → ℝ) (A : ℝ) (L : κ → Label) : κ → Label :=
  fun c =>
    if area c < A ∧ (L c = .fluvial ∨ L c = .pluvial) then
      if qualNbrArea adj area A L c .pluvial < qualNbrArea adj area A L c .fluvial then .fluvial
      else if qualNbrArea adj area A L c .fluvial < qualNbrArea adj area A L c .pluvial then
        .pluvial
      else L c
    else L c

/-- Validity bundle for an area filter: positive threshold and non-negative areas. -/
structure AreaFilterValid (area : κ → ℝ) (A : ℝ) : Prop where
  hA : 0 < A
  hArea : ∀ c, 0 ≤ area c

/-- Bundle: component `c` is a sub-threshold `fluvial` or `pluvial` component. -/
structure SmallFPComponent (area : κ → ℝ) (A : ℝ) (L : κ → Label) (c : κ) : Prop where
  hSmall : area c < A
  hFP : L c = .fluvial ∨ L c = .pluvial

/-- Equal-label adjacency between cells. -/
def sameLabelAdj {ι : Type*} (G : ι → ι → Bool) (L : ι → Label) (a b : ι) : Prop :=
  G a b = true ∧ L a = L b

open Classical in
/-- Area of the re-dissolved component of cell `n` (cells reachable through equal-label
adjacency). -/
def compArea {ι : Type*} [Fintype ι] (G : ι → ι → Bool) (cellArea : ι → ℝ) (L : ι → Label)
    (n : ι) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m => Relation.ReflTransGen (sameLabelAdj G L) n m), cellArea m

/-- Cell-level flip filter evaluated on the re-dissolved components. -/
def flipCells {ι : Type*} [Fintype ι] (G : ι → ι → Bool) (cellArea : ι → ℝ) (A : ℝ)
    (L : ι → Label) : ι → Label := fun n =>
  if compArea G cellArea L n < A then (L n).swap else L n

end FloodLeanFluvialPluvial.AreaFilterIdempotency
