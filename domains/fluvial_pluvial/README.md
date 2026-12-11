# FloodLean Domain: `domains/fluvial_pluvial` (`FloodLeanFluvialPluvial`)

Standalone Lean `v4.36.0` + Mathlib `v4.36.0` package and paired standalone `L1` model-level probe suite for **fluvial–pluvial flood-source delineation** (the arrival-time / seeded-region-growing method exposed as `HdfFluvialPluvial` in the open-source `ras-commander` library): order-invariant seeded region growth on a cell adjacency graph, frozen-partition area post-filter idempotency (`C4` legacy blind-flip counterexample vs. monotone qualifying-neighbour absorption), and the physical scope limit of single-threshold arrival-time separation. The package is isolated with its own `lakefile.toml`, `lake-manifest.json`, `comparator.json`, `spec/headline.txt`, and `spec/SHA256SUMS.txt`.

> **Epistemic status: `HYPOTHESIS` (local compile only).**
> All modules were compiled locally on a Windows authoring host with Lean `v4.36.0` (`lake build --wfail`, `0` errors, `0` warnings), audited by `gate/AxiomAudit.lean` (288 declarations, 22 headline triples, `0` failures; standard three axioms only), and replayed through `lake env leanchecker` module by module (all 13 Spec/Proof/Witness/Challenge modules plus `Solution` pass); `leanchecker --fresh Solution` and `leanchecker --fresh Challenge` both pass as full replays (Mathlib included). `lake comparator --paranoid` was not run locally. **Status stays `HYPOTHESIS` until Linux Tier A CI (`bubblewrap --paranoid` + `lake comparator --paranoid` + SLSA attestation) runs on this package and a fresh-context cross-family audit closes with `0` Blockers and `0` Majors.** The public `KERNEL-VERIFIED (EXACT ARITHMETIC)` label is not attached yet.

**Author & Attribution:** William M. Katzenmeyer, P.E., C.F.M., CLB Engineering Corporation (ORCID: [`0009-0009-3288-8204`](https://orcid.org/0009-0009-3288-8204)).
**Dual Licensing:** Lean specifications, proofs, witnesses, and Python probes are **MIT** (`LICENSE`); this documentation is **CC-BY-4.0** (`LICENSE-DOCS`).

---

## Frozen Theorem Suites (55 Theorems, 7 Hypothesis Bundles, 7 Witnesses)

| Module | Theorems | `L1` Exact Arithmetic | Standalone `L1` model probes | Compiled-engine `L2` | `L3` / `L4` |
| :--- | :---: | :--- | :--- | :---: | :---: |
| **`PriorityFrontOrderInvariance`** (join-semilattice evidence merge, seed- and queue-order invariance, Python ↔ queue structural equivalence, termination, partition completeness, FCFS falsifier) | **25** | Compiled locally; Tier A pending | 7/7 PASS | Pending | Not yet attempted |
| **`AreaFilterIdempotency`** (`C4` legacy unconditional-flip oscillation; frozen-graph qualifying-neighbour absorption idempotency) | **16** | Compiled locally; Tier A pending | 4/4 PASS | Pending | Not yet attempted |
| **`ArrivalTimeInversionLimit`** (separated-regime soundness, exact perfect-threshold characterisation, `C5` timing-inversion limit) | **14** | Compiled locally; Tier A pending | 4/4 PASS | Pending | Not yet attempted |

### Theorem families

- **Order-invariant seeded region growth (`PF.1`–`PF.25`).** `Label.join` (neutral `unclassified`, conflicts give `ambiguous`) is commutative, associative and idempotent (`join_comm`, `join_assoc`, `join_idem`, `join_unclassified_right`), so a fold of evidence depends only on the *set* of proposed labels (`evidenceFold_eq_join`, `evidence_membership_invariant`; generic `foldl_perm_invariant`). A sequential queue's result at each cell is the fold of the proposals for that cell (`queueStep_apply`), so any two proposal lists with the same members — any order, any multiplicity, any sort key — give the same labels (`queue_membership_invariant`, `queue_perm_invariant`, `queue_sort_invariant`), and seeding depends only on the set of boundary pairs (`seed_order_invariant`). Under `ProposalEnumeration` a queue reproduces the simultaneous step exactly (`queue_eq_growStep`); under `CanonicalEnumerator` (inhabited by `canonicalEnum_valid`) a queue implementation equals the set-based reference for one step, for every iteration count, and end to end after seeding and finalisation (`python_rust_step_equiv`, `python_rust_iter_equiv`, `full_pipeline_order_invariant`). Classified cells never change (`growStep_preserves_classified`); every step removes at least as many `unclassified` cells as it adds to the frontiers (`unclCount_pyStep`), so growth is stationary within `card ι + 1` iterations (`pyIter_converges`); after finalisation every cell has exactly one of `fluvial`, `pluvial`, `ambiguous` and the class sizes sum to the cell count (`finalize_ne_unclassified`, `finalize_partition_card`). FCFS counterexample: a first-come-first-served queue gives `fluvial` vs `pluvial` for the same two proposals in swapped order, while the join queue gives `ambiguous` in both (`fcfs_queue_order_dependent`). Generic deterministic priority: the minimum canonical key is permutation-invariant (`minKey_perm_invariant`) and an injective key has a unique winner (`priority_key_unique_winner`).
- **Area post-filter idempotency (`AF.1`–`AF.16`).** On a frozen component partition the **legacy** unconditional simultaneous blind flip (`flipFilter`) is an involution (`swap_swap`, `flipFilter_involutive`), changes every sub-threshold `fluvial`/`pluvial` component (`flipFilter_changes_small`), and is therefore **not idempotent** whenever one exists: `flip(flip(L)) = L ≠ flip(L)` (`flipFilter_not_idempotent`, `C4`); it is idempotent iff it is a no-op (`flipFilter_idempotent_iff`). Explicit `C4` witnesses: two unit components `FP` under threshold `2` give `FP → PF → FP` (`flip_two_component_oscillation`), and the same holds on a 2-cell mesh with exact re-dissolution by equal-label reachability (`flipCells_two_cell_oscillation`). On a frozen Boolean graph, the monotone qualifying-neighbour majority absorption filter (`absorbFilter`) keeps every qualifying component (`absorb_preserves_qualifying`) and every `ambiguous`/`unclassified` component (`absorb_exempts_nonFP`), leaves all qualifying-neighbour areas unchanged (`qualNbrArea_absorb`), and is idempotent (`AF.11`–`AF.12`: `F(F(L)) = F(L)` and `F^[k+1] = F`, `absorb_idempotent`, `absorb_iterate`). It never invents a flip: every change adopts the strict-majority label (`absorb_majority`) of an adjacent qualifying component (`absorb_no_invention`, under `AreaFilterValid`); isolated small components are kept (`absorb_stable_isolated`), so on the `C4` witness absorption is a fixed point while the legacy flip oscillates (`absorb_breaks_c4_oscillation`). **Bridge to production:** on a maximally dissolved shared-edge partition (where no same-label components share a 1D edge) with `A > 0`, own-label qualifying-neighbour area is `0`, so a single exact pass of `absorbFilter` reduces to existence of a qualifying opposite-class edge neighbour (matching one pass of `HdfFluvialPluvial._find_reclassifiable_small_polygons` prior to the production multi-pass re-dissolution loop).
- **Arrival-time scope limit (`AT.1`–`AT.14`).** In a `SeparatedRegime` (fluvial depth zero up to `τ`, pluvial depth zero after `τ`) at most one source is active at any time (`separated_one_source_active`); with wet peaks the threshold classifier recovers the physical label of every cell with zero misclassification and pluvial peaks strictly precede fluvial peaks (`arrival_sound`, `arrival_zero_error`, `separated_peak_order`). For any `fluvial`/`pluvial` labelling an error-free threshold exists **iff** every pluvial peak precedes every fluvial peak (`perfect_threshold_iff`). Under a `TimingInversion` (a pluvial cell peaking no earlier than a fluvial cell) every single threshold misclassifies at least one cell (`timing_inversion_misclassifies`, `timing_inversion_error_pos`, `no_perfect_threshold_of_inversion`). `C5` witnesses with triangular unit hydrographs (`bump_self`, `bump_le_one`, `bump_isPeakTime`): a slow-draining pluvial depression peaking at `2 h` after `τ = 1 h` is called fluvial (`c5_slow_pluvial_depression`), a fast tributary peaking at `0.5 h` is called pluvial (`c5_fast_tributary`), and a two-cell field with both is a timing inversion on which every `τ` misclassifies `≥ 1` cell and no separated regime exists (`c5_any_threshold_fails`).

### Trust Boundary (Trusted Statement Surface)

| Surface | Role | Frozen Hash Coverage |
| :--- | :--- | :--- |
| Lean `v4.36.0` kernel + Mathlib `v4.36.0` (`fc4f59e5`) | Core typechecker and mathematical library | `lean-toolchain`, `lake-manifest.json` in `spec/SHA256SUMS.txt` |
| `FloodLeanFluvialPluvial/Spec/Labels.lean` | Project-local **trusted statement surface** (four-valued label lattice & join) | Pinned in `spec/SHA256SUMS.txt` |
| `FloodLeanFluvialPluvial/Spec/PriorityFrontOrderInvariance.lean` | Project-local **trusted statement surface** (`growStep`, `queueStep`, `CanonicalEnumerator`, `seedLabels`) | Pinned in `spec/SHA256SUMS.txt` |
| `FloodLeanFluvialPluvial/Spec/AreaFilterIdempotency.lean` | Project-local **trusted statement surface** (`flipFilter`, `absorbFilter`, `flipCells`) | Pinned in `spec/SHA256SUMS.txt` |
| `FloodLeanFluvialPluvial/Spec/ArrivalTimeInversionLimit.lean` | Project-local **trusted statement surface** (`arrivalClassify`, `physLabel`, `SeparatedRegime`, `TimingInversion`, `bump`) | Pinned in `spec/SHA256SUMS.txt` |
| `Challenge.lean` & `Challenge/*.lean` + `comparator.json` + `spec/headline.txt` | Frozen theorem signatures (55 theorems in `comparator.json`; 22 selected triples across 18 distinct theorems covering all 7 bundles in `spec/headline.txt`) | Pinned in `spec/SHA256SUMS.txt` |

### Package layout

- `FloodLeanFluvialPluvial/Spec/` — Frozen trusted definitions (`Labels`, plus one file per family), each with a FloodLean v2.2 **Abstraction & Placeholder Ledger**.
- `Challenge/` & `Challenge.lean` — Frozen theorem statements (`sorry` stubs) checked by `lake comparator`.
- `FloodLeanFluvialPluvial/Proof/` — Zero-`sorry` proofs with proof-plan headers and `first_unjustified_step:` lines.
- `FloodLeanFluvialPluvial/Witness/` — Non-vacuity witnesses for all seven hypothesis bundles (3-cell path with a contested middle cell resolved `ambiguous`; `canonicalEnum` on the 3-cell path; unit areas under threshold `2`; a unit `fluvial` component flipped to `pluvial`; a pluvial pond receding before and a fluvial wave arriving after `τ = 1`; wet peaks of the same field; a pluvial cell peaking at `2` with a fluvial cell peaking at `1`).
- `probes/probe_fluvial_pluvial.py` — Standalone deterministic `L1` model-level probes (exact integer and `fractions.Fraction` arithmetic on synthetic meshes, components and hydrographs). **These are not compiled-engine `L2` tests.**
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt` — Frozen verification manifest (`SHA256SUMS.txt` also pins `lean-toolchain` and `lake-manifest.json`).

---

## Abstraction & Placeholder Ledger Summary (FloodLean v2.2 §1 Rule 8)

Every abstract parameter, skipped branch, and boundary override declared in the four `Spec/*.lean` headers is paired with a probe in `probes/probe_fluvial_pluvial.py`. All probes are standalone `L1` model probes; the compiled-engine `L2` column is pending for every row.

| Module | Placeholder / Omitted Mechanism | Kind | Paired probe | Observed local outcome |
| :--- | :--- | :--- | :--- | :--- |
| `Labels` | Four-valued label alphabet; `ambiguous` as absorbing conflict | `abstract-input` | `probe_pf_join_semilattice_exact` | Commutativity, associativity, idempotency, identity exhaustive over 4 labels; fold equals fold over the member set on 1,364 `(start, list)` cases (341 lists × 4 starts) |
| `PriorityFrontOrderInvariance` | Growth relation `G` (adjacency, timestamp presence / `wet_policy`, tolerance) as data | `abstract-input` | `probe_pf_python_vs_queue_equivalence` | Contested-growth control + 150 random meshes (3,434 cells): raw pre-finalized states & per-wave traces identical across 3 shuffled-and-duplicated queue runs |
| `PriorityFrontOrderInvariance` | Proposal / queue iteration order | `abstract-input` | `probe_pf_queue_order_permutation_sweep` | 200 proposal lists, 20,190 full permutations plus duplicated lists: identical results |
| `PriorityFrontOrderInvariance` | First-come-first-served queue (order-dependent counterexample) | `skipped-branch` | `probe_pf_fcfs_order_dependence_falsifier` | `PF.23` replica: FCFS gives `F` vs `P`, join gives `A` in both orders; FCFS seeding changes under pair reversal on 167/300 meshes |
| `PriorityFrontOrderInvariance` | Boundary-pair detection `\|t1 − t2\| ≥ delta_t` (positive `delta_t`, all timestamps present) | `abstract-input` | `probe_pf_seed_pair_order_invariance` | 200 meshes × 4 shuffled/duplicated pair lists equal the order-invariant reference seeding (465 ambiguous seeds) |
| `PriorityFrontOrderInvariance` | Unreached cells finalised `ambiguous` | `startup-override` | `probe_pf_partition_completeness` | 200 meshes: `\|F\| + \|P\| + \|A\| = n`, no `unclassified`, iterations `≤ n + 1` |
| `PriorityFrontOrderInvariance` | Generic injective canonical priority key | `abstract-input` | `probe_pf_priority_key_tiebreak` | Injective key: unique winner under every shuffle; time-only key order-dependent on 74/300 offer lists |
| `AreaFilterIdempotency` | Frozen partition; cell-level re-dissolved legacy flip on a 2-cell mesh | `abstract-input` | `probe_af_flip_oscillation_c4` | `FP → PF → FP`; re-dissolved 2-cell orbit has period 2 for 6 passes |
| `AreaFilterIdempotency` | Re-dissolution after an absorption pass | `skipped-branch` | `probe_af_redissolve_absorption_iteration` | Single re-dissolved pass **not** idempotent (`FPFPF → FFFPF → FFFFF`); iterated passes reach a fixed point within 2 passes on 200 sampled graphs |
| `AreaFilterIdempotency` | Component adjacency; majority tie rule | `abstract-input` | `probe_af_absorb_idempotency_random` | Active strict-flip / exact-tie / `area = A` oracle + 400 random component graphs: `F(F(L)) = F(L)`, exact majority oracle match, 131 changes all backed by a qualifying neighbour |
| `AreaFilterIdempotency` | `ambiguous` components exempt | `skipped-branch` | `probe_af_ambiguous_exempt` | Sub-threshold `ambiguous`/`unclassified` unchanged by both filters |
| `ArrivalTimeInversionLimit` | Exact additive two-source decomposition; peak-depth `physLabel` | `abstract-input` | `probe_at_separated_regime_exact` | 300 separated-regime cells (exact Fractions, `τ = 6 h`): classifier equals `physLabel` in every cell |
| `ArrivalTimeInversionLimit` | Single global threshold vs reference pairwise `delta_t` seeding + growth | `abstract-input` | `probe_at_pairwise_delta_t_vs_threshold` | Two-zone strip: pairwise rule = threshold rule; 1 h/cell gradient: pairwise seeding finds no seed (all `ambiguous`) while a threshold splits the strip |
| `ArrivalTimeInversionLimit` | Slow pluvial depression; fast tributary (`C5`); triangular hydrographs `bump t₀` | `skipped-branch` / `abstract-input` | `probe_c5_timing_inversion_counterexample` | Instantiates triangular `bump` hydrographs (peaks `2 h` / `1 h`, `physLabel` `P` / `F`): all 1,501 thresholds in `[−5, 10] h` misclassify `≥ 1` cell |
| `ArrivalTimeInversionLimit` | Finite-field exact threshold-separability criterion (`AT.8`) | `abstract-input` | `probe_at_threshold_sweep_error_floor` | 500 random fields: zero-error threshold exists iff separable (`AT.8`); 396 inverted fields all have error floor `≥ 1` |

---

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| **That deployed Python or native Rust paths satisfy the `CanonicalEnumerator` contract and share identical preprocessing** | No | `PF.15`–`PF.17` assume shared active cells, seed evidence, and growth relation `G`. Production Python (`HdfFluvialPluvial._grow_regions`) checks timestamp presence; the native wrapper enforces `wet_policy="all"`, exact nonnegative millisecond thresholds, disabled seed overrides, rejects `delta_t = 0` for native polygon classification, and maps raw Rust `Unclassified`/`MissingTime` to `Ambiguous`, whereas raw `fluvial.rs` also carries dry/invalid/missing states, optional seed overrides, and equal-time dual votes at `delta_t = 0`. Compiled-engine `L2` parity is pending. |
| **Mesh topology extraction, HDF parsing, timestamp handling, polygon dissolve and CRS acreage** | No | The growth relation `G`, component adjacency, maximally-dissolved shared-edge partition property, and areas are abstract inputs. |
| **Idempotency of the production absorption filter after re-dissolution** | No (outside modelled branch) | `AF.11`–`AF.12` are single-pass results on a frozen Boolean graph; bridging majority `absorbFilter` to production eligibility requires a maximally dissolved shared-edge partition (`A > 0`), and `probe_af_redissolve_absorption_iteration` shows a single re-dissolved pass is not idempotent. Production geometry and the multi-pass re-dissolve fixed-point loop require separate evidence. |
| **Physical correctness of a fluvial / pluvial attribution on a real model** | No | `AT.*` assume an idealised exact additive peak-time decomposition `dF + dP` and dominant-depth `physLabel` (nonlinear source interaction is not modelled). Perrini et al. (2024/2025) instead map fluvial influence via conservative passive-tracer presence (including mixed flooding with minor fluvial depth) plus a reduced-domain comparison; validating `physLabel` requires a separate peak-time source-depth decomposition or controlled differential runs with bounded interaction. |
| **Equivalence of the reference pairwise `delta_t` seeding with a single global threshold** | No | `probe_at_pairwise_delta_t_vs_threshold` shows agreement on a two-zone strip and divergence on a gradual gradient. |
| **IEEE-754 rounding of peak times, tolerances and areas** | No | Exact real arithmetic (`ℝ`) and exact `Fraction` probes only; `L4` float bounds not attempted. |
| **Convergence on arbitrary real-world meshes, physical validation, or PE seal** | No | Code-verification support only (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B); never solution verification, physical validation, regulatory approval, or a Professional Engineer seal. |

---

## Literature context (public sources only)

- R. Adams and L. Bischof (1994), *Seeded region growing*, IEEE Transactions on Pattern Analysis and Machine Intelligence 16(6), 641–647. DOI: [`10.1109/34.295913`](https://doi.org/10.1109/34.295913).
- A. Mehnert and P. Jackway (1997), *An improved seeded region growing algorithm*, Pattern Recognition Letters 18(10), 1065–1071. DOI: [`10.1016/S0167-8655(97)00131-1`](https://doi.org/10.1016/S0167-8655(97)00131-1) (order-independent seeded region growing via simultaneous processing of tied priorities and tie marking — prior context for the wave barrier, distinct from our generic injective-key theorem `PF.25`).
- P. Perrini, V. Iacobellis, A. Gioia and L. Cea (2024), *A tracer-aided 2D numerical framework to define fluvial and pluvial hazard mapping*, Journal of Flood Risk Management 18(1), e13039 (published online 17 October 2024; issue dated 2025). DOI: [`10.1111/jfr3.13039`](https://doi.org/10.1111/jfr3.13039) (model-based passive-tracer source-presence mapping and reduced-domain comparison; distinct from `physLabel`'s additive peak-depth dominance criterion).

All three DOIs were live-verified on 2026-12-10 against the Crossref REST API (title, authors, journal, volume, issue and pages match the entries above) and resolve through `doi.org` to the publishers. No retraction or correction notice was attached to any Crossref record. Existence of a reference says nothing about whether it supports the claim it is cited for; the citations provide domain context for the modelled algorithms and source-attribution frameworks, not evidence for the Lean theorems.

---

## Verification Commands

Run all commands from the repository root:

```bash
# Standalone L1 model probes (zero bytecode pollution):
PYTHONDONTWRITEBYTECODE=1 python -I -B domains/fluvial_pluvial/probes/probe_fluvial_pluvial.py

# Local Lean build and audits (after `(cd domains/fluvial_pluvial && lake exe cache get)`):
(cd domains/fluvial_pluvial && lake build --wfail FloodLeanFluvialPluvial Solution)
(cd domains/fluvial_pluvial && lake build Challenge)
(cd domains/fluvial_pluvial && lake env lean --run ../../gate/AxiomAudit.lean FloodLeanFluvialPluvial)
(cd domains/fluvial_pluvial && lake env leanchecker Solution)
(cd domains/fluvial_pluvial && sha256sum --check --strict spec/SHA256SUMS.txt)

# Local clean-room gate (non-attesting):
GATE_PARANOID=1 bash gate/gate.sh --domain domains/fluvial_pluvial

# Public Tier A (GitHub Actions Linux + bubblewrap --paranoid on PRs; SLSA Build Provenance
# attestation runs in .github/workflows/verify-domain.yml on non-PR push / workflow_dispatch):
```
