# HEC-HMS Watershed Scaffold Readiness (`domains/hechms`)

**Epistemic status: HYPOTHESIS (local compile only; Tier A CI pending) · L1**  
**Compiled-engine L2: Pending**  
**Author / Maintainer:** William M. Katzenmeyer, P.E., C.F.M. (`@gpt-cmdr`, ORCID `0009-0009-3288-8204`, CLB Engineering Corporation)  
**License:** MIT (Lean code & probes) / CC-BY-4.0 (documentation)

Wave 14 Track 4 implements Pack A for the Wave 12 flagship hook `W12-01`. The
three suites model readiness checks for DEM-to-HEC-HMS watershed scaffolding
using Lean 4 and Mathlib `v4.36.0` (44 frozen comparator theorems, 9 hypothesis
bundles, 9 non-vacuity witnesses, and 33 headline theorem–bundle–witness triples
covering 31 distinct headline theorems in `spec/headline.txt`).

| Suite | Level | Results |
| :--- | :---: | :--- |
| `MuskingumPositivityCone` (`MK.1`–`MK.17`, `T-HMS-02` and `F-05`) | L1 | Weight normalization, positive denominator, the exact non-negative coefficient cone, the HEC-HMS 4.13 `[1, 100]` capped feasible integer interval, and single-subreach convex routing bounds at every step. |
| `UnitHydrographSampling` (`UH.1`–`UH.10`, `T-HMS-03`) | L1 | Exact full-tail convolution volume, unit-volume preservation, non-negativity, rainfall monotonicity, and the four-interval SCS sampling criterion (`Δt ≤ (2/7) t_lag`). |
| `WatershedCdaAndArf` (`WA.1`–`WA.17`, `T-HMS-08` and `F-03`) | L1 | Rooted-tree CDA additivity, strict downstream increase with positive local areas, outlet conservation, a diamond diversion counterexample, and continuous antitone `(0, 1)`-anchored DAR interpolation. |

## Exact cases & scope bridges

- **Muskingum positivity cone & single-subreach vs. `N`-subreach cascade:** With
  `X = 1/5` and `Δt = 5 min`, the feasible counts are `5..19` at `K = 1 hr` and
  `10..38` at `K = 2 hr`. At `K = 2 hr`, the legacy count `N = 5` gives
  `C₀ = O₁ = -23/217` on a **single subreach** (`K_s = K/N`) for `I₀ = O₀ = 0`
  and `I₁ = 1`. Lean uses `C₀` for the new-inflow weight, which `hms-commander`
  calls `C1`. `routed` models one subreach (`K_s = K/N`), **not** HEC-HMS's full
  `N`-subreach cascade: in the `N`-subreach cascade, `N = 5` yields
  `O₁^(5) = (-23/217)^5`, infeasible `N = 6` (`C₀ = -3/37 < 0`) yields a positive
  `O₁^(6) = 729/2,565,726,409` despite a negative first subreach, and feasible
  `K = 2, X = 1/2, Δt = 1, N = 2` with pulse `[0, 10, 0, 0]` yields
  `O₃^(2) = 10 > max(I₃, I₂, O₂^(2)) = 0` (proving `MK.13`'s one-step upper bound
  is strictly per-subreach; all three cascade behaviors are checked in
  `probe_mk_cascade`). The Lean theorem certifies the lower endpoint when
  feasible, whereas `hms-commander` ([PR #65](https://github.com/gpt-cmdr/hms-commander/pull/65))
  selects the count nearest `K/Δt` inside the feasible interval (converting
  floating-point inputs via `Fraction(str(raw_float))`) and emits a warning with
  a bounded fallback when the interval is empty.
- **Unit hydrograph sampling (`2/7` vs. `0.29`):** With SCS lag and timestep
  both five minutes, the peak occurs at 7.5 minutes, or 1.5 intervals. In the
  SCS peak model `tₚ = Δt/2 + lag`, the exact four-interval criterion is
  `Δt ≤ (2/7) lag` (`≈ 0.2857 lag`), while `hms-commander` uses `0.29` for its
  operational warning. The same criterion applies to any peak model using that
  lag convention; native Clark peak timing instead depends on time-area
  translation and linear-reservoir routing.
- **Watershed tree CDA & diversions:** The four-node diamond with unit local
  areas has total area `4` and naive recursive CDA `5` because the shared
  upstream node contributes once along each branch. The rooted-tree proof uses
  disjoint upstream subtrees derived from a single downstream successor. Note
  that production HEC-HMS networks can also include zero-area junctions, and
  `HmsBasin.get_upstream_elements` traversal across diversions requires
  set-deduplication rather than naive path recursion.
- **DAR-to-ARF continuity (`F-03`):** The legacy theorem places the first
  supplied knot value on the right branch and proves a jump of `1 - f₁` at the
  first knot; the pre-#65 code included equality on its constant left branch,
  placing the same jump immediately to the right. The `(0, 1)`-anchored lookup
  models [hms-commander #65](https://github.com/gpt-cmdr/hms-commander/pull/65)
  on valid strictly sorted positive-area tables after duration selection. Note
  that `arf_continuous` is stated unconditionally in Lean relying on Lean's
  `x / 0 = 0` convention on degenerate zero-width intervals, whereas valid
  `AdmittedDar` tables guarantee strictly positive segment widths (`b - a > 0`)
  and `probe_wa_arf_domain` exercises skipped branches (empty table, existing
  zero knot, duplicates, unsorted knots, clipping, non-antitone inputs).

## Trust Boundary

| Surface | Role | Frozen hash coverage |
| :--- | :--- | :--- |
| Lean `v4.36.0` and Mathlib `v4.36.0` (`fc4f59e5`) | Kernel and library | `lean-toolchain`, `lake-manifest.json` |
| `FloodLeanHecHms/Spec/MuskingumPositivityCone.lean`, `UnitHydrographSampling.lean`, `WatershedCdaAndArf.lean` | Trusted statement surface for coefficients, finite series, tree/DAG topology, and interpolation | All 3 Spec files pinned in `spec/SHA256SUMS.txt` |
| `Challenge.lean`, `Challenge/*.lean`, `comparator.json`, `spec/headline.txt` | Frozen theorem statements (44 comparator theorems; 33 headline triples over 31 distinct theorems) | All listed files pinned in `spec/SHA256SUMS.txt` |
| `FloodLeanHecHms/Proof/*.lean`, `FloodLeanHecHms/Witness/*.lean` | Kernel-checked proofs (0 `sorry`, 3 standard axioms) and 9 non-vacuity witnesses | Audited by `gate/AxiomAudit.lean` & `lake comparator --paranoid` |
| `probes/probe_hechms.py` | 12 standalone `L1` probes using exact integers and `Fraction`, covering every Spec ledger row | Executed separately (`Compiled-engine L2: Pending`) |

## What Lean Does NOT Prove

| Aspect | Scope of this package |
| :--- | :--- |
| `N`-subreach Muskingum cascade & engine startup/clipping | `routed` models one subreach (`K_s = K/N`); multi-subreach cascades, `Fraction(str(raw_float))` parsing, empty-cone fallback, and warnings lie outside Lean (`probe_mk_cascade`, `hms-commander#65`). |
| IEEE-754 floating-point rounding and cancellation (`L4`) | All 44 theorems use exact real arithmetic (`ℝ`) and all 12 probes use exact `int`/`Fraction`. |
| Unmodeled preprocessing, UH synthesis & solver branches | UH ordinate generation, finite run-window truncation, zero-area HMS junctions, DAR duration selection, deduplication, and `[0, 1]` clipping require separate code/probe evidence (`probe_wa_arf_domain`). |
| Degenerate zero-width DAR segments | Unconditional continuity in `arf_continuous` uses Lean's `x / 0 = 0`; physical validity requires `AdmittedDar` (`b - a > 0`). |
| Compiled-engine parity (`L2`), solution verification, physical validation, P.E. seal, or regulatory approval | Under ASME VVUQ 1-2022, Oberkampf & Roy (2010), and NASA-STD-7009B, `L1` proofs provide formal model-level support only — never compiled-engine `L2` proof, mesh convergence, field validation, FEMA/USACE endorsement, or a P.E. seal. |

## References

- McCarthy, G. T. (1938). *The Unit Hydrograph and Flood Routing*. Conference of the North Atlantic Division, U.S. Army Corps of Engineers.
- Ponce, V. M., & Yevjevich, V. (1978). Muskingum-Cunge Method with Variable Parameters. *Journal of the Hydraulics Division*, 104(12), 1663–1667.
- U.S. Weather Bureau (1957). *Rainfall Intensity-Frequency Regime, Part 1: The Ohio Valley* (Technical Paper No. 29 — Depth-Area Reduction curves).
- USACE Hydrologic Engineering Center. *HEC-HMS Technical Reference Manual* ([SCS Unit Hydrograph](https://www.hec.usace.army.mil/confluence/hmsdocs/hmstrm/transform/scs-unit-hydrograph-model), [Clark Unit Hydrograph](https://www.hec.usace.army.mil/confluence/hmsdocs/hmstrm/transform/clark-unit-hydrograph-model), Muskingum Routing).
- ASME (2022). *VVUQ 1-2022: Verification, Validation, and Uncertainty Quantification Terminology*.
- Oberkampf, W. L., & Roy, C. J. (2010). *Verification and Validation in Scientific Computing*. Cambridge University Press.
- NASA (2024). *NASA-STD-7009B: Standard for Models and Simulations*.

## Local checks & CI gate

From the repository root (subshell-safe; run `(cd domains/hechms && lake exe cache get)` first on a cold checkout):

```sh
(cd domains/hechms && lake build --wfail FloodLeanHecHms Solution)
(cd domains/hechms && lake build Challenge)
(cd domains/hechms && lake env lean --run ../../gate/AxiomAudit.lean FloodLeanHecHms)
(cd domains/hechms && lake env leanchecker --fresh Solution)
(cd domains/hechms && sha256sum --check --strict spec/SHA256SUMS.txt)
PYTHONDONTWRITEBYTECODE=1 python -I -B domains/hechms/probes/probe_hechms.py
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/pre_pr_check.py
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/leak_scan.py
```

On pull requests, GitHub Actions runs the clean-room Linux Tier-A `bubblewrap --paranoid` comparator/axiom gate (`verify-domain`); Sigstore OIDC SLSA build-provenance attestations are minted on push to `main` after merge.
