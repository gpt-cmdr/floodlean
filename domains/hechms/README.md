# HEC-HMS Watershed Scaffold Readiness

**KERNEL-VERIFIED (EXACT ARITHMETIC) · L1**

**Compiled-engine L2: Pending**

Wave 14 Track 4 implements Pack A for the Wave 12 flagship hook W12-01. The
three suites model readiness checks for DEM-to-HEC-HMS watershed scaffolding.
They use Lean 4 and Mathlib `v4.36.0`.

| Suite | Level | Results |
| :--- | :---: | :--- |
| `MuskingumPositivityCone` (MK.1–MK.17, T-HMS-02 and F-05) | L1 | Weight normalization, positive denominator, the exact non-negative coefficient cone, the capped feasible integer interval, and convex routing bounds at every step. |
| `UnitHydrographSampling` (UH.1–UH.10, T-HMS-03) | L1 | Exact full-tail convolution volume, unit-volume preservation, non-negativity, rainfall monotonicity, and the four-interval SCS sampling criterion. |
| `WatershedCdaAndArf` (WA.1–WA.17, T-HMS-08 and F-03) | L1 | Rooted-tree CDA additivity, strict downstream increase with positive local areas, outlet conservation, a diversion counterexample, and continuous antitone anchored DAR interpolation. |

## Exact cases

- With `X = 1/5` and `Δt = 5 min`, the feasible counts are `5..19` at
  `K = 1 hr` and `10..38` at `K = 2 hr`. At two hours the legacy count
  five gives `C₀ = O₁ = -23/217` for `I₀ = O₀ = 0` and `I₁ = 1`.
  Lean uses `C₀` for the new-inflow weight, which HMS Commander calls C1.
  The verifier certifies the lower endpoint when feasible. HMS Commander
  selects the count nearest `K/Δt` within the feasible interval and has a
  warning and bounded fallback when the interval is empty.
  [HMS Commander #65](https://github.com/gpt-cmdr/hms-commander/pull/65)
- With SCS lag and timestep both five minutes, the peak occurs at 7.5 minutes,
  or 1.5 intervals. In the SCS peak model `tₚ = Δt/2 + lag`, the exact
  four-interval test uses `2/7`. HMS Commander uses `0.29` for the
  operational warning. The same criterion applies to another peak model
  supplied with that lag convention. Native Clark peak timing depends on the
  time-area translation and storage routing.
  [USACE SCS model](https://www.hec.usace.army.mil/confluence/hmsdocs/hmstrm/transform/scs-unit-hydrograph-model),
  [USACE Clark model](https://www.hec.usace.army.mil/confluence/hmsdocs/hmstrm/transform/clark-unit-hydrograph-model)
- The four-node diamond with unit local areas has total area 4 and naive
  recursive CDA 5. The shared upstream node contributes once through each
  incoming branch at the outlet. The rooted-tree proof uses disjoint
  upstream subtrees derived from the single downstream successor.
- The F-03 theorem puts the legacy knot value on the right branch and
  proves a jump of `1 - f₁` at the first supplied knot. The earlier
  implementation included equality on its constant left branch, placing
  the same jump immediately to the right. The anchored lookup models
  #65 on valid positive-area tables after duration selection and sorting.
  It preserves each factor at its knot and uses constant endpoint tails.
  [HMS Commander #65](https://github.com/gpt-cmdr/hms-commander/pull/65)

## Trust Boundary

| Surface | Role | Frozen hash coverage |
| :--- | :--- | :--- |
| Lean `v4.36.0` and Mathlib `v4.36.0` (`fc4f59e5`) | Kernel and library | `lean-toolchain`, `lake-manifest.json` |
| `FloodLeanHecHms/Spec/*.lean` | Trusted statement surface for coefficients, finite series, tree/DAG topology, and interpolation | Three Spec files |
| `Challenge.lean`, `Challenge/*.lean`, `comparator.json`, `spec/headline.txt` | Frozen theorem statements, allowlist, and theorem–bundle–witness triples | All listed files |
| `FloodLeanHecHms/Proof/*.lean`, `FloodLeanHecHms/Witness/*.lean` | Kernel-checked solution and non-vacuity declarations for nine bundles | Audited by the shared gate |
| `probes/probe_hechms.py` | Eleven standalone L1 probes using integers and exact fractions, covering every Spec ledger row | Executed separately |

## What Lean Does NOT Prove

| Aspect | Scope of this package |
| :--- | :--- |
| IEEE-754 rounding and cancellation | Arithmetic and comparisons use exact reals. |
| Engine guards, fallback, clipping and warnings | The stated routing recurrence and exact feasibility set cover the modeled branches. |
| Unmodeled solver branches and outer loops | UH generation, finite run-window truncation, topology extraction and DAR input preprocessing require separate evidence. |
| Solver convergence and real-world accuracy | Local algebraic bounds and volume identities apply to the stated models and admitted inputs. |
| Physical validation, PE seal or regulatory approval | Those require engineering evidence and review outside the L1 checks. |

## Local checks

From `domains/hechms` with Lean on PATH:

```sh
lake build --wfail FloodLeanHecHms Solution
lake build Challenge
lake env lean --run ../../gate/AxiomAudit.lean FloodLeanHecHms
lake env leanchecker --fresh Solution
sha256sum --check --strict spec/SHA256SUMS.txt
PYTHONDONTWRITEBYTECODE=1 python -I -B probes/probe_hechms.py
```

From the repository root:

```sh
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/pre_pr_check.py
PYTHONDONTWRITEBYTECODE=1 python -I -B scripts/leak_scan.py
```
