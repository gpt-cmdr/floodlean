# Benchmark1D2D track: status and handoff (2026-12-09)

Domain: [`domains/benchmark1d2d/`](../domains/benchmark1d2d/README.md). PR #2, branch `benchmark1d2d-a1f020`.

## Where it stands

13 Benchmark1D2D cases, 63 `L1` theorems, zero `sorry`:

- **Free surface:** A1F-001 MacDonald, A1F-010 Ritter, A1F-011 Stoker, A1F-020 Bélanger, A1F-040 to A1F-043 SWASHES.
- **2D:** A2A-001 Thacker.
- **Drainage:** A1D-001 circular pipe, A1D-002 surcharge, A1D-003 storage, A1D-004 pump.

Each case has a Stage 1 falsifier and a negative test that the gate rejects. `gate.sh` (v2, paranoid) passes all 7 steps, but only **unsandboxed**, so it is a local development pass. The Benchmark1D2D fixes found along the way (two README slips and one flaky CI check) are merged there.

The drainage set is paused here, as a natural point to review the batch.

## Owed before merge (cannot be done by the author session)

1. **Install the workflow files.** The authoring app cannot push `.github/workflows/`, so a maintainer must install them. Then run `verify-domain.yml` with `domain=benchmark1d2d` for the Tier A sandboxed receipt.
2. **One independent Stage 2 review of the whole batch.** It needs a reviewer or model family different from the author: blind back-translation of every frozen statement against its case README and reference code.
3. **Merge** after 1 and 2.

## Not started, in suggested order

| Case | Note |
| :--- | :--- |
| **A1D-005** backwater through manholes | The reference is a numerical ODE integration (DOP853 to 1e-11), so there is no closed form to check. Only structural facts can be proved, for example: subcritical throughout, an M1 profile monotone upstream, depth continuous through junctions. Its numbers cannot be proved. Lower value; do it last, or skip it. |
| **A1P-001** Darcy–Weisbach, **A1P-020** Joukowsky | Closed forms; quick. |
| **A1P-030** advection–dispersion (Ogata–Banks) | Closed form with `erfc`; harder. |
| **A2A-010** MacDonald 2D, **A2A-020** oblique jump | Extensions of A1F-001 and A1F-020. |
| **A1P-010** Todini, **A1F-300** EA river analytic, **A1F-310** bridge afflux, coupled A12-* | Check first whether the reference is an exact solution or an empirical formula. |

Field, laboratory, intercomparison and Track B parity cases have no exact answer to prove; they are out of scope.

## Tabled

The site badge linking Benchmark1D2D cases to these proofs is tabled until this PR merges (Benchmark1D2D issue #19).
