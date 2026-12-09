# FloodLean Domain: `domains/swmm` (`FloodLeanSwmm`)

Standalone Lean `v4.36.0` package for EPA SWMM / OpenSWMM numerical code verification (`KERNEL-VERIFIED (EXACT ARITHMETIC)`), isolated with its own `lakefile.toml`, `comparator.json`, `spec/SHA256SUMS.txt`, and `FORMAL_TREE_SHA256`.

## Frozen Theorem Suites (29 Theorems Total)

| Suite | Theorems | Claim Ladder | Upstream Issues & PRs |
| :--- | :---: | :--- | :--- |
| **`T12` (`SwmmSideOrifice`)** | **13** | **`L1` Model-Proved** + **`L2` Oracle-Tested** | [`USEPA/Stormwater-Management-Model#248`](https://github.com/USEPA/Stormwater-Management-Model/issues/248) · [`HydroCouple/openswmm.engine#244`](https://github.com/HydroCouple/openswmm.engine/pull/244) |
| **`T13` (`SwmmSlotVarstep`)** | **16** | **`L1` Model-Proved** + **`L2` Oracle-Tested** | [`USEPA/Stormwater-Management-Model#247`](https://github.com/USEPA/Stormwater-Management-Model/issues/247) · [`HydroCouple/openswmm.engine#245`](https://github.com/HydroCouple/openswmm.engine/pull/245) |

### Package Layout

- `FloodLeanSwmm/Spec/` — Frozen definitions (`GraphEnergy.lean`, `T12_SwmmSideOrifice.lean`, `T13_SwmmSlotVarstep.lean`).
- `Challenge/` & `Challenge.lean` — Frozen theorem statements checked by `lake comparator`.
- `FloodLeanSwmm/Core/GraphEnergy.lean` — Minimal self-contained symmetric graph-energy lemmas (`EdgeData`, `offSum`, `assemble`, `edgeEnergy`), with zero dependency on any other hydraulic solver domain.
- `FloodLeanSwmm/Proof/` — Zero-`sorry` Lean `v4.36.0` proofs (`T12_SwmmSideOrifice.lean`, `T13_SwmmSlotVarstep.lean`).
- `FloodLeanSwmm/Witness/` — Non-vacuity witnesses (`GraphEnergy.lean`, `T12_SwmmSideOrifice.lean`, `T13_SwmmSlotVarstep.lean`) verified by `gate/AxiomAudit.lean`.
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt` — Frozen verification manifest.

## What Lean Does NOT Prove (`domains/swmm`)

| Aspect | Covered by `L1`? | Scope Note |
| :--- | :---: | :--- |
| **IEEE-754 floating-point rounding** | No | Proofs operate in exact real arithmetic (`ℝ`, `ℂ`); floating-point parity is tested in `L2` unit/differential tests on compiled SWMM binaries. |
| **SWMM `FUDGE` cut-offs & `MinRouteStep` overrides** | No (outside modeled inequalities) | `T12` excludes flap gates and `FUDGE` guards; `T13` explicitly notes that `dt < MinRouteStep` allows `MinRouteStep` to override the limiter. |
| **Unmodeled solver paths** | No | `T13` analyzes the frozen-coefficient linearized link-then-node relaxed Picard pass (`ω = 1/2`) excluding unrelaxed pumps (`μ_crit = 6`), unrelaxed pass 0, finite `MaxTrials`, and iterate-dependent `B`/`M`. |
| **Real-world drainage network convergence or physical validation** | No | Code verification evidence (ASME V&V 20-2009 (R2021) / NASA-STD-7009B) only; never regulatory approval or PE seal. |

## Verification Commands

```bash
# Public Tier A (GitHub Actions + SLSA Build Provenance):
# Run `.github/workflows/verify-domain.yml` with domain=swmm

# Local Docker:
bash gate/runners/docker.sh --domain domains/swmm

# Local native Linux bubblewrap:
bash gate/runners/local_bwrap.sh --domain domains/swmm
```
