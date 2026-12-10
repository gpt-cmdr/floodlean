# FloodLean Domain: `domains/swmm` (`FloodLeanSwmm`)

Standalone Lean `v4.36.0` package for EPA SWMM / OpenSWMM numerical code verification (`KERNEL-VERIFIED (EXACT ARITHMETIC)`), isolated with its own `lakefile.toml`, `comparator.json`, `spec/SHA256SUMS.txt`, and `FORMAL_TREE_SHA256`.

## Frozen Theorem Suites (29 Theorems Total)

| Suite | Theorems | Claim Ladder | Upstream Issues & PRs |
| :--- | :---: | :--- | :--- |
| **`T12` (`SwmmSideOrifice`)** | **13** | **`L1` Model-Proved** + **`L2` Oracle-Tested** | [`USEPA/Stormwater-Management-Model#248`](https://github.com/USEPA/Stormwater-Management-Model/issues/248) · [`HydroCouple/openswmm.engine#244`](https://github.com/HydroCouple/openswmm.engine/pull/244) |
| **`T13` (`SwmmSlotVarstep`)** | **16** | **`L1` Model-Proved** only (frozen pre-review limiter model; see [`T13` scope note](#t13-scope-note-frozen-model-vs-merged-limiter)) | [`USEPA/Stormwater-Management-Model#247`](https://github.com/USEPA/Stormwater-Management-Model/issues/247) · [`HydroCouple/openswmm.engine#245`](https://github.com/HydroCouple/openswmm.engine/pull/245) |

### `T13` scope note: frozen model vs. merged limiter

The frozen `T13` statements describe the limiter as it stood **before upstream review**: a Courant-scaled, capped per-node pressure-step budget that scans every surcharged node, storage nodes included (`FloodLeanSwmm/Spec/T13_SwmmSlotVarstep.lean`). The limiter merged upstream in [`HydroCouple/openswmm.engine#245`](https://github.com/HydroCouple/openswmm.engine/pull/245) (merge commit `b0d6bb6e`) differs: it uses a **fixed, area-proportional budget** and **skips nodes that have a physical storage area**. `T13` is therefore an `L1` result about the frozen model only. It carries **no `L2` claim about the merged code**: the earlier oracle tests ran against the pre-review patch, not the merged engine. Whether the merged budget sits under a proved stability threshold is an open question, not something the old proof shows; it is queued as follow-up **`T13b`** (a re-frozen spec matched to the merged limiter, with control `C8`). The `T13` bypass diagnosis (`unpatched_varstep_*`) is unaffected. *Maintainer-attribution hold: review-derived constants and diagnostics are deliberately not tabulated here.*

### Abstraction & Placeholder Ledger status

`domains/swmm` was frozen before the v2.2 ledger and proof-plan rules. Its `Spec/` and `Proof/` files are hash-frozen and carry neither header, so `scripts/pre_pr_check.py` lists this domain in `LEGACY_FROZEN_LEAN_HEADER_WAIVERS` (a named waiver, not a pattern). The ledgers will be added at the `T13b` re-freeze, after which the waiver is removed.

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
| **Real-world drainage network convergence or physical validation** | No | `L1` is model-level evidence that supports code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B); never validation, regulatory approval or PE seal. |
| **The merged `#245` limiter** | No | `T13` models the pre-review limiter; the merged budget and storage-node skip are not modeled (follow-up `T13b`). |

## Verification Commands

```bash
# Public Tier A (GitHub Actions + SLSA Build Provenance):
# Run `.github/workflows/verify-domain.yml` with domain=swmm

# Local Docker:
bash gate/runners/docker.sh --domain domains/swmm

# Local native Linux bubblewrap:
bash gate/runners/local_bwrap.sh --domain domains/swmm
```
