# FloodLean

[![License: MIT + DCO](https://img.shields.io/badge/License-MIT%20%2B%20DCO-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](domains/swmm/lean-toolchain)
[![Verification: KERNEL-VERIFIED (EXACT ARITHMETIC)](https://img.shields.io/badge/Verification-KERNEL--VERIFIED%20(EXACT%20ARITHMETIC)-brightgreen.svg)](docs/PIPELINE_DECISION_MATRIX.md)
[![ASME V&V 20 / NASA-STD-7009B](https://img.shields.io/badge/Framing-ASME%20V%26V%2020%20%7C%20NASA--STD--7009B-informational.svg)](docs/PIPELINE_DECISION_MATRIX.md)

**Engine-agnostic Lean 4 formal verification, adversarial QA/QC, and claim-bound publication framework for computational hydraulics & hydrology.**

FloodLean provides a portable, open-source (**MIT + DCO**) verification harness for mathematical properties of numerical hydraulic and hydrologic solvers — including EPA SWMM / OpenSWMM, Benchmark1D2D analytical references, SFINCS, TauDEM, and HEC-RAS — without coupling any one solver's proof hash or build toolchain to another.

---

## Verification Scope & Public Framing

FloodLean proofs carry the label **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** and represent **mathematical code verification evidence** within the **ASME V&V 20-2009 (R2021)** Code Verification and **NASA-STD-7009B** Verification taxonomy. They are **never** solution verification, physical validation, a Professional Engineer (PE) seal, or FEMA/USACE regulatory approval.

### Four-Level Claim Ladder (`L1–L4`)

Every theorem, upstream PR, and paper table declares its exact evidence rung:

| Rung | Label | Meaning |
| :--- | :--- | :--- |
| **`L1`** | **`Model-Proved`** | Lean `v4.36.0` exact real-arithmetic abstraction (`propext`, `Quot.sound`, `Classical.choice` only; zero `sorry`, zero `native_decide`), replayed by `leanchecker` and checked by `lake comparator --paranoid` (5 independent kernel implementations, 6 checks). |
| **`L2`** | **`Oracle-Tested`** | `L1` + compiled-engine dense differential, finite-difference, or unit tests verifying implementation parity against the frozen Lean specification. |
| **`L3`** | **`Trace-Replayed`** | `L2` + instrumented solver execution emitting exact rational traces replayed directly through `lean --run`. |
| **`L4`** | **`Float-Verified`** | `L1` + machine-checked IEEE-754 floating-point rounding / interval error bounds. |

### What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean Proof? | How FloodLean Addresses It |
| :--- | :---: | :--- |
| **IEEE-754 floating-point rounding / cancellation** | No | Verified separately via `L2` compiled-engine tests or `L4` float bounds. |
| **Engine cut-off tolerances & guard clamps** (`FUDGE`, `MinRouteStep`, wet/dry thresholds) | No (outside modeled branch) | Documented explicitly in each theorem's `caveat` and tested in `L2`. |
| **Unmodeled solver branches** (e.g., flap gates, unrelaxed pumps, finite `MaxTrials`, nonlinear outer loops) | No | Checked during Stage 2 Blind Back-Translation and bounded in `Spec/*.lean` headers. |
| **Solver convergence on arbitrary real-world meshes** | No | Evaluated empirically in Stage 4 with a complete negative-result `ledger.json`. |
| **Physical validation / regulatory acceptance** | No | Out of scope for Code Verification (ASME V&V 20 / NASA-STD-7009B). |

---

## Two-Layer Portable Architecture

FloodLean separates the portable open-source core from site-specific compute and model routing:

- **Layer 1 — Portable Core (this repository, public MIT + DCO):**
  - Hardened `GATE_SH_VERSION=2` verification kit ([`gate/gate.sh`](gate/gate.sh) + [`gate/AxiomAudit.lean`](gate/AxiomAudit.lean)), versioned independently from every domain tree.
  - Portable runner adapters ([`gate/runners/`](gate/runners/)): native Linux `bubblewrap`, Docker (`Dockerfile`), GitHub Actions (**Tier A** with SLSA Build Provenance via `actions/attest-build-provenance@v2`), and a generic Slurm + Apptainer template.
  - Independent per-domain Lean `v4.36.0` packages (`domains/<name>/`) — each with its own `lakefile.toml`, `comparator.json`, `spec/SHA256SUMS.txt`, and isolated `FORMAL_TREE_SHA256` so freezing or updating one domain **never** invalidates another domain's receipts.
  - Registry, adversarial QA/QC, citation verification, and Markdown/LaTeX claim-binding scripts (`scripts/`).
- **Layer 2 — Local Site Profile (gitignored `.floodlean.site.toml`):**
  - Contributor-local runner backend, scratch paths, HPC partition settings, and reviewer role-to-model assignments. Copy [`.floodlean.site.toml.example`](.floodlean.site.toml.example) to `.floodlean.site.toml`; never commit site-specific infrastructure details.

---

## Stage 0–7 Pipeline

All findings, proofs, upstream PRs, and manuscripts follow the owner-locked **Stage 0–7 Decision Matrix** in [`docs/PIPELINE_DECISION_MATRIX.md`](docs/PIPELINE_DECISION_MATRIX.md):

1. **Stage 0 (Concept & Discovery):** Reproducible engineering/numerical phenomenon + prior-art scan.
2. **Stage 1 (Triage & Falsification):** Exact-rational falsifier + live upstream binary reproduction (anti-proof-theater kill gate).
3. **Stage 2 (Formal Spec & Non-Vacuity Freeze):** Frozen `Spec/`, `Challenge/`, mandatory `Witness/`, and independent Blind Back-Translation Audit.
4. **Stage 3 (Machine-Checked Proof — `L1`):** Zero-`sorry` Lean `v4.36.0` proof passing all 7 steps of `GATE_SH_VERSION=2`.
5. **Stage 4 (Implementation & Testing — `L2`/`L3`):** Clean upstream patch across all active code paths, failing-first unit tests, complete `ledger.json`, and adversarial code review of every touched file.
6. **Stage 5 (Paper Draft & Claim/Citation Binding):** `validate_registry.py --strict-docs`, `verify_citations.py`, `build_claims.py`, AI-use disclosure, and multi-referee review.
7. **Stage 6 (Dual-Path Kernel Verification & Archival):** Public **Tier A** GitHub Actions `bubblewrap` run with SLSA/OIDC attestation + permanent Zenodo/Release DOI + human GPG-signed tag.
8. **Stage 7 (Upstream PR & Journal Submission):** Full-pipeline-first submission with transparent limitations and claim-ladder badges.

---

## Domain Packs

| Domain | Status | Scope & Highlights |
| :--- | :--- | :--- |
| [`domains/swmm/`](domains/swmm/README.md) | **29 theorems** (`13` T12 + `16` T13), `L1` + `L2` | EPA SWMM / OpenSWMM side-orifice `0.25·D` crown-transition blend (`T12`, [`HydroCouple/openswmm.engine#244`](https://github.com/HydroCouple/openswmm.engine/pull/244)) and `SLOT` + `VARIABLE_STEP` surcharged timestep bypass & two-branch limiter (`T13`, [`HydroCouple/openswmm.engine#245`](https://github.com/HydroCouple/openswmm.engine/pull/245)). 100% self-contained Lean `v4.36.0` package (`FloodLeanSwmm`). |
| [`domains/benchmark1d2d/`](domains/benchmark1d2d/README.md) | **63 theorems** (13 cases), `L1` | Scott Jeffers's `Benchmark1D2D` verified reference sidecar track: `A1F-020` Bélanger jump, `A1F-010` Ritter and `A1F-011` Stoker dam breaks, `A1F-040`–`043` SWASHES bump, `A2A-001` Thacker bowl (2D), `A1F-001` MacDonald backwater (friction), `A1D-001`–`004` drainage (circular pipe, surcharge, storage drain, pump). |
| [`domains/sfincs/`](domains/sfincs/README.md) | Planned domain stub | SFINCS structure rating continuity & conservation (`RatingCertificate`, dike breach & box culvert transitions). |
| [`domains/taudem/`](domains/taudem/README.md) | Planned domain stub | TauDEM / terrain-routing numerical invariants (`D-Infinity` precision & flow-direction consistency). |
| [`domains/hecras/`](domains/hecras/README.md) | Planned domain stub | Subgrid 2D semi-implicit solver & hydraulic-table invariants (Casulli/Stieltjes/hypsometric bridges). |

---

## Quickstart

### 1. Validate Registry, Claims & Pipeline Tests (Python 3.10+, stdlib + pytest)

```bash
python scripts/validate_registry.py --strict-docs
python scripts/leak_scan.py
python -m pytest tests/test_pipeline.py -v
```

### 2. Run the 7-Step Verification Gate on a Domain

**Option A — Public Tier A (GitHub Actions + SLSA Build Provenance):**
Trigger [`.github/workflows/verify-domain.yml`](.github/workflows/verify-domain.yml) via `workflow_dispatch` (or push changes under `domains/swmm/**`).

**Option B — Docker Container (Linux / macOS / Windows WSL2):**
```bash
bash gate/runners/docker.sh --domain domains/swmm
```

**Option C — Local Native Linux `bubblewrap`:**
```bash
bash gate/runners/local_bwrap.sh --domain domains/swmm
```

---

## Contributing & Governance

FloodLean is licensed under **MIT** with the **Developer Certificate of Origin (DCO)** — **no CLA required**. Every commit must include a `Signed-off-by:` trailer (`git commit -s`). See [`CONTRIBUTING.md`](CONTRIBUTING.md) for commit identity separation rules, Stage 0–7 requirements, and how to add a new domain pack.
