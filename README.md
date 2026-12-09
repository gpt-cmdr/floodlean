# FloodLean v2.0

[![Code License: MIT + DCO](https://img.shields.io/badge/Code%20%26%20Skills-MIT%20%2B%20DCO-blue.svg)](LICENSE)
[![Docs License: CC-BY-4.0](https://img.shields.io/badge/Methodology%20%26%20Docs-CC--BY--4.0-green.svg)](LICENSE-DOCS)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](domains/swmm/lean-toolchain)
[![Verification: KERNEL-VERIFIED (EXACT ARITHMETIC)](https://img.shields.io/badge/Verification-KERNEL--VERIFIED%20(EXACT%20ARITHMETIC)-brightgreen.svg)](METHODOLOGY.md)
[![ASME V&V 20 / NASA-STD-7009B](https://img.shields.io/badge/Framing-ASME%20V%26V%2020%20%7C%20NASA--STD--7009B-informational.svg)](METHODOLOGY.md)

**Portable open-science verification framework combining Lean 4 formal proofs, compiled-engine differential probes, cross-family adversarial refereeing, and claim-bound publication QA/QC.**

Start here:
- **New researcher or agent? (3 minutes):** [`QUICKSTART_FOR_AGENTS.md`](QUICKSTART_FOR_AGENTS.md)
- **Canonical agent operating contract:** [`AGENTS.md`](AGENTS.md) (mirrored by [`CLAUDE.md`](CLAUDE.md) and [`GEMINI.md`](GEMINI.md))
- **6-skill portable kit:** [`.agents/skills/`](.agents/skills/)
- **Architecture & lessons learned:** [`METHODOLOGY.md`](METHODOLOGY.md) and [`docs/PIPELINE_DECISION_MATRIX.md`](docs/PIPELINE_DECISION_MATRIX.md)
- **Intellectual lineage, standards & acknowledgments:** [`ATTRIBUTION.md`](ATTRIBUTION.md)

---

## 3-Track Stage 0 Router

FloodLean v2.0 decouples routine software engineering from formal proofs and academic publication so every task gets the right level of rigor:

| Track | Scope | Required Gate |
| :--- | :--- | :--- |
| **Track 1 — Engineering PR** | Routine fixes, refactors, performance work, CI/build updates | Differential parity tests (`L2`) + upstream CI + `scripts/leak_scan.py` + DCO `Signed-off-by:`. **Zero Lean/paper gate.** |
| **Track 2 — Verified Bug Fix / Numerical Invariant** | Numerical defects or solver-kernel invariants backed by formal proof | Failing-first real-engine probe (`L2`) + exact Lean 4 `Spec/`/`Challenge/`/`Witness/`/`Proof/` (`L1`) + Tier A `bubblewrap --paranoid` + SLSA CI + cross-family adversarial audit (`0` Blockers/Majors). |
| **Track 3 — Academic Paper / Technical Note** | Publishable papers, technical notes, or preprints | **Stage 0 live Crossref/arXiv prior-art check** + Track 2 (when proving) + line-anchored `CLAIM_MAP.md` + live DOI check + SHA-256 raw logs + `"What Lean Does NOT Prove"` + `AI_DISCLOSURE.md` + cross-family `ACCEPT` + explicit co-author consent. |

---

## Default Multi-Model Reference Recipe (with Provider Overrides)

FloodLean pairs complementary model families with deterministic machine checkers:

- **Google Gemini:** Default builder, Lean 4 prover, heavy build/benchmark harness author, and systems integrator.
- **Anthropic Claude:** Default fresh-context adversarial referee and Stage 0 prior-art triage / scientific writing specialist.
- **Deterministic Machine Arbiters:** Lean `v4.36.0` multi-kernel `bubblewrap --paranoid` (5 independent kernel implementations, 6 checks) + GitHub Actions SLSA attestations, compiler/GPU sanitizers, compiled-engine differential probes, and live Crossref/DataCite/arXiv APIs.
- **Provider Overrides:** Swap in any preferred provider (e.g., Codex/OpenAI, open-weights, or reversed roles) via gitignored `.floodlean.site.toml` while preserving **`Builder Family A != Referee Family B != Deterministic Kernel`**.

---

## Canonical 6-Skill Portable Kit (`.agents/skills/`)

Drop `.agents/skills/` + `AGENTS.md` + `scripts/{pre_pr_check,leak_scan,verify_citations,check_claim_map}.py` into any computational-science repository:

1. **[`stage0-triage`](.agents/skills/stage0-triage/SKILL.md)** — 3-Track Router, live Crossref/arXiv prior-art check (`[F]`/`[S]`/`[U]`), falsifier hunt, and early kill rules.
2. **[`lean-formalize-and-gate`](.agents/skills/lean-formalize-and-gate/SKILL.md)** — `L1` exact-arithmetic `Spec/`/`Challenge/`/`Witness/`/`Proof/`, `comparator.json`, `SHA256SUMS.txt`, `GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm`, Tier A SLSA CI, and `L4` float guidance.
3. **[`empirical-diff-probe`](.agents/skills/empirical-diff-probe/SKILL.md)** — `L2` failing-first real-engine probes, build-timestamp hygiene, matched-tolerance same-host benchmarks, sanitizers/PTX audits, and SHA-256 raw log manifests.
4. **[`adversarial-referee`](.agents/skills/adversarial-referee/SKILL.md)** — Fresh-context cross-family review rubric, independent recomputation, `BLOCKER`/`MAJOR`/`MINOR` ledger, and review-receipt JSON.
5. **[`paper-claim-map-and-pdf`](.agents/skills/paper-claim-map-and-pdf/SKILL.md)** — Line-anchored `CLAIM_MAP.md`, live DOI verification, `AI_DISCLOSURE.md` (Elsevier/AGU/ASCE/ITP 2027), pre-submission co-author consent banners, PDFs, and `REVIEW_GUIDE.md`.
6. **[`upstream-pr-etiquette`](.agents/skills/upstream-pr-etiquette/SKILL.md)** — Minimal upstream diffs, CLA/DCO discipline, zero-leak checks, honest before/after caveat tables, and respectful human+agent handoff.

---

## Verification Scope, Claim Ladder (`L1–L4`) & What Lean Does NOT Prove

FloodLean proofs carry the label **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** and constitute **mathematical code verification evidence** under **ASME V&V 20-2009 (R2021)** and **NASA-STD-7009B** — **never** solution verification, physical validation, a PE seal, or FEMA/USACE regulatory approval.

| Rung | Label | Meaning |
| :--- | :--- | :--- |
| **`L1`** | **`Model-Proved`** | Lean `v4.36.0` exact real-arithmetic abstraction (`propext`, `Quot.sound`, `Classical.choice` only; `0` `sorry`; `0` `native_decide`), replayed by `leanchecker` and `lake comparator --paranoid`. |
| **`L2`** | **`Oracle-Tested`** | `L1` + compiled-engine dense differential, finite-difference, or unit tests verifying implementation parity against the frozen Lean spec. |
| **`L3`** | **`Trace-Replayed`** | `L2` + instrumented solver execution emitting exact rational traces replayed directly through `lean --run`. |
| **`L4`** | **`Float-Verified`** | `L1` + machine-checked IEEE-754 floating-point rounding / interval error bounds (e.g., `Init.Data.Float.Model` or `FloatLib`). |

| Aspect | Covered by `L1` Lean Proof? | How FloodLean Addresses It |
| :--- | :---: | :--- |
| **IEEE-754 floating-point rounding / cancellation** | No | Verified via `L2` compiled-engine tests or `L4` float bounds. |
| **Engine cut-off tolerances & guard clamps** (`FUDGE`, `MinRouteStep`, wet/dry thresholds) | No (outside modeled branch) | Documented explicitly in theorem caveats and tested in `L2`. |
| **Unmodeled solver branches** (flap gates, unrelaxed pumps, outer nonlinear loops) | No | Checked during Stage 2 Blind Back-Translation and bounded in `Spec/*.lean`. |
| **Solver convergence on arbitrary real-world meshes** | No | Evaluated empirically in Stage 4 with a complete negative-result `ledger.json`. |
| **Physical validation / regulatory acceptance** | No | Out of scope for mathematical Code Verification (ASME V&V 20 / NASA-STD-7009B). |

---

## Isolated Domain Packs (Tier A SLSA Attestation)

Each domain under `domains/<name>/` has its own `lakefile.toml`, `comparator.json`, and isolated `FORMAL_TREE_SHA256`, verified cleanly by [`.github/workflows/verify-domain.yml`](.github/workflows/verify-domain.yml) (`bubblewrap --paranoid` + `actions/attest-build-provenance@v2`):

| Domain | Status | Scope & Highlights |
| :--- | :--- | :--- |
| [`domains/swmm/`](domains/swmm/README.md) | **29 theorems** (`13` T12 + `16` T13), `L1` + `L2`, Tier A SLSA | EPA SWMM / OpenSWMM side-orifice `0.25·D` crown-transition blend (`T12`, [`HydroCouple/openswmm.engine#244`](https://github.com/HydroCouple/openswmm.engine/pull/244)) and `SLOT` + `VARIABLE_STEP` surcharged timestep bypass & two-branch limiter (`T13`, [`HydroCouple/openswmm.engine#245`](https://github.com/HydroCouple/openswmm.engine/pull/245)). |
| [`domains/benchmark1d2d/`](domains/benchmark1d2d/README.md) | **63 theorems** (13 cases), `L1`, Tier A SLSA workflow wired | Scott Jeffers's `Benchmark1D2D` verified reference sidecar track: `A1F-020` Bélanger jump, `A1F-010` Ritter and `A1F-011` Stoker dam breaks, `A1F-040`–`043` SWASHES bump, `A2A-001` Thacker bowl (2D), `A1F-001` MacDonald backwater (friction), `A1D-001`–`004` drainage (circular pipe, surcharge, storage drain, pump). |
| [`domains/sfincs/`](domains/sfincs/README.md) | Planned domain stub | SFINCS structure rating continuity & conservation (`RatingCertificate`, dike breach & box culvert transitions). |
| [`domains/taudem/`](domains/taudem/README.md) | Planned domain stub | TauDEM / terrain-routing numerical invariants (`D-Infinity` precision & flow-direction consistency). |
| [`domains/hecras/`](domains/hecras/README.md) | Planned domain stub | Subgrid 2D semi-implicit solver & hydraulic-table invariants. |

---

## One-Command Local Pre-PR & Domain Checks

```bash
# Single-command pre-PR QA/QC (leak scan + DCO + claim maps + citations + optional receipt)
python scripts/pre_pr_check.py

# Fast pure-Python framework & pipeline unit tests + strict registry validation
python -m unittest discover -s tests -v
python scripts/validate_registry.py --strict-docs

# Replay an isolated Lean v4.36.0 domain pack locally (Docker or native Linux bubblewrap)
bash gate/runners/docker.sh --domain domains/swmm
bash gate/runners/local_bwrap.sh --domain domains/swmm
```

---

## Dual Licensing & Contributing

- **Code, Scripts, Lean 4 Proofs & `.agents/skills/`:** **MIT License** ([`LICENSE`](LICENSE)).
- **Methodology, Guides & Documentation:** **CC-BY-4.0** ([`LICENSE-DOCS`](LICENSE-DOCS)).
- **Pre-Submission Manuscripts (`papers/`):** Explicitly marked for co-author consent before any preprint or journal submission.
- **Governance:** **Developer Certificate of Origin (DCO)** — no CLA required. Commit with `git commit -s`. See [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`ATTRIBUTION.md`](ATTRIBUTION.md).
