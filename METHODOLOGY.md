# FloodLean v2.0 Methodology & Architecture

This guide explains how FloodLean's **Two-Filter Stage 0 Discovery & 3-Track Router**, **`L1–L4` Claim Ladder**, **Dual-Tier Kernel Verification**, **Cross-Family Adversarial Gate**, and **Lessons Learned** fit together into a portable open-science verification workflow.

---

## 1. End-to-End Architecture

FloodLean separates every engineering or scientific task into **Layer 1 (Portable Core)** and **Layer 2 (Local Site Profile)**:

- **Layer 1 (`floodlean`, public MIT + CC-BY-4.0 + DCO):**
  - Cross-tool agent entrypoints (`AGENTS.md`, `CLAUDE.md`, `GEMINI.md`) and the **7-skill portable kit** (`.agents/skills/`).
  - Isolated per-domain Lean `v4.36.0` packages (`domains/<name>/`) with independent `FORMAL_TREE_SHA256` hashes so updating one domain never invalidates another domain's receipts.
  - Hardened `GATE_SH_VERSION=2` runner kit (`GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm`, `gate/AxiomAudit.lean`, `gate/runners/{local_bwrap,docker,slurm}` — always pass the `domains/<name>` path, never bare `<name>`).
  - Lightweight pre-PR & publication QA/QC scripts (`scripts/pre_pr_check.py`, `scripts/leak_scan.py`, `scripts/verify_citations.py`, `scripts/check_claim_map.py`, `scripts/validate_registry.py`, `scripts/build_claims.py`).
- **Layer 2 (gitignored `.floodlean.site.toml`):**
  - Adopter-configured `[mission]` lanes (`core_lane`, `adjacent_lanes`, `out_of_lane_policy`, `min_e2e_perf_gain_pct`), local compute backend, HPC queue settings, and contributor-chosen model overrides. Never committed to any public repository.

---

## 2. Two-Filter Stage 0 Discovery & 3-Track Router

**Real practical progress is the goal; a paper is an optional byproduct.** FloodLean replaces one-size-fits-all bureaucracy with a two-stage, two-filter Stage 0 workflow that separates divergent candidate mining from convergent screening and never gates a clean Track 1 PR behind proof or paper criteria:

```text
Target Codebase / Workload (scoped to .floodlean.site.toml [mission])
     │
     ▼
[Stage 0 Discovery] (.agents/skills/stage0-discovery/SKILL.md — Builder family)
     └─ 7 Mathematical Forensics + 5 Practical Performance patterns → 5–10 falsifiable candidates
     │
     ▼
[Stage 0 Triage — Filter 1: Practical Value & Mission Fit] (.agents/skills/stage0-triage/SKILL.md — Referee family)
     ├─ Checks: Lane fit + Concrete impact (real defect or >=15–20% e2e gain) + ROI quadrant + Reality check
     ├──► PARK (Out of Lane)                → 5-line note and STOP
     ├──► DROP (Mirage / Refuted / Low-ROI) → stop early, zero wasted effort
     ├──► SHIP (Track 1: Engineering PR)    → L2 parity + upstream CI + leak_scan + DCO (ZERO Lean/paper gate)
     └──► SHIP + PROVE (Track 2 candidate)  → Filter 2 Lean L1 cutoff check
            │
            ▼
[Stage 0 Triage — Filter 2: Optional Additive Promotion (Never Gates Track 1)]
     ├──► Track 2 (+ Lean L1): silent math defect, core kernel/limiter, or cross-solver invariant (default L1+L2)
     │      └─ L2 failing-first probe + L1 Lean Spec/Witness/Proof + Tier A SLSA + Cross-Family Audit
     └──► Track 3 (+ Paper / Technical Note / Software Paper — HUMAN-GATED)
            └─ Parity-First Maturity Gate (real impl + wide parity + stable design + frozen Lean)
               + Live Crossref/DataCite/arXiv prior-art check ([F]/[S]/[U] + DOI quarantine)
               + 10-Point Positive Rubric (>=7/10, zero hard-kills) + Venue-Fit Router
               + 1-Page Track 3 Promotion Memo → EXPLICIT HUMAN APPROVAL REQUIRED BEFORE DRAFTING
               + CLAIM_MAP.md + Live DOIs + SHA-256 logs + "What Lean Does NOT Prove"
               + AI_DISCLOSURE.md + PDF Raw-Byte/URI Check + Cross-Family ACCEPT + Co-Author Consent
```

---

## 3. Four-Level Claim Ladder (`L1–L4`) & Scope Honesty

Within **ASME V&V 20-2009 (R2021)** and **NASA-STD-7009B**, formal theorems are strictly **mathematical code verification evidence** — never physical validation, solution verification, a PE seal, or regulatory approval. Every theorem, PR, and manuscript table states its exact rung:

| Rung | Label | What It Establishes | Residual Gap Closed By |
| :--- | :--- | :--- | :--- |
| **`L1`** | **`Model-Proved`** | Exact real-arithmetic Lean `v4.36.0` proof (`propext`, `Quot.sound`, `Classical.choice` only; `0` `sorry`; `0` `native_decide`), checked by `leanchecker` + `lake comparator --paranoid`. | Spec fidelity & floating-point gap → `L2`, `L3`, `L4`, and `"What Lean Does NOT Prove"`. |
| **`L2`** | **`Oracle-Tested`** | `L1` + failing-first, finite-difference, or dense differential tests on the compiled solver across all active code paths. | Finite test coverage → `L3` or `L4`. |
| **`L3`** | **`Trace-Replayed`** | `L2` + exact rational solver execution traces replayed step-by-step through `lean --run`. | IEEE-754 rounding outside rationalized steps → `L4`. |
| **`L4`** | **`Float-Verified`** | `L1` + machine-checked IEEE-754 rounding / interval error bounds (e.g., Lean `v4.36.0` `Init.Data.Float.Model` or `FloatLib`). | Physical modeling & field validation (outside Code Verification). |

---

## 4. Dual-Tier Kernel Verification (Tier A vs. Tier B)

| Tier | Execution Environment | Trust Anchor | Permitted Public Label |
| :--- | :--- | :--- | :--- |
| **Tier A (Public External Trust Anchor)** | Clean-room **GitHub Actions** (`ubuntu-24.04`) running `GATE_SH_VERSION=2` inside `bubblewrap` (`--paranoid`: 5 independent kernel implementations, 6 checks) + **SLSA Build Provenance** (`actions/attest-build-provenance@v2` / Sigstore OIDC) + Zenodo/Release DOI. | Independently re-executable and cryptographically verifiable by any external referee without trusting private hardware. | **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** (`TIER A — PUBLIC ATTESTED`) |
| **Tier B (Local Fast Witness)** | Local air-gapped Linux `bubblewrap` (`GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm`, `local_bwrap.sh`, or Docker container; `rebuilt=1`, `network=down`). | Fast local iteration witness only; never sole basis for public journal claims. | **`KERNEL-VERIFIED (TIER B — LOCAL SANDBOX)`** |

---

## 5. Cross-Family Adversarial Gate

An LLM auditing its own output suffers from shared blind spots and persuasive chain-of-thought bias. FloodLean enforces:

```text
Builder Family A  !=  Referee Family B  !=  Deterministic Kernel
```

- **Default reference pairing:** Google Gemini builds/proves/integrates; Anthropic Claude conducts a **fresh-context** adversarial audit (zero shared builder chat history), Stage 0 prior-art triage, and scientific prose review; Lean 4 kernels + sanitizers + live Crossref/arXiv APIs act as deterministic arbiters.
- **Machine-checked review receipt:** Every Track 2/3 merge or submission validates a review-receipt JSON (normalized `builder_family != reviewer_family`, `fresh_context == true`, explicit accepted `verdict`, `reviewed_commit` matching `HEAD`, `open_blockers == 0`, `open_majors == 0`) via `python scripts/pre_pr_check.py --review-receipt <path>`.
- **Human accountability:** Under NASA-STD-7009B and publisher policies, LLM refereeing is pre-submission internal QA — never independent peer review and never a substitute for human co-author / PE / PhD sign-off.

---

## 6. What Worked / What Broke (Lessons Codified in v2.0)

| Lesson | What Broke Early On | How FloodLean v2.0 Fixes It |
| :--- | :--- | :--- |
| **Decouple routine PRs & protect practical wins** | Running Lean/paper checklists on pure engineering or performance PRs stalled velocity, and rejecting narrow fixes as "not a paper" threw away real engineering value. | **Two-Filter Stage 0 (`stage0-discovery` + `stage0-triage`):** Filter 1 ships practical Track 1 fixes (`L2` parity + upstream CI + `leak_scan` + DCO) with zero Lean/paper ceremony; Filter 2 is strictly additive. |
| **Kill mirages & premature papers at Stage 0** | Polishing benchmarks comparing naive hand-written loops against real compilers, drafting papers before wide parity passed, or proving textbook algebra wasted days before hitting rejection. | **Filter 1 Reality Check + Filter 2 Parity-First & Human Gate:** Upstream git/issue check + exact-rational falsifier + live binary probe first; Track 3 requires Parity-First Maturity, live `[F]`/`[S]`/`[U]` prior-art check, `>= 7/10` rubric score, and a human-approved **1-page Track 3 Promotion Memo** before drafting. |
| **Prevent vacuous Lean specs** | Over-constrained hypotheses can accidentally imply `False`, making any theorem trivially provable without modeling the engine. | **Mandatory `Witness/*.lean` + Blind Back-Translation:** Every theorem proves its hypothesis bundle is inhabited and is diffed back to C/C++/Rust/Fortran by an independent model family. |
| **Audit ALL touched code paths** | Reviewing only a C patch while skipping its C++ port or test harness allowed parity bugs to slip into draft PRs. | **Full-Diff Audit Rule:** Any touched file skipped in `adversarial-referee` is an automatic `BLOCKER`. |
| **Isolate domain hashes** | Sharing one Lean workspace across unrelated engines caused a SWMM proof edit to invalidate HEC-RAS/Benchmark1D2D receipts. | **Per-Domain Packages (`domains/<name>/`):** Each domain has its own `lakefile.toml`, `comparator.json`, and `FORMAL_TREE_SHA256`. |
| **Bind every manuscript number & sanitize PDFs** | Stale line numbers, unverified DOIs, unlogged benchmark claims, and local `file://` URIs or browser metadata leaked during HTML→PDF rendering. | **`check_claim_map.py` + `verify_citations.py --live` + `SHA256SUMS.txt` + PDF Raw-Byte/URI Check:** Bounds-check lines/anchors, verify DOIs, rewrite relative links to HTTPS before rendering, and run PyMuPDF + raw-byte/decoded-stream checks confirming `0` `file://` URIs, `0` drive paths, and `0` raw `$`/LaTeX. |
| **Zero-leak public hygiene** | Internal hostnames, local drive paths, or retired endorsement terms leaked into draft docs and logs. | **`scripts/leak_scan.py` + `scripts/pre_pr_check.py`:** Hard CI and local pre-PR blockers enforce `0` hits across scanned text files. |

> **Tooling scope notes:**
> - `scripts/leak_scan.py` scans UTF-8 text files (skipping `.git/`, `.lake/`, `build/`, `dist/`, `__pycache__/`, and binary files containing NUL bytes in the first 4 KiB such as rendered PDFs); retired endorsement terms are checked on `.md`/`.yml`/`.yaml` files with a narrow allow-list for the conference proper name *"Certified Programs and Proofs"*. Binary PDFs must be inspected separately via PyMuPDF text/link-annotation extraction and raw-byte/decoded-stream scans before hosting (see `.agents/skills/paper-claim-map-and-pdf/SKILL.md`).
> - `scripts/leak_scan.py`'s local-drive rule specifically checks backslash-delimited Windows drive prefixes (`G:` and `H:` drive roots with backslashes, plus the `C:` `Users` backslash prefix) rather than forward-slash drive paths (e.g., `<drive>:/...`), alternate drive letters, or POSIX/WSL mount prefixes (`/mnt/...`); run an independent path grep before public release.
> - `scripts/verify_citations.py --live` reports BibTeX entries without a DOI or arXiv ID as `no-identifier` (`[NO-ID]`) without fetching them live, so `0 [FAIL]` means zero broken or mismatched identifiers — URL-only or manual references still require human inspection.

For the complete stage-by-stage operational table (Stages 0–7), see [`docs/PIPELINE_DECISION_MATRIX.md`](docs/PIPELINE_DECISION_MATRIX.md).
