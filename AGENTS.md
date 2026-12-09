# AGENTS.md — FloodLean v2.0 Portable Open-Science Verification Framework

Canonical operating contract for all AI coding agents and human contributors working in **FloodLean** (or adopting the FloodLean kit in a downstream repository). Keep `CLAUDE.md` and `GEMINI.md` as thin pointers to this file so instructions never drift.

---

## 1. Mission & Hard Invariants

FloodLean provides an engine-agnostic Lean 4 (`v4.36.0`) formal verification, differential engine testing, adversarial cross-family review, and claim-bound publication harness for computational science and engineering.

1. **Terminology & Liability Framing (ASME V&V 20-2009 (R2021) / NASA-STD-7009B):**
   - Required public label: **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** — mathematical **code verification** evidence only; **never** solution verification, physical validation, a Professional Engineer (PE) seal, or regulatory approval.
   - Never use retired blanket-endorsement words blocked by [`scripts/leak_scan.py`](scripts/leak_scan.py) or [`scripts/lint_docs.py`](scripts/lint_docs.py).
2. **Four-Level Claim Ladder (`L1–L4`) — mandatory on every theorem, PR, and paper table:**
   - **`L1` (`Model-Proved`):** Exact-arithmetic Lean `v4.36.0` theorem (`propext`, `Quot.sound`, `Classical.choice` only; `0` `sorry`; `0` `native_decide`), replayed by `leanchecker` and `lake comparator --paranoid` (5 independent kernel implementations, 6 checks).
   - **`L2` (`Oracle-Tested`):** `L1` (or mathematical spec) + compiled-engine differential, finite-difference, or failing-first unit tests confirming implementation parity.
   - **`L3` (`Trace-Replayed`):** `L2` + instrumented engine execution emitting exact rational traces replayed directly through `lean --run`.
   - **`L4` (`Float-Verified`):** `L1` + machine-checked IEEE-754 rounding/interval bounds (e.g., Lean `v4.36.0` `Init.Data.Float.Model` or `FloatLib`).
3. **Mandatory Scope Boundary:** Every Track 2 PR and Track 3 paper MUST include an explicit **"What Lean Does NOT Prove"** table (floating-point rounding, guard clamps, unmodeled branches, solver convergence, physical validation).
4. **Zero-Leak Hygiene:** Never commit internal hostnames, private IP addresses, local drive paths, private repository URLs, credentials, or personal account identifiers. Verify with `python scripts/leak_scan.py` (`0` hits).
5. **DCO & Human Identity Separation:** Every commit MUST carry a DCO `Signed-off-by:` trailer (`git commit -s`). Human maintainers and AI assistants use distinct identities; final releases, archival DOIs, and pre-submission co-author approvals require human sign-off.
6. **Dual Licensing & Co-Author Consent:**
   - Code, scripts, Lean proofs, and skills: **MIT** ([`LICENSE`](LICENSE)).
   - Methodology, guides, and documentation: **CC-BY-4.0** ([`LICENSE-DOCS`](LICENSE-DOCS)).
   - Pre-submission drafts under `papers/`: carry an explicit **"Pre-Submission Draft — Co-Author Consent Required"** banner until all named co-authors approve.

---

## 2. Stage 0 Three-Track Router (Route BEFORE Writing Code or Proofs)

Classify every task into exactly one track at Stage 0. Never apply Track 3 ceremony to a Track 1 patch, and never ship a Track 3 paper without passing Stage 0 prior-art triage first.

| Track | When to Choose | Required Gates | Explicitly NOT Required |
| :--- | :--- | :--- | :--- |
| **Track 1 — Engineering PR** | Routine bug fix, refactor, performance optimization, build/CI cleanup, or API improvement without formal-proof claims. | Failing-first / differential parity tests (`L2`) + upstream CI + `scripts/leak_scan.py` + DCO `Signed-off-by:`. | **Zero Lean gate. Zero paper gate.** Do not stall routine engineering PRs with proof theater. |
| **Track 2 — Verified Bug Fix / Numerical Invariant** | Numerical defect, conservation/monotonicity/continuity invariant, or solver-kernel specification backed by machine-checked proof. | 1. Failing-first real-engine probe (`L2`).<br>2. Exact Lean 4 `Spec/` + `Challenge/` + non-vacuity `Witness/` + `Proof/` (`L1`).<br>3. Tier A `bubblewrap --paranoid` + SLSA CI (`verify-domain.yml`).<br>4. Fresh-context cross-family adversarial audit (`0` open Blockers, `0` open Majors). | Paper manuscript or Zenodo preprint (unless escalated to Track 3). |
| **Track 3 — Academic Paper / Technical Note** | Publishable research finding, benchmark study, or formal-verification paper targeting a peer-reviewed venue or preprint server. | 1. **Stage 0 live prior-art & novelty check FIRST** (Crossref + arXiv, `[F]`/`[S]`/`[U]` tags).<br>2. All Track 2 gates (when formal proofs are claimed).<br>3. Line-anchored `CLAIM_MAP.md` (`scripts/check_claim_map.py`).<br>4. Live DOI/arXiv check (`scripts/verify_citations.py --live`).<br>5. SHA-256 raw log manifests (`SHA256SUMS.txt`).<br>6. Explicit `"What Lean Does NOT Prove"` table.<br>7. Auto-generated `AI_DISCLOSURE.md` (Elsevier/AGU/ASCE/ITP 2027 compliant).<br>8. Fresh-context cross-family adversarial `ACCEPT` (`0` Blockers/Majors).<br>9. Explicit consent from all named co-authors before any preprint/journal submission. | — |

---

## 3. Default Multi-Model Reference Recipe (with Provider Overrides)

FloodLean is engineered around **role-specialized, cross-family separation** backed by deterministic machine checkers:

| Role | Default Reference Pairing | Core Responsibility |
| :--- | :--- | :--- |
| **Builder / Prover / Integrator** | **Google Gemini** | High-throughput implementation, Lean 4 theorem proving, heavy C/C++/Rust/Python builds, differential test harnesses, and systems integration. |
| **Adversarial Referee** | **Anthropic Claude** | Fresh-context, zero-shared-history adversarial code, math, and manuscript refereeing (`BLOCKER`/`MAJOR`/`MINOR`, independent recomputation, `ACCEPT`/`REVISE`/`REJECT`). |
| **Prior-Art Triage & Scientific Writing** | **Anthropic Claude** | Stage 0 literature/prior-art synthesis, falsifier scoping, clear technical prose, and venue-policy checks. |
| **Deterministic Machine Gates** | **Non-LLM Kernels & APIs** | Lean `v4.36.0` multi-kernel `bubblewrap --paranoid` + GitHub Actions SLSA attestations, compiler/GPU sanitizers, compiled-engine differential probes, live Crossref/DataCite/arXiv APIs. |

**Provider Overrides:** Contributors may substitute any model families or open-weights providers (e.g., OpenAI Codex, local models, or reversed Gemini/Claude roles) in a gitignored `.floodlean.site.toml`, provided **strict family independence is preserved**:

```text
Builder Family A  !=  Referee Family B  !=  Deterministic Kernel
```

Never let the same model family self-approve its own proof specification, upstream PR, or manuscript.

---

## 4. Canonical 6-Skill Portable Kit

Load the matching skill from `.agents/skills/<name>/SKILL.md` before executing its stage:

| Skill | Path | Use When |
| :--- | :--- | :--- |
| **`stage0-triage`** | [`.agents/skills/stage0-triage/SKILL.md`](.agents/skills/stage0-triage/SKILL.md) | Starting any task: route Track 1/2/3, run live Crossref/arXiv prior-art check, hunt falsifiers, kill non-papers early. |
| **`lean-formalize-and-gate`** | [`.agents/skills/lean-formalize-and-gate/SKILL.md`](.agents/skills/lean-formalize-and-gate/SKILL.md) | Writing `Spec/`/`Challenge/`/`Witness/`/`Proof/`, `comparator.json`, `SHA256SUMS.txt`, running `GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm` and Tier A SLSA CI. |
| **`empirical-diff-probe`** | [`.agents/skills/empirical-diff-probe/SKILL.md`](.agents/skills/empirical-diff-probe/SKILL.md) | Building `L2` failing-first real-engine probes, matched-tolerance benchmarks, sanitizer/PTX audits, and SHA-256 raw log manifests. |
| **`adversarial-referee`** | [`.agents/skills/adversarial-referee/SKILL.md`](.agents/skills/adversarial-referee/SKILL.md) | Running a fresh-context cross-family audit with independent recomputation, severity ledger, and review-receipt JSON. |
| **`paper-claim-map-and-pdf`** | [`.agents/skills/paper-claim-map-and-pdf/SKILL.md`](.agents/skills/paper-claim-map-and-pdf/SKILL.md) | Producing `CLAIM_MAP.md`, live DOI receipts, `AI_DISCLOSURE.md`, pre-submission draft headers, PDFs, and `REVIEW_GUIDE.md`. |
| **`upstream-pr-etiquette`** | [`.agents/skills/upstream-pr-etiquette/SKILL.md`](.agents/skills/upstream-pr-etiquette/SKILL.md) | Preparing minimal, respectful upstream PRs with DCO/CLA discipline, `leak_scan.py`, honest caveats, and human+agent handoff. |

---

## 5. Mandatory Pre-PR Command

Before opening any pull request or requesting adversarial review, run the single-command local gate:

```bash
python scripts/pre_pr_check.py
# With live Crossref/arXiv DOI check, paper validation, and adversarial receipt check:
python scripts/pre_pr_check.py --live-dois --paper papers/<slug> --review-receipt <receipt.json>
# Run the 7-step Lean verification gate directly on a domain path with paranoid multi-kernel replay (always pass domains/<name>, not bare <name>):
GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm
```

Keep per-domain Lean packages (`domains/<name>/`) isolated: never edit another domain's files when working on a single domain, so unrelated `FORMAL_TREE_SHA256` receipts remain intact. For full architectural details and provenance lineage, see [`METHODOLOGY.md`](METHODOLOGY.md), [`ATTRIBUTION.md`](ATTRIBUTION.md), and [`QUICKSTART_FOR_AGENTS.md`](QUICKSTART_FOR_AGENTS.md).
