# Attribution, Intellectual Lineage & Standards

FloodLean v2.0 stands on decades of computational-engineering V&V standards, interactive theorem proving research, open-source hydrology/hydraulics stewardship, and multi-model AI verification methodology. This document records our intellectual lineage so external researchers and their agents can trace, audit, cite, and remix every component honestly.

---

## 1. Multi-Model Verification Paradigm

FloodLean is designed around **complementary multi-model mixtures** paired with **cross-family adversarial separation** and **deterministic machine verifiers**:

- **Google Gemini (`Neon`):** Default reference engine for high-throughput implementation, Lean 4 theorem proving, large C/C++/Rust/Python builds, differential probe harnesses, and systems integration.
- **Anthropic Claude (`Fable`, `Sonnet`, `Opus`):** Default reference family for fresh-context adversarial refereeing (`Fable`), Stage 0 prior-art triage, literature synthesis, and clear scientific writing (`Sonnet` / `Opus`).
- **Deterministic Machine Arbiters (Non-LLM):** Lean `v4.36.0` multi-kernel checking (`leanchecker`, `nanoda`, `lean4lean`, `lake comparator --paranoid`) inside `bubblewrap` + GitHub Actions SLSA attestations, compiler/GPU sanitizers, compiled-engine differential tests, and live Crossref/DataCite/arXiv APIs.

**Operationalizing "A Country of Geniuses in a Data Center":** Rather than treating a single LLM as an oracle, FloodLean operationalizes Dario Amodei's vision of specialized AI experts working in concert for open engineering science by splitting labor across complementary model families (`Builder Family A != Referee Family B`) and grounding every claim in non-negotiable deterministic kernels. Contributors can swap providers freely in `.floodlean.site.toml` as long as family independence and machine-checked gates stay intact.

---

## 2. Engineering V&V, Regulatory & Publishing Standards

| Standard / Policy | Role in FloodLean |
| :--- | :--- |
| **ASME V&V 20-2009 (R2021)** & **ASME VVUQ 1-2022** | Establishes the distinction between *Code Verification*, *Solution Verification*, and *Validation*. Anchors FloodLean's **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** framing strictly inside mathematical Code Verification. |
| **NASA-STD-7009B** (approved 2024-03-05) | Defines credibility factors (Verification vs. Validation vs. Technical Review independence) and explicit warning rules when assumptions or limits are unmet. |
| **Elsevier, AGU, ASCE & ITP 2027 Policies** | Ground our `AI_DISCLOSURE.md` structure (no AI co-authors; explicit tool/model/version/developer disclosure in Methods; ban on GenAI in external peer review) and archival requirements (**permanent Zenodo / release DOI** rather than bare GitHub links). |
| **Developer Certificate of Origin (DCO 1.1)** | Zero-CLA open contribution governance (`git commit -s`), with strict separation between human maintainer identities and AI coding assistants. |

---

## 3. Formal Methods & Software Provenance Foundations

- **Lean 4 (`v4.36.0`) & Multi-Kernel Replay:** Lean 4 core (`leanchecker`, `lean4export`, `lake comparator`), independent external checkers (`nanoda` / `nanoda_lib`, `lean4lean`), and Lean `v4.36.0`'s `Init.Data.Float.Model`.
- **Sandboxing & Cryptographic Provenance:** Linux `bubblewrap` (`bwrap --unshare-all`), **SLSA Build Provenance** (`actions/attest-build-provenance`, Sigstore OIDC transparency logs), and per-domain LF-normalized SHA-256 tree hashing.
- **Verified Numerical & Compiler Prior Art:**
  - **CompCert** — end-to-end verified compilation discipline and explicit specification-vs-implementation trust boundaries.
  - **Flocq** — foundational machine-checked formalization of IEEE-754 floating-point arithmetic.
  - **Alive2** — bounded translation validation and automated counterexample-first bug hunting for compiler transformations.
  - **`FloatLib`** (`arXiv:2609.19352`) — Lean 4 floating-point reasoning building blocks relevant to `L4` (`Float-Verified`) error bounds.
  - **Browne et al.** (`arXiv:2610.24548`) — formal-verification methodology and provenance insights informing trustworthy proof-pipeline design.

---

## 4. Domain Collaborators & Open-Source Inspiration

FloodLean's architecture, terminology, and 3-Track decoupling were shaped directly by open-source domain leaders and collaborators:

- **Caleb Buahin (`@cbuahin`, [`HydroCouple/openswmm.engine`](https://github.com/HydroCouple/openswmm.engine)):** Originated the `0.25*D` side-orifice fade-out blend design, enforced strict legacy-C / v6-C++ differential parity discipline, and set high upstream PR review standards that directly shaped FloodLean's `domains/swmm` proofs and `empirical-diff-probe` skill.
- **Scott Jeffers (`@scott-jeffers`, `Benchmark1D2D`):** Developed open 1D/2D hydraulic verification and validation taxonomy, championed explicit `L1`/`L2` separation and evidence profiles (over simplistic leaderboards), and provided the architectural critique that catalyzed public, portable `floodlean`.
- **Bob Dickinson (`@dickinsonre`, `swmm5-xsect-lean`):** Pioneered independent Lean 4 formalization of EPA SWMM cross-section geometry and contributed decades of SWMM hydraulics forensics informing Stage 0 prior-art checks and numerical edge-case hunts.
- **Qiusheng Wu (`@giswqs`, [`opengeos/terrio`](https://github.com/opengeos/terrio)):** Exemplified open geospatial Rust/Python community practices, pure-Rust / `wasm32` / `terrio-bench` performance hygiene, and catalyzed FloodLean's **Track 1 decoupling rule** so routine engineering and performance PRs are never slowed down by Lean or paper gates.

---

## 5. Dual Licensing & Reuse

- **Code, Scripts, Lean Proofs & Agent Skills:** Licensed under the **MIT License** ([`LICENSE`](LICENSE)).
- **Methodology, Guides & Documentation:** Licensed under **Creative Commons Attribution 4.0 International (CC-BY-4.0)** ([`LICENSE-DOCS`](LICENSE-DOCS)).
- **Pre-Submission Manuscripts (`papers/`):** Drafts remain explicitly marked **"Pre-Submission Draft — Co-Author Consent Required"** until all named human co-authors approve publication or preprint posting.
