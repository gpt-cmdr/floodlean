# Attribution, Intellectual Lineage & Standards

FloodLean v2.0 is created and maintained by **William M. Katzenmeyer, P.E., C.F.M.** (`@gpt-cmdr`) and stands on decades of computational-engineering V&V standards, interactive theorem proving research, open-source hydrology/hydraulics stewardship, and multi-model AI verification methodology. This document records our intellectual lineage so external researchers and their agents can trace, audit, cite, and remix every component honestly.

---

## 1. Multi-Model Verification Paradigm

FloodLean is designed around **complementary multi-model mixtures** paired with **cross-family adversarial separation** and **deterministic machine verifiers**:

- **Google Gemini:** Default reference model family for high-throughput implementation, Lean 4 theorem proving, large C/C++/Rust/Python builds, differential probe harnesses, and systems integration.
- **Anthropic Claude:** Default reference model family for fresh-context adversarial refereeing, Stage 0 prior-art triage, literature synthesis, and clear scientific writing.
- **Deterministic Machine Arbiters (Non-LLM):** Lean `v4.36.0` multi-kernel checking (`leanchecker`, `nanoda`, `lean4lean`, `lake comparator --paranoid`) inside `bubblewrap` + GitHub Actions SLSA attestations, compiler/GPU sanitizers, compiled-engine differential tests, and live Crossref/DataCite/arXiv APIs.

**Operationalizing "a country of geniuses in a datacenter":** Drawing inspiration from Dario Amodei's essay *Machines of Loving Grace* ("a country of geniuses in a datacenter"), FloodLean adopts its own open-science reading of that idea: rather than treating a single LLM as an oracle, it splits labor across complementary model families (`Builder Family A != Referee Family B`) and grounds every claim in non-negotiable deterministic kernels. Contributors can swap providers freely in `.floodlean.site.toml` as long as family independence and machine-checked gates stay intact.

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
  - **Browne et al.** (*Proving LLM-Generated GPU Kernels Correct and Safe: Floating-Point Verification in Lean and VerCors*, `arXiv:2610.24548`) — Lean and VerCors floating-point kernel verification methodology informing trustworthy proof-pipeline design.

---

## 4. Acknowledgments and Open-Source Inspiration

Naming a person or project here acknowledges public work and inspiration; it does not imply their review, endorsement, or collaboration.

- **Caleb Buahin (`@cbuahin`, [`HydroCouple/openswmm.engine`](https://github.com/HydroCouple/openswmm.engine)):** Publicly confirmed the SWMM side-orifice crown-transition defect on [`USEPA/Stormwater-Management-Model#248`](https://github.com/USEPA/Stormwater-Management-Model/issues/248), proposed the `0.25*D` fade-out blend formula there, and submitted a detailed public review on [`HydroCouple/openswmm.engine#244`](https://github.com/HydroCouple/openswmm.engine/pull/244) highlighting legacy-C / v6-C++ parity and edge-case coverage, which directly informed FloodLean's `domains/swmm` proofs and `empirical-diff-probe` checklist.
- **Scott Jeffers (`@scott-jeffers`, [`scott-jeffers/benchmark1d2d`](https://github.com/scott-jeffers/benchmark1d2d)):** Publishes open 1D/2D hydraulic verification and validation benchmarks and structured evidence reporting that inspired FloodLean's `domains/benchmark1d2d/` pilot stub and explicit `L1`/`L2` evidence separation.
- **Bob Dickinson (`@dickinsonre`, [`dickinsonre/swmm5-xsect-lean`](https://github.com/dickinsonre/swmm5-xsect-lean)):** Published an independent Lean 4 formalization of EPA SWMM cross-section geometry; FloodLean cites this public repository in Stage 0 prior-art checks as concurrent open-source formalization work on SWMM hydraulics.
- **Qiusheng Wu (`@giswqs`, [`opengeos/terrio`](https://github.com/opengeos/terrio)):** Maintains open geospatial Rust/Python tooling (`terrio`, `wasm32`, and benchmark suites) whose lightweight engineering workflow inspired FloodLean's **Track 1 decoupling rule** so routine engineering and performance PRs are not burdened with Lean or paper gates.

---

## 5. Dual Licensing & Reuse

- **Code, Scripts, Lean Proofs & Agent Skills:** Licensed under the **MIT License** ([`LICENSE`](LICENSE)).
- **Methodology, Guides & Documentation:** Licensed under **Creative Commons Attribution 4.0 International (CC-BY-4.0)** ([`LICENSE-DOCS`](LICENSE-DOCS)).
- **Pre-Submission Manuscripts (`papers/`):** Drafts remain explicitly marked **"Pre-Submission Draft — Co-Author Consent Required"** until all named human co-authors approve publication or preprint posting.
