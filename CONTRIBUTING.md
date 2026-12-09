# Contributing to FloodLean

Thank you for contributing to **FloodLean**! We welcome hydraulicians, hydrologists, numerical analysts, solver maintainers, and formal-methods engineers.

---

## 1. License & DCO (Zero CLA Required)

- **License:** MIT ([`LICENSE`](LICENSE)).
- **Developer Certificate of Origin (DCO):** Every commit MUST include a `Signed-off-by:` line (`git commit -s`), certifying that you have the right to submit the contribution under the MIT license.
- **No CLA:** FloodLean requires no Contributor License Agreement.
- CI automatically enforces DCO sign-off on every pull request.

---

## 2. Human vs. Agent Commit Identity Policy

To preserve clear provenance and peer-review integrity:

- **Separate identities:** Human maintainers and AI coding assistants MUST use distinct git author/committer identities.
- **Human sign-off:** Final releases, permanent Zenodo archival tags, and formal `owner-decision` approvals MUST be signed by a human maintainer using a GPG-signed git tag with a personal key that automated agents cannot access.
- **AI disclosure:** Any PR or manuscript drafted or verified with AI assistance must include a concise AI-use disclosure naming the tool/workflow role.

---

## 3. Public Terminology & Scope Discipline

FloodLean follows **ASME V&V 20-2009 (R2021)** Code Verification and **NASA-STD-7009B** Verification framing:

- Use **`KERNEL-VERIFIED (EXACT ARITHMETIC)`** together with the **`L1–L4` Claim Ladder** (`L1 Model-Proved`, `L2 Oracle-Tested`, `L3 Trace-Replayed`, `L4 Float-Verified`).
- Never claim regulatory approval, PE sealing, physical validation, or broad solver guarantees beyond the exact mechanized hypotheses.
- Every theorem PR and manuscript MUST include an explicit **"What Lean Does NOT Prove"** table:

| Aspect | Covered by `L1` Lean Proof? | Required Companion Evidence |
| :--- | :---: | :--- |
| IEEE-754 floating-point rounding / cancellation | No | `L2` compiled-engine tests or `L4` machine-checked float bounds |
| Cut-off tolerances & floor clamps (`FUDGE`, `MinRouteStep`, etc.) | No (outside modeled branch) | Explicit `caveat` + boundary unit tests |
| Unmodeled engine branches & nonlinear outer loops | No | Stage 2 Blind Back-Translation diff against engine source |
| Convergence on real-world drainage / river networks | No | Stage 4 empirical `ledger.json` (including negative results) |
| Physical validation or regulatory acceptance | No | Out of scope for mathematical Code Verification |

---

## 4. Stage 0–7 Contribution Workflow

All contributions follow [`docs/PIPELINE_DECISION_MATRIX.md`](docs/PIPELINE_DECISION_MATRIX.md):

1. **Stage 0–1 (Discovery & Falsification):** Provide a minimal reproducer or exact-rational falsifier before writing Lean proofs.
2. **Stage 2 (Spec Freeze):** Author `Spec/`, `Challenge/`, and mandatory `Witness/` non-vacuity proofs. Obtain an independent Blind Back-Translation Audit from a reviewer/model family different from the spec author.
3. **Stage 3 (Proof — `L1`):** Prove every frozen theorem in `Proof/` with zero `sorry`, zero banned constructs, standard 3 axioms (`propext`, `Quot.sound`, `Classical.choice`), and pass `GATE_PARANOID=1 bash gate/gate.sh --domain domains/<name>`.
4. **Stage 4 (Engine Parity — `L2`/`L3`):** Test against the compiled upstream engine across all active code paths, record all runs (including unfavorable rows) in `ledger.json`, and run adversarial review on every touched file.
5. **Stage 5–7 (Claims, Attestation & Submission):** Keep `python scripts/validate_registry.py --strict-docs`, `python scripts/leak_scan.py`, and `python -m pytest tests/test_pipeline.py` green. Public releases require a **Tier A** GitHub Actions run (`verify-domain.yml`) with SLSA provenance attestation.

---

## 5. Adding a New Domain Pack Without Breaking Other Domains

FloodLean isolates every solver domain under `domains/<name>/` so that modifying or freezing one domain **never** alters another domain's `FORMAL_TREE_SHA256`:

1. Create `domains/<name>/` with its own:
   - `lean-toolchain` (pinned to `leanprover/lean4:v4.36.0`)
   - `lakefile.toml` and `lake-manifest.json` (library name e.g. `FloodLean<Name>`)
   - `FloodLean<Name>/Spec/*.lean` (definitions only — frozen)
   - `Challenge/*.lean` + `Challenge.lean` (theorem signatures with `sorry` — frozen)
   - `FloodLean<Name>/Proof/*.lean` + `FloodLean<Name>/Witness/*.lean` + `Solution.lean`
   - `comparator.json` (exact frozen theorem list + permitted axioms)
   - `spec/headline.txt` (theorem, hypothesis bundle, non-vacuity witness triples)
   - `spec/SHA256SUMS.txt` (LF-normalized SHA-256 sums of every frozen file)
   - `README.md` (claim ladder + *"What Lean Does NOT Prove"* table)
2. Never place domain files under `gate/` or share mutable code across domain directories. `gate/gate.sh --domain domains/<name>` hashes **only** `domains/<name>/` (excluding `.lake/`, `build/`, and logs).
3. Register the domain's theorem items under `registry/items/thm-<name>-<slug>.json` with `"lean": {"domain": "domains/<name>", "module": "...", "declarations": [...]}`.
4. Run locally and via CI:
   ```bash
   python scripts/validate_registry.py --strict-docs
   python scripts/leak_scan.py
   python -m pytest tests/test_pipeline.py -v
   bash gate/runners/docker.sh --domain domains/<name>
   ```

---

## 6. Local Site Profiles (Layer 2)

Never commit internal hostnames, private IP addresses (RFC 1918 or `100.64/10`), local drive paths, credentials, or private account identifiers. Keep all site-specific compute/model preferences in a gitignored `.floodlean.site.toml` copied from [`.floodlean.site.toml.example`](.floodlean.site.toml.example).
