# FloodProofs Registry Schema Reference (Schema 1)

Authoritative for every file under `registry/` and every `reviews/<item-id>/round-N/ledger.json`.
Enforced by [`scripts/validate_registry.py`](../scripts/validate_registry.py); logic in
[`scripts/registry_lib.py`](../scripts/registry_lib.py). Pipeline design:
[`docs/PIPELINE_DECISION_MATRIX.md`](../docs/PIPELINE_DECISION_MATRIX.md).

## Core Invariants

1. **Agents assert; the builder derives.** Item and event files never carry `status`, `lean_status`,
   `review`, `review_state`, `provenance`, `kernel_verified`, `derived`, `state`, `verdict`,
   `applied`, or `doi_verified`. The validator rejects them.
2. Unknown keys are rejected. JSON is UTF-8, no duplicate keys, no `NaN`.
3. File name and folder must match the `id` inside the file.
4. Paths are repo-relative POSIX paths (`/`). No drive letters, leading `/`, `..`, or `.git`.
5. No secrets, private keys, credential file names, or private IP addresses (RFC 1918 and `100.64/10`).
6. Timestamps are UTC: `YYYY-MM-DDTHH:MM:SSZ`.

## Layout

```text
registry/
  items/<item-id>.json                        identity record, edited rarely
  events/<item-id>/<utc>-<agent>-<8hex>.json  append-only, written by scripts/submit.py
  certificates/<utc>-<sha8>.json (+ .log)     gate verification receipts, written by scripts/gate_certificate.py
  citations/<bibkey>.json                     DOI/arXiv cache, written by scripts/verify_citations.py
  evidence/<item-id>/<run-id>.json            empirical run records
  novelty/<item-id>.json                      prior-art search records
reviews/<item-id>/round-N/ledger.json         adversarial review findings
```

## Item

`item-id` = `<kind>-<slug>`, matching `^(thm|find|fix|track|paper|infra)-[a-z0-9-]{3,60}$`.

| Key | Required | Meaning |
| :--- | :---: | :--- |
| `schema` | yes | `1` |
| `id`, `kind` | yes | `kind` equals the `id` prefix |
| `title` | yes | Single line, <= 160 chars |
| `summary` | yes | <= 600 chars |
| `owner` | yes | Responsible lane or maintainer (`unassigned` allowed) |
| `created` | yes | `YYYY-MM-DD` |
| `visibility` | yes | `internal`, `collaborator`, or `public` |
| `uses` | no | Acyclic dependency list of item IDs |
| `lean` | no | `{"domain"?: "domains/<name>", "claim_level"?: "L1\|L2\|L3\|L4", "module": "...", "declarations": ["..."], "extra_modules"?: ["..."]}` |
| `novelty` | no | `{"class": "applied\|formalization\|refinement\|candidate-novel", "record": path or null}` |
| `evidence` | no | Up to 32 existing repo-relative paths |
| `code` | no | External code pointers: `[{"repo", "path", "line"?, "commit"?}]` |
| `external_refs` | no | Canonical GitHub PR/issue/discussion/commit links (identity only, never mutable state) |
| `paper` | no | Paper items only: `{"venue", "format"?, "manuscript"?}` |
| `caveat` | no | Explicit scope limits (`"What Lean Does NOT Prove"`), <= 400 chars |

## Derived Values (Never Stored)

| Value | Domain | Source |
| :--- | :--- | :--- |
| `status` | `idea, grounded, evidenced, drafted, in-review, revising, accepted, published, blocked, refuted, dropped` | Events folded in `(ts, event_id)` order, then latest review ledger |
| `lean_status` | `none, planned, stated, spec-audited, leaf-proved, gate-passed-unsandboxed, kernel-verified, stale` | Verification receipts matched against each domain's isolated `FORMAL_TREE_SHA256` |
| `review.state` | `none, pending, reject, conditions, pass, stale` | Latest review ledger, packet, and hashed inputs |
| `provenance` | `derived, asserted` | `derived` from checked artifacts; `asserted` from hand-entered events |

## Per-Domain Verification Receipts (`gate_certificate.py`)

Each Lean domain (`domains/<name>`) hashes **only** its own tree (excluding `.lake/`, `build/`,
`__pycache__/`, `*.olean`, `*.ilean`, `*.c`, `*.pyc`, `*.log`, `*.out`, with CRLF normalized to LF).
Changes to `gate/`, `gate/runners/`, or another domain never invalidate a domain's `FORMAL_TREE_SHA256`.

An item derives `lean_status = "kernel-verified"` only when a verification receipt for its domain's
current `FORMAL_TREE_SHA256`:
- lists all of the item's `lean.declarations` (all present on the comparator's `Exporting #[...] from Solution` line),
- passed all 7 `GATE_SH_VERSION=3` (or legacy `2`) steps in order,
- ran inside `bubblewrap` from a clean `source=git-archive` commit (`dirty: false`),
- logged `Lean paranoid kernel accepts` after step `7/7` (`paranoid_source: "log"`), and
- has no newer failing receipt on the same domain hash.
