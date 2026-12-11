# FloodProofs Domain: `domains/sfincs` (Stub)

**Status:** Planned domain pack (Stage 0–1).

## Planned Scope

Standalone Lean `v4.36.0` package for SFINCS (Super-Fast INundation of CoastS) numerical structure and rating-curve verification:

- **`T14` Unified `RatingCertificate`:** Continuity, head-discharge monotonicity, and tailwater antitonicity across submergence transitions (including dike-breach and box-culvert discharge formulations).
- Isolated `lakefile.toml`, `comparator.json`, `spec/SHA256SUMS.txt`, and `FORMAL_TREE_SHA256` independent of all other FloodProofs domains.

## What Lean Does NOT Prove

Future `L1` proofs will cover exact real-arithmetic structure equations only — not floating-point rounding, storm-surge physical validation, or regulatory approval.
