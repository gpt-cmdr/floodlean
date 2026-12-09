# FloodLean Domain: `domains/benchmark1d2d` (Pilot Track)

**Status:** Active pilot track (Stage 0–2) — verified reference sidecar for Scott Jeffers's [`Benchmark1D2D`](https://github.com/Benchmark1D2D) hydraulic benchmark suite.

## Mission

Provide machine-checked analytical reference identities (`L1 Model-Proved`) and deterministic evidence profiles (`L2 Oracle-Tested`) alongside `Benchmark1D2D` open benchmark cases — explicitly framed as ASME V&V 20-2009 (R2021) Code Verification evidence rather than solver "leaderboards".

## Initial Targets

- **`A1F-020` (Bélanger + Ritter):** Exact analytical hydraulic-jump sequent depth (Bélanger momentum relation) and frictionless dry-bed dam-break wave profile (Ritter solution) with non-vacuity witnesses and differential oracle checks.
- **Adversarial Stress Benchmarks:** Controlled boundary/transition stress suites paired with open solver evidence profiles.

## What Lean Does NOT Prove

As with every FloodLean domain, `L1` proofs cover exact real-arithmetic analytical relations only — not floating-point discretization error, mesh convergence, physical validation, or regulatory approval.
