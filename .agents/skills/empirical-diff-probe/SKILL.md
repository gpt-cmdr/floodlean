---
name: empirical-diff-probe
description: Execute L2 failing-first real-engine probes, enforce build-timestamp hygiene, run matched-tolerance same-host benchmarks, GPU/memory sanitizer and PTX audits when applicable, SHA-256 raw log manifests, and zero-cherry-picking regression disclosure.
---

# Empirical Differential Probe (`L2` Real-Engine Verification & Benchmark Hygiene)

Use this skill for **Track 1**, **Track 2**, and **Track 3** whenever making empirical claims about a compiled solver, kernel, or numerical library. A Lean proof (`L1`) never proves that the compiled C/C++/Rust/Fortran binary implements the same formula — `L2` empirical probing closes that gap.

## 1. Failing-First Real-Engine Probe

1. **Reproduce on unmodified upstream FIRST:** Build the unmodified upstream base commit and run the minimal probe; capture the exact failing output or numerical discrepancy before applying any patch.
2. **Cover ALL active code paths:** If a repository maintains parallel implementations (e.g., legacy C engine **and** v6 C++ engine, or CPU **and** GPU/WASM backends), probe and patch **every** active path and verify differential parity across them.
3. **Dense oracle & finite-difference checks:** For rating curves, hydraulic geometry, or flux kernels, sweep dense parameter grids across interior points, exact transition knots, and one-sided limits (`±1e-9`, `±1e-12`) to verify continuity, monotonicity, and finite-difference derivative agreement against the Lean specification.

## 2. Build-Timestamp-After-Source-Edit Hygiene

Never benchmark or test a stale binary! Always verify and record:

1. Source file modification timestamp and `git rev-parse HEAD` (plus `git status --short`).
2. Clean rebuild command, compiler version, exact optimization flags (e.g., `-O3`, `--release`, `-DNDEBUG`), and binary `mtime` strictly newer than the last source edit.
3. Exact binary SHA-256 hash alongside the test output.

## 3. Matched-Tolerance, Same-Host Benchmarking

When reporting performance or accuracy comparisons:

- **Same hardware & OS:** Run baseline and patched binaries back-to-back on the same host, same CPU/GPU affinity, same thread count, and same compiler toolchain.
- **Matched convergence tolerances & stopping criteria:** Never compare a loose-tolerance patched run against a tight-tolerance baseline (or vice versa). Report both wall time **and** numerical error / mass-balance residual together.
- **Warmup & variance:** Report median, IQR/min/max, and sample size `N` (never a single cherry-picked best run).

## 4. Memory, Undefined-Behavior & GPU/PTX Audits (When Applicable)

- **CPU C/C++/Fortran:** Compile and run the probe suite under `AddressSanitizer` + `UndefinedBehaviorSanitizer` (`-fsanitize=address,undefined -fno-omit-frame-pointer`) and zero-warning builds on touched files.
- **CUDA / GPU kernels:** Run all four Compute Sanitizer tools (`memcheck`, `racecheck`, `initcheck`, `synccheck`) plus PTX/SASS inspection (`cuobjdump --dump-ptx` / `--dump-sass`) to verify no unintended register spills, fused-multiply-add divergence, or out-of-bounds shared-memory accesses.

## 5. SHA-256 Raw Log Manifests & Zero Cherry-Picking

1. **Preserve raw stdout/stderr logs** from every probe and benchmark run in an artifacts directory and write a deterministic `SHA256SUMS.txt` over all raw logs.
2. **Never suppress unfavorable runs:** Maintain a complete regression ledger (`ledger.json` or markdown results table) recording *every* synthetic and real-world test case attempted — including regressions, edge-case neutral results, and baseline shifts.
3. **Never hardcode local paths or internal hostnames** inside reproducer scripts, manifests, or logs. Run `python scripts/leak_scan.py` after generating artifacts.
