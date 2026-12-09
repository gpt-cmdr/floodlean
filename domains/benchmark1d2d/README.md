# FloodLean Domain: `domains/benchmark1d2d` (`FloodLeanBenchmark1d2d`)

**Status:** Active pilot. One case formalized (`A1F-020`). This is the verified-reference sidecar for Scott Jeffers's [Benchmark1D2D](https://github.com/scott-jeffers/benchmark1d2d) open V&V suite.

## Mission

Give each Benchmark1D2D verification case a machine-checked statement of what its exact reference solution actually satisfies. A solver's evidence profile can then point at an `L1 Model-Proved` reference rather than a formula typed into a script. This is ASME V&V 20-2009 (R2021) code-verification evidence about the *reference*, not a score, ranking or certification of any solver.

## Formalized cases

| Case | Theorems | Claim ladder | What is proved |
| :--- | :---: | :--- | :--- |
| **`A1F-020` Bélanger hydraulic jump** ([case](https://github.com/scott-jeffers/benchmark1d2d/tree/main/test_catalog/track_a/1d_free_surface/A1F-020_hydraulic_jump_belanger), [`references/belanger.py`](https://github.com/scott-jeffers/benchmark1d2d/blob/main/references/belanger.py)) | **9** | **`L1` Model-Proved** | For any `g > 0`, `h1 > 0`, `Fr1 > 1`, with `h2 = h1 (sqrt(1 + 8 Fr1²) − 1)/2` and `q = Fr1 sqrt(g h1) h1`: (B1) the upstream Froude number is `Fr1`; (B2) `h1 < h2`; (B3) momentum `q²/h + g h²/2` is equal at `h1` and `h2`; (B4) head loss `E1 − E2 = (h2 − h1)³ / (4 h1 h2)`; (B5) the jump dissipates energy; (B6) the downstream flow is subcritical; (B7) `h1` and `h2` are the only positive depths with that momentum. Also (B8) `h2 > h1` iff `Fr1 > 1`, and (B9) the case's numbers: `3.0707 < h2/h1 < 3.0708` and `0.61414 < h2 < 0.61415` m. |

Planned next: `A1F-010` Ritter dry-bed dam break (the rarefaction satisfies the shallow-water equations exactly, and the front moves at `2 sqrt(g h0)`), then `A1F-011` Stoker.

### Found while formalizing

The `A1F-020` case README states `h2/h1 = 3.05`. The ratio is `(sqrt 51 − 1)/2 = 3.0707…`, which `references/belanger.py`, `SETUP.md` (0.6141 m) and the manifest all use correctly, so only the README text is affected. B9 pins the correct value.

## Package layout

- `FloodLeanBenchmark1d2d/Spec/A1F020_Belanger.lean`: definitions only (frozen).
- `Challenge/A1F020_Belanger.lean` and `Challenge.lean`: frozen statements.
- `FloodLeanBenchmark1d2d/Proof/A1F020_Belanger.lean`: proofs, with zero `sorry`. Every identity is reduced to `s = sqrt(1 + 8 Fr1²)`.
- `FloodLeanBenchmark1d2d/Witness/A1F020_Belanger.lean`: non-vacuity witness. The A1F-020 parameters themselves satisfy the hypothesis bundle.
- `falsify/belanger_fraction.py`: the Stage 1 exact-rational falsifier. It checks every statement on 20,000 random exact cases, and checks that two false statements are rejected.
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt`: the frozen manifest.
- `ci/`: gate logs, including a negative test in which a weakened frozen bound is rejected by `lake comparator`.

## Verification record

- `gate/gate.sh --domain domains/benchmark1d2d` (`GATE_SH_VERSION=2`, `GATE_PARANOID=1`) passed all 7 steps. It ran with `GATE_UNSANDBOXED=1`, because bubblewrap was not available where it was authored, so it is a local development pass, not a Tier A or Tier B receipt. `FORMAL_TREE_SHA256` is in the log. Every kernel in the paranoid set accepted the solution.
- Still owed before this counts as frozen at Stage 2: an independent blind back-translation audit by a reviewer or model family different from the author. Then a Tier A run of `verify-domain.yml`.

## What Lean Does NOT Prove (`domains/benchmark1d2d`)

| Aspect | Covered by `L1`? | Scope note |
| :--- | :---: | :--- |
| **Any solver's answer** | No | These are statements about the analytic reference. Solver results are scored by Benchmark1D2D itself. |
| **Jump position, drift or smearing** | No | On a frictionless horizontal bed the jump position is neutral. The theorems fix the conjugate states, not where a scheme places the jump. |
| **IEEE-754 floating point** | No | Exact real arithmetic. `references/belanger.py` evaluates the same formulas in double precision. |
| **Friction, slope, non-rectangular sections, air entrainment** | No | Horizontal, frictionless, rectangular channel per unit width only. |
| **Physical validation or regulatory acceptance** | No | Code-verification evidence only (ASME V&V 20-2009 (R2021) / NASA-STD-7009B). |

## Verification commands

```bash
python -I domains/benchmark1d2d/falsify/belanger_fraction.py      # Stage 1 falsifier
bash gate/runners/local_bwrap.sh --domain domains/benchmark1d2d    # Tier B, needs bubblewrap
bash gate/runners/docker.sh --domain domains/benchmark1d2d         # Docker
# Tier A: run .github/workflows/verify-domain.yml with domain=benchmark1d2d
```

## Credits

Case, reference implementation and scoring: Benchmark1D2D (Scott Jeffers). Formalization: Claude (Anthropic) on behalf of Scott Jeffers. Citations: Bélanger (1828); Chanson (2009), *J. Hydraul. Eng.* 135(3), 159–163, doi:10.1061/(ASCE)0733-9429(2009)135:3(159).
