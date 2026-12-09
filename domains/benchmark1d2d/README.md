# FloodLean Domain: `domains/benchmark1d2d` (`FloodLeanBenchmark1d2d`)

**Status:** Active pilot. Nine cases formalized: `A1F-020`, `A1F-010`, `A1F-011`, the SWASHES bump set `A1F-040` to `A1F-043`, the first 2D case, `A2A-001`, and the first case with friction, `A1F-001`. This is the verified-reference sidecar for Scott Jeffers's [Benchmark1D2D](https://github.com/scott-jeffers/benchmark1d2d) open V&V suite.

## Mission

Give each Benchmark1D2D verification case a machine-checked statement of what its exact reference solution actually satisfies. A solver's evidence profile can then point at an `L1 Model-Proved` reference rather than a formula typed into a script. This is ASME V&V 20-2009 (R2021) code-verification evidence about the *reference*, not a score, ranking or certification of any solver.

## Formalized cases

| Case | Theorems | Claim ladder | What is proved |
| :--- | :---: | :--- | :--- |
| **`A1F-020` Bélanger hydraulic jump** ([case](https://github.com/scott-jeffers/benchmark1d2d/tree/master/test_catalog/track_a/1d_free_surface/A1F-020_hydraulic_jump_belanger), [`references/belanger.py`](https://github.com/scott-jeffers/benchmark1d2d/blob/master/references/belanger.py)) | **9** | **`L1` Model-Proved** | For any `g > 0`, `h1 > 0`, `Fr1 > 1`, with `h2 = h1 (sqrt(1 + 8 Fr1²) − 1)/2` and `q = Fr1 sqrt(g h1) h1`: (B1) the upstream Froude number is `Fr1`; (B2) `h1 < h2`; (B3) momentum `q²/h + g h²/2` is equal at `h1` and `h2`; (B4) head loss `E1 − E2 = (h2 − h1)³ / (4 h1 h2)`; (B5) the jump dissipates energy; (B6) the downstream flow is subcritical; (B7) `h1` and `h2` are the only positive depths with that momentum. Also (B8) `h2 > h1` iff `Fr1 > 1`, and (B9) the case's numbers: `3.0707 < h2/h1 < 3.0708` and `0.61414 < h2 < 0.61415` m. |
| **`A1F-010` Ritter dry-bed dam break** ([case](https://github.com/scott-jeffers/benchmark1d2d/tree/master/test_catalog/track_a/1d_free_surface/A1F-010_ritter_dry_bed_dambreak), [`references/ritter.py`](https://github.com/scott-jeffers/benchmark1d2d/blob/master/references/ritter.py)) | **9** | **`L1` Model-Proved** | For any `g > 0`, `h0 > 0`, `t > 0`, with `c0 = sqrt(g h0)` and the fan `h = (2 c0 − (x − x0)/t)² / (9 g)`, `u = (2/3)((x − x0)/t + c0)`: (R1) mass `h_t + (h u)_x = 0` and (R2) momentum `(h u)_t + (h u² + g h²/2)_x = 0` hold exactly; (R3) the piecewise Ritter solution equals the fan on `[x0 − c0 t, x0 + 2 c0 t]`; (R4) the fan meets the still water (`h = h0`, `u = 0`) at the tail; (R5) at the front `h = 0` and `u = 2 c0`; (R6) Riemann invariant `u + 2 sqrt(g h) = 2 c0`; (R7) the water beyond `x` is `t (2 c0 − ξ)³ / (27 g)`; (R8) the case's gating volume front: the downstream volume is `8 t c0³ / (27 g)`, and the fraction `a³` lies beyond `x0 + 2 c0 t (1 − a)`; (R9) the case's numbers at 60 s: front 1375.85–1375.86 m, 5 % volume front 1237.38–1237.39 m. |
| **`A1F-011` Stoker wet-bed dam break** ([case](https://github.com/scott-jeffers/benchmark1d2d/tree/master/test_catalog/track_a/1d_free_surface/A1F-011_stoker_wet_bed_dambreak), [`references/stoker.py`](https://github.com/scott-jeffers/benchmark1d2d/blob/master/references/stoker.py)) | **6** | **`L1` Model-Proved** | For any `g > 0`, `hl > hr > 0`, with the shock velocity `u = (h − hr) sqrt(g (h + hr)/(2 h hr))` and shock speed `S = h u/(h − hr)`, for every depth `h > hr`: (K1) the Rankine–Hugoniot mass and momentum conditions hold; (K2) the Lax entropy condition `sqrt(g hr) < S < u + sqrt(g h)` holds. (K3) The star residual that `stoker.py` hands to `brentq` is strictly decreasing on `[hr, hl]`; (K4) it has exactly one root in `(hr, hl)`, so the bracket always contains the solution and only it. (K5) The rarefaction meets the star state continuously. (K6) For the case, `0.3961 < h* < 0.3962` m (`stoker.py`: 0.39617). |
| **`A1F-040`–`A1F-043` SWASHES bump** ([cases](https://github.com/scott-jeffers/benchmark1d2d/tree/master/test_catalog/track_a/1d_free_surface), [`references/swashes.py`](https://github.com/scott-jeffers/benchmark1d2d/blob/master/references/swashes.py)) | **10** | **`L1` Model-Proved** | For any `g, q > 0`, with the Bernoulli head `E(h) = q²/(2 g h²) + h`: (W1) the critical depth `hc³ = q²/g` exists and is unique; (W2) `E ≥ 3 hc / 2`, with equality only at `hc`; (W3, W4) `E` falls on `(0, hc]` and rises on `[hc, ∞)`; (W5) a head above the minimum has exactly one subcritical and one supercritical depth, so each `brentq` bracket in `swashes.py` holds one root; (W6) no depth exists below the minimum. For the cases: (W7) A1F-040 stays subcritical over the whole bump; (W8) its crest depth is in (1.707, 1.708) m; (W9) A1F-041 is critical exactly at the crest; (W10) A1F-043's bump stands out of the water exactly on `(10 − √2, 10 + √2)`. A1F-042's shock position is a numerical root and is not bounded here; its jump conditions are the Bélanger momentum identity B3. |
| **`A2A-001` Thacker parabolic bowl** ([case](https://github.com/scott-jeffers/benchmark1d2d/tree/master/test_catalog/track_a/2d_analytical/A2A-001_thacker_parabolic_bowl), [`references/thacker.py`](https://github.com/scott-jeffers/benchmark1d2d/blob/master/references/thacker.py)) | **8** | **`L1` Model-Proved** | For any `h0, L, eta, g > 0`, the case v2.0.0 solution in the 2D shallow-water equations satisfies, at every `t, x, y`: (H1) mass; (H2) x-momentum with the bed source `−g h ∂zb/∂x`; (H3) y-momentum. Further, (H4) the water is wet exactly inside the circle of radius `L` centred at `(eta cos ωt, 0)`, and (H5) the depth and velocity repeat after `2π/ω`. On the case's v1 reference: (H6) it satisfies momentum, but (H7) it breaks mass conservation at a specific point. Together these prove the case README's account of why v1 was replaced. (H8) The case's `ω` lies in (1.4007, 1.4008) rad/s. |

Planned next: `A1F-001` MacDonald backwater, then the pipe cases (`A1P-001`, `A1P-020`).

### Found while formalizing

- `A1F-040` README said "the surface dips to 1.71 m over the crest". 1.71 m is the **depth** there; the surface is 1.91 m. W8 pins the depth. Fix: scott-jeffers/benchmark1d2d#18.

The `A1F-020` case README states `h2/h1 = 3.05`. The ratio is `(sqrt 51 − 1)/2 = 3.0707…`, which `references/belanger.py`, `SETUP.md` (0.6141 m) and the manifest all use correctly, so only the README text is affected. B9 pins the correct value.

## Package layout

- `FloodLeanBenchmark1d2d/Spec/*.lean`: definitions only (frozen).
- `Challenge/*.lean` and `Challenge.lean`: frozen statements.
- `FloodLeanBenchmark1d2d/Proof/`: proofs, with zero `sorry`. Bélanger identities are reduced to `s = sqrt(1 + 8 Fr1²)`. Ritter derivatives are built as `HasDerivAt` facts, and the integrals use the antiderivative `−t (2 c0 − ξ)³ / (27 g)`. The Stoker star depth uses the intermediate value theorem and strict monotonicity, so it is a proof about the root itself and does not rely on `brentq`.
- `FloodLeanBenchmark1d2d/Witness/`: non-vacuity witnesses. Each case's own parameters satisfy its hypothesis bundle.
- `falsify/belanger_fraction.py`: the Stage 1 exact-rational falsifier for A1F-020. It checks every statement on 20,000 random exact cases, and checks that two false statements are rejected.
- `falsify/ritter_fraction.py`: the Stage 1 exact-rational falsifier for A1F-010, with 2,000 exact cases. PDE residuals are checked by exact central differences that must shrink like `d²`; volumes use Simpson's rule, which is exact for the quadratic depth. A momentum equation with the pressure term removed must be, and is, rejected.
- `falsify/thacker_decimal.py`: the Stage 1 falsifier for A2A-001. It runs 300 random bowls at 60-digit precision, with sin and cos from Taylor series and central differences (step 1e-15). It checks mass, both momentum equations with the bed source, the shoreline circle and the period, and confirms that v1 satisfies momentum but not mass.
- `falsify/swashes_fraction.py`: the Stage 1 falsifier for A1F-040..043. It runs 20,000 exact-rational checks of the minimum-head identity, both monotone branches and both brackets, and rejects a wrong minimum. The case numbers are checked at 50 digits.
- `falsify/stoker_fraction.py`: the Stage 1 falsifier for A1F-011. It runs 3,000 exact-rational shock-condition and Lax checks, and rejects a no-pressure momentum condition. Another 300 cases at 60-digit precision check the residual's sign and monotonicity and the rarefaction–star join, plus the A1F-011 bracket.
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt`: the frozen manifest.
- `ci/`: gate logs, including a negative test in which a weakened frozen bound is rejected by `lake comparator`.
| **`A1F-001` MacDonald M1 backwater** ([case](https://github.com/scott-jeffers/benchmark1d2d/tree/master/test_catalog/track_a/1d_free_surface/A1F-001_macdonald_m1_backwater), [`references/macdonald.py`](https://github.com/scott-jeffers/benchmark1d2d/blob/master/references/macdonald.py)) | **6** | **`L1` Model-Proved** | For any `g, L, B, href, amp > 0`, `k, n ≥ 0` and any `Q`, with the depth `h = href (1 + amp exp(−k (x/L − 1/2)²))`, wide-channel Manning friction `Sf = n² Q² / (B² h^(10/3))` and the bed `zb` defined as the exact integral of the manufactured slope `−(1 − Fr²) h' − Sf`: (M1) steady momentum `d/dx (Q²/(B h) + g B h²/2) = −g B h (zb' + Sf)` holds exactly at every `x`; (M2) equivalently `(1 − Fr²) h' = S0 − Sf`; (M3) `href < h ≤ (1 + amp) href`; (M4) with `Q ≠ 0`, any other friction coefficient `n' ≥ 0` breaks the equation at every `x`, which proves the case README's warning that a mismatched `n` voids exactness. For the case: (M5) `href³ = 4/g` and `Fr² < 1/100` everywhere, so the flow is subcritical; (M6) the downstream depth `h(1000)` is in (0.7483235, 0.7483236) m, so it rounds to the 0.748324 m of `inputs/params.json`. |

## Verification record

- `gate/gate.sh --domain domains/benchmark1d2d` (`GATE_SH_VERSION=2`, `GATE_PARANOID=1`) passed all 7 steps. It ran with `GATE_UNSANDBOXED=1`, because bubblewrap was not available where it was authored, so it is a local development pass, not a Tier A or Tier B receipt. `FORMAL_TREE_SHA256` is in the log. Every kernel in the paranoid set accepted the solution.
- Still owed before this counts as frozen at Stage 2: an independent blind back-translation audit by a reviewer or model family different from the author. Then a Tier A run of `verify-domain.yml`.

## What Lean Does NOT Prove (`domains/benchmark1d2d`)

| Aspect | Covered by `L1`? | Scope note |
| :--- | :---: | :--- |
| **Any solver's answer** | No | These are statements about the analytic reference. Solver results are scored by Benchmark1D2D itself. |
| **Jump position, drift or smearing** | No | On a frictionless horizontal bed the jump position is neutral. The theorems fix the conjugate states, not where a scheme places the jump. |
| **Ritter: weak solution and uniqueness** | No | R1–R2 are pointwise PDE identities inside the fan. That the piecewise solution is the entropy solution of the Riemann problem, and that it is unique, is not proved. Nor is the global mass balance across the kinks at the tail and front, beyond R7–R8. |
| **Stoker: the full wave pattern** | No | K1–K5 fix each piece and each junction. That rarefaction, star state and shock together form the unique entropy solution of the Riemann problem is the classical result, and it is not proved here. K6 bounds `h*` but not `u*` or `S` numerically. |
| **Thacker: the dry region and volume** | No | H1–H3 hold for the wet formula `zs − zb` everywhere. The case's `max(0, ·)` cut-off, the shoreline as a moving boundary of a weak solution, and constant total volume are not proved (H4 locates the shoreline). |
| **MacDonald: the trapezoid bed** | No | The theorems use the exact integral for `zb`. `references/macdonald.py` integrates the same slope by the trapezoid rule, so its bed differs from the exact one by a discretization error that is not bounded here. |
| **Ritter: wet/dry thresholds** | No | The front is the exact `h = 0` point. How a solver detects it (depth thresholds, the case's 5 % volume rule) is the case's scoring, not a theorem. |
| **IEEE-754 floating point** | No | Exact real arithmetic. `references/belanger.py` evaluates the same formulas in double precision. |
| **Friction, slope, non-rectangular sections, air entrainment** | No | Horizontal, frictionless, rectangular channel per unit width only, except A1F-001, which has a sloping manufactured bed and wide-channel Manning friction (hydraulic radius = depth). |
| **Physical validation or regulatory acceptance** | No | Code-verification evidence only (ASME V&V 20-2009 (R2021) / NASA-STD-7009B). |

## Verification commands

```bash
python -I domains/benchmark1d2d/falsify/belanger_fraction.py      # Stage 1 falsifier, A1F-020
python -I domains/benchmark1d2d/falsify/ritter_fraction.py        # Stage 1 falsifier, A1F-010
python -I domains/benchmark1d2d/falsify/stoker_fraction.py        # Stage 1 falsifier, A1F-011
python -I domains/benchmark1d2d/falsify/swashes_fraction.py       # Stage 1 falsifier, A1F-040..043
python -I domains/benchmark1d2d/falsify/thacker_decimal.py        # Stage 1 falsifier, A2A-001
python -I domains/benchmark1d2d/falsify/macdonald_fraction.py     # Stage 1 falsifier, A1F-001
bash gate/runners/local_bwrap.sh --domain domains/benchmark1d2d    # Tier B, needs bubblewrap
bash gate/runners/docker.sh --domain domains/benchmark1d2d         # Docker
# Tier A: run .github/workflows/verify-domain.yml with domain=benchmark1d2d
```

## Credits

Case, reference implementation and scoring: Benchmark1D2D (Scott Jeffers). Formalization: Claude (Anthropic) on behalf of Scott Jeffers. Citations: Bélanger (1828); Chanson (2009), *J. Hydraul. Eng.* 135(3), 159–163, doi:10.1061/(ASCE)0733-9429(2009)135:3(159); Ritter (1892), *Zeitschrift des Vereines Deutscher Ingenieure* 36(33), 947–954; Stoker (1957), *Water Waves*, Interscience; Delestre et al. (2013), SWASHES, *Int. J. Numer. Meth. Fluids* 72(3), 269–300, doi:10.1002/fld.3741; Thacker (1981), *J. Fluid Mech.* 107, 499–508, doi:10.1017/S0022112081001882; MacDonald, Baines, Nichols and Samuels (1997), *J. Hydraul. Eng.* 123(11), 1041–1045, doi:10.1061/(ASCE)0733-9429(1997)123:11(1041).
