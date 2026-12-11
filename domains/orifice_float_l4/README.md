# FloodLean Domain: `domains/orifice_float_l4` (`FloodLeanOrificeFloatL4`)

FloodLean's first native **`L4` (`Float-Verified`)** domain pack: a machine-checked IEEE-754 binary64 error bound for the **normalized** orifice-regime discharge of the EPA SWMM side orifice,

```text
Q_orif_fl x r  =  Float.sqrt (max 0 (x - max r 0.5))        -- Lean v4.36.0 native `Float`
Q_orif   x r  =  sqrt (max 0 (x - max r (1 / 2)))           -- exact reals, `domains/swmm` T12
```

Standalone Lean `v4.36.0` package with its own `lakefile.toml`, `comparator.json`, `spec/SHA256SUMS.txt` and `FORMAL_TREE_SHA256`. Status label: **`KERNEL-VERIFIED (EXACT ARITHMETIC)` for the statements below, read through the `L4` import** — a statement about Lean's logical model of `Float` on the normalized formula, not about a compiled C engine (see the scope table below).

## How the `L4` rung is reached

| Layer | What it is | Trust |
| :--- | :--- | :--- |
| Lean core `Float` / `Float.Model` (lean4 PR `#14079`) | Kernel-visible IEEE-754 binary64 `+ - * /`, `sqrt`, `fma`, `maximum`; `pow`, `exp`, `log` stay opaque | the Lean kernel |
| FloatLib (`lean-dojo/FloatLib`, MIT, pinned in `lakefile.toml`) | `ExecFloat.Binary.ofFloat` import, per-operation rounding laws, and the `roundoff mixed theorem` generator for native `Float` programs | proved with Lean's three standard axioms (FloatLib `TRUST.md`) |
| Project-local `Spec` (`FloodLeanOrificeFloatL4/Spec/OrificeFloatL4.lean`) | Frozen normalized orifice formula (`Q_orif_fl`), real reference (`Q_orif_ref`), and validity predicate (`OrificeFlValid`) | **trusted statement surface** (pinned in `spec/SHA256SUMS.txt`) |
| This pack | Restates the generated theorem over frozen `Spec/` names, adds the numeric budget, tight `O(u)` relative bound, three kernel-evaluated point checks, a non-vacuity witness, and standalone binary64 boundary model probes | `gate/gate.sh` |

FloatLib builds cleanly on `v4.36.0` (`lake build` of `FloatLib.Floats.Formats.IEEE754` and `FloatLib.Tactic.Roundoff`, 8215 jobs against the Mathlib `v4.36.0` cache). The core-to-FloatLib bridge for `Float.sub`, `Float.sqrt` and `Float.maximum` exists in FloatLib (`FloatLib.Floats.Formats.IEEE754.Native.Roundoff`); no bridge gap was hit for this kernel. The gap that remains is `Float.pow` (opaque), which keeps the Villemonte weir regime `(1 - (r / x) ^ (3 / 2)) ^ 0.385` out of reach.

## Frozen theorem suite (6 theorems)

| Theorem | Statement | Rung |
| :--- | :--- | :---: |
| `orifice_fl_mixed_error` | Under `OrificeFlValid x r`, normalized discharge `Q_orif_fl x r` is finite and `\|toR (Q_orif_fl x r) - Q_orif_ref (toR x) (toR r)\| <= u * Q_orif_ref + orifBudget d` with `u` binary64's unit roundoff and `d` the exact head `toR x - max (toR r) (1 / 2)` | `L4` |
| `orifice_fl_numeric_budget` | The same bound with `u = 2^(-53)` and the underflow allowance `2^(-1075)` written out | `L4` |
| `orifice_fl_tight_relative_error` | Tight pure-relative `O(u)` bound: `\|toR (Q_orif_fl x r) - Q_orif_ref (toR x) (toR r)\| <= (3/2 + u) * u * Q_orif_ref (toR x) (toR r)` (`~1.67e-16` relative coefficient, zero underflow term, exact `0` in dry regime), proved by composing single-operation `Float.sub` and normal-range `Float.sqrt` rounding laws | `L4` |
| `orifice_fl_dry_point` | `Q_orif_fl 0.25 0.5 = 0` (dry clamp modeled and kernel-evaluated; bits `0x0000000000000000`) | kernel-evaluated model |
| `orifice_fl_half_point` | `Q_orif_fl 1.0 0.5 = Float.sqrt 0.5` (midpoint; bits `0x3FE6A09E667F3BCD`) | kernel-evaluated model |
| `orifice_fl_crown_point` | `(Q_orif_fl 1.0 0.97).toBits = 0x3FC62B9586AD0A25` (reproducer ratio `r = 0.97` as a binary64 `Float` literal) | kernel-evaluated model |

The point checks use `decide +kernel`: the kernel reduces the `Float.Model` operations itself, with no `native` evaluator and no extra axiom. `#print axioms` on every declaration lists only `propext`, `Classical.choice`, `Quot.sound`.

Hypothesis bundle `OrificeFlValid x r`: both inputs finite; the exact head `|x - max r (1 / 2)|` within the finite binary64 range; the clamped head `max 0 (...)` is a zero or has sign bit clear (it is `sqrt`'s operand). Non-vacuity: `orificeFlValid_witness` exhibits `x = 1.0`, `r = 0.5` with a nonzero result. The theorem covers the isolated normalized branch formula `Q_orif_fl` wherever `OrificeFlValid x r` holds, including `x < 1`; the engine's choice of weir vs. orifice regime at `x = 1` is outside the theorem.

### What the bounds say: generated mixed bound vs. tight `O(u)` relative bound

The `roundoff`-generated bound (`orifice_fl_mixed_error`) is a *mixed* error with a square-root absolute term, `(1 + u) * sqrt (u * |d|) + eta`: FloatLib's generic `max` rule demotes the relative error of `x - max r 0.5` to an absolute term before `sqrt` takes its Hölder square root, giving an approximately **`1.054e-8`** relative coefficient across positive heads. Composing the single-operation laws directly (`orifice_fl_tight_relative_error`) — pure relative error `u` on `Float.sub` (zero underflow), exact zero clamping for `d <= 0`, and normal-range `Float.sqrt` rounding (`sqrt(2^-1074) = 2^-537 >= 2^-1022`) plus `MixedError.sqrt_of_pos` for `d > 0` — sharpens the proved bound by **8 orders of magnitude** to **`(3/2 + u) * u * Q_orif_ref`** (`~1.67e-16 * Q_orif_ref`, zero underflow term, matching the `0.5u + 1u` first-order composition of subtraction and square root).

The bound is relative to the *decoded binary64 inputs*, not to decimal inputs a modeler typed or to dimensional elevations stored in an engine deck. At the `#248` reproducer ratio `r = 0.97`, the `Float` literal rounds to the nearest binary64 (`fl(0.97) - 97/100 = -3 / 112589990684262400`), `1 - fl(0.97)` is exact by Sterbenz's lemma, and the subtraction amplifies the relative input error in the head by exactly `97 / 3` (`~32.33x`, control `C6`), producing `~8.43e-17` output error against the decimal reference vs. `~7.42e-18` against the decoded binary64 input. A SWMM engine deck stores dimensional elevations (`h1`, `h2`, `hcrest`, `D_full`, `setting`) and computes the dimensional midpoint `hmidpt = (hcrest + hcrown) / 2`, flow coefficient `cOrif = C_d * A_eff * sqrt(2 * g)`, and signed direction `dir = ±1` outside `Q_orif_fl`.

## Standalone binary64 boundary model probes (`probes/probe_orifice_float_l4.py`)

All six rows of the Abstraction & Placeholder Ledger in `FloodLeanOrificeFloatL4/Spec/OrificeFloatL4.lean` are paired with an executed, deterministic, stdlib-only IEEE-754 binary64 model probe in [`probes/probe_orifice_float_l4.py`](probes/probe_orifice_float_l4.py) (checked against exact `fractions.Fraction` and 80-digit `decimal.Decimal` references).

> **Scope note:** These are standalone Python IEEE-754 binary64 model probes, **not** compiled C EPA SWMM (`link.c`) `L2` runs. Compiled C engine bit comparisons (normalized via `Q_dim / (cOrif * sqrt(D_eff))`, round-to-nearest-even) remain an external downstream boundary.

Execution command and recorded result (`Python 3.14.3` on Windows AMD64, IEEE-754 binary64, `Decimal prec=80`):

```bash
PYTHONDONTWRITEBYTECODE=1 python -I -B domains/orifice_float_l4/probes/probe_orifice_float_l4.py
```

| # | Ledger Probe | Result | Key Observed Metrics |
| :-: | :--- | :---: | :--- |
| 1 | `probe_ratio_inputs_vs_dimensional` | **PASS** | 6 dimensional fixtures (`hcrest`, `D_eff`, `hmidpt`, `cOrif`) + signed reverse-flow check; max `|Q_dim_norm - Q_orif_fl| / Q_ref = 4.743e-15`; all pre-rounded normalized inputs within Lean budget |
| 2 | `probe_decimal_literal_cancellation` | **PASS** | Crown bits `0x3FC62B9586AD0A25` exact; Sterbenz exact `1 - fl(0.97)`; exact `97/3` head amplification; decoded err `7.42e-18` vs. decimal err `8.43e-17` vs. Lean budget `1.83e-09`; `[0.9, 0.999]` sweep max amp `999x` |
| 3 | `probe_dry_clamp_x_le_mid` | **PASS** | 9 dry (`0x0000000000000000`) + 4 near-boundary (`max(r, 0.5) + 1 ULP`) + subnormal edge (`2^-53 >= DBL_MIN` normal head, `sqrt(2^-1074) = 2^-537`); mid bits `0x3FE6A09E667F3BCD`; actual err `<= 0.62u` vs. Lean mixed coeff `1.054e-08` |
| 4 | `probe_weir_pow_regime` | **PASS** | 30 weir `pow` points (`x in [0.01, 0.99]`, `r in [0, 0.99]`) + crown blend boundary; max weir err `5.10u`; `|Q_blend - Q_orif|(1, 0.97) = 0.0404`; confirms `Float.pow` out-of-scope boundary |
| 5 | `probe_fudge_guard_boundary` | **PASS** | 7 non-finite (`NaN`/`+Inf`/`-Inf`) checks + extreme-head `OrificeFlValid.hrange` overflow boundary (`-DBL_MAX, +DBL_MAX`) + 4 SWMM `FUDGE = 1e-4` neighborhood checks |
| 6 | `probe_compiler_contraction` | **PASS** | 323-pair P1 grid (174 positive, 149 dry), `0` Lean bound violations, `3/3` frozen kernel bit patterns exact; dimensional `hcrest + setting * D_full` FMA vs. non-FMA differed on `1/199` settings |

## Package layout

- `FloodLeanOrificeFloatL4/Spec/OrificeFloatL4.lean` — frozen definitions plus the Abstraction & Placeholder Ledger (six rows linked to executed binary64 model probes in `probes/probe_orifice_float_l4.py`).
- `Challenge/OrificeFloatL4.lean`, `Challenge.lean` — frozen statements with `sorry`, checked by `lake comparator`.
- `FloodLeanOrificeFloatL4/Proof/OrificeFloatL4.lean` — proofs, with a proof-plan header and `first_unjustified_step:`.
- `FloodLeanOrificeFloatL4/Witness/OrificeFloatL4.lean` — non-vacuity witness; `Solution.lean` — import root.
- `probes/probe_orifice_float_l4.py` — standalone deterministic stdlib-only binary64 boundary probe suite (6/6 PASS).
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt` — frozen manifest (LF-normalized hashes, including `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`).

## What Lean Does NOT Prove (`domains/orifice_float_l4`)

| Aspect | Covered? | Scope Note |
| :--- | :---: | :--- |
| The compiled SWMM engine (`link.c`) computes normalized `Q_orif_fl` | No | The theorems are about Lean's logical `Float.Model`. Compiler FMA contraction, x87 extended precision, libm differences, and dimensional normalization (`Q_dim / (cOrif * sqrt(D_eff))`) in the compiled C engine are outside; binary64 model probe `probe_compiler_contraction` runs locally, while compiled C `L2` verification remains external. FloatLib `TRUST.md` states the same boundary for `roundoff` on native `Float`. |
| The weir regime, the Villemonte factor, the crown blend `Q_blend`, and regime selection at `x = 1` | No | `Float.pow` is opaque to the kernel; the theorem covers the isolated normalized branch formula `Q_orif_fl` wherever `OrificeFlValid x r` holds (including `x < 1`), not the engine's regime switch at `x = 1`. |
| Rounding of dimensional elevations, midpoint `hmidpt`, flow coefficient `cOrif`, signed direction, and dimensionless inputs `x`, `r` | No | The inputs are taken as given binary64 values; decimal-literal conversion, dimensional operation order, and cancellation amplification near `r = 1` are outside (quantified by `probe_ratio_inputs_vs_dimensional` and `probe_decimal_literal_cancellation`). |
| Sub-ULP optimality (exact `0.5u` vs. `(3/2 + u) * u`) | Partial | `orifice_fl_tight_relative_error` proves the tight `O(u)` relative bound `(3/2 + u) * u * Q_orif_ref` (`~1.67e-16`, zero underflow term) across all admissible dry and wet inputs; worst-case two-rounding tightness beyond first-order `(3/2) * u` is not claimed. |
| `FUDGE` guards, flap gates, `Link[j].dqdh` | No | The `max 0 (...)` dry clamp is modeled and checked by `orifice_fl_dry_point`; surrounding engine guards (`FUDGE`, `dqdh`, flap gates) are excluded, as in `domains/swmm` `T12`. |
| Convergence on real networks; physical validation, PE seal, regulatory approval | No | Validation is outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B). |

## Verification commands

```bash
# Standalone binary64 boundary model probes (6/6 PASS):
PYTHONDONTWRITEBYTECODE=1 python -I -B domains/orifice_float_l4/probes/probe_orifice_float_l4.py

# Local gate (Mathlib cache + FloatLib build first; GATE_UNSANDBOXED runs are non-attesting):
GATE_PARANOID=1 GATE_REQUIRE_PINNED_SUMS=1 bash gate/gate.sh --domain domains/orifice_float_l4
(cd domains/orifice_float_l4 && lake build --wfail FloodLeanOrificeFloatL4)
(cd domains/orifice_float_l4 && lake env lean --run ../../gate/AxiomAudit.lean FloodLeanOrificeFloatL4)

# Public Tier A (GitHub Actions + SLSA Build Provenance): run .github/workflows/verify-domain.yml with domain=orifice_float_l4
```
