# FloodLean Domain: `domains/orifice_float_l4` (`FloodLeanOrificeFloatL4`)

FloodLean's first native **`L4` (`Float-Verified`)** domain pack: a machine-checked IEEE-754 binary64 error bound for the orifice-regime discharge of the EPA SWMM side orifice,

```text
Q_orif_fl x r  =  Float.sqrt (max 0 (x - max r 0.5))        -- Lean v4.36.0 native `Float`
Q_orif   x r  =  sqrt (max 0 (x - max r (1 / 2)))           -- exact reals, `domains/swmm` T12
```

Standalone Lean `v4.36.0` package with its own `lakefile.toml`, `comparator.json`, `spec/SHA256SUMS.txt` and `FORMAL_TREE_SHA256`. Status label: **`KERNEL-VERIFIED (EXACT ARITHMETIC)` for the statements below, read through the `L4` import** — a statement about Lean's logical model of `Float`, not about a compiled engine (see the table at the end).

## How the `L4` rung is reached

| Layer | What it is | Trust |
| :--- | :--- | :--- |
| Lean core `Float` / `Float.Model` (lean4 PR `#14079`) | Kernel-visible IEEE-754 binary64 `+ - * /`, `sqrt`, `fma`, `maximum`; `pow`, `exp`, `log` stay opaque | the Lean kernel |
| FloatLib (`lean-dojo/FloatLib`, MIT, pinned in `lakefile.toml`) | `ExecFloat.Binary.ofFloat` import, per-operation rounding laws, and the `roundoff mixed theorem` generator for native `Float` programs | proved with Lean's three standard axioms (FloatLib `TRUST.md`) |
| This pack | Restates the generated theorem over frozen `Spec/` names, adds the numeric budget, three kernel-evaluated point checks, and a non-vacuity witness | `gate/gate.sh` |

FloatLib builds cleanly on `v4.36.0` (`lake build` of `FloatLib.Floats.Formats.IEEE754` and `FloatLib.Tactic.Roundoff`, 8215 jobs against the Mathlib `v4.36.0` cache). The core-to-FloatLib bridge for `Float.sub`, `Float.sqrt` and `Float.maximum` exists in FloatLib (`FloatLib.Floats.Formats.IEEE754.Native.Roundoff`); no bridge gap was hit for this kernel. The gap that remains is `Float.pow` (opaque), which keeps the Villemonte weir regime `(1 - (r / x) ^ (3 / 2)) ^ 0.385` out of reach.

## Frozen theorem suite (5 theorems)

| Theorem | Statement | Rung |
| :--- | :--- | :---: |
| `orifice_fl_mixed_error` | Under `OrificeFlValid x r`, `Q_orif_fl x r` is finite and `\|toR (Q_orif_fl x r) - Q_orif_ref (toR x) (toR r)\| <= u * Q_orif_ref + orifBudget d` with `u` binary64's unit roundoff and `d` the exact head `toR x - max (toR r) (1 / 2)` | `L4` |
| `orifice_fl_numeric_budget` | The same bound with `u = 2^(-53)` and the underflow allowance `2^(-1075)` written out | `L4` |
| `orifice_fl_dry_point` | `Q_orif_fl 0.25 0.5 = 0` (dry clamp) | kernel-evaluated model |
| `orifice_fl_half_point` | `Q_orif_fl 1.0 0.5 = Float.sqrt 0.5` | kernel-evaluated model |
| `orifice_fl_crown_point` | `(Q_orif_fl 1.0 0.97).toBits = 0x3FC62B9586AD0A25` (the `#248` reproducer's `r`) | kernel-evaluated model |

The point checks use `decide +kernel`: the kernel reduces the `Float.Model` operations itself, with no `native` evaluator and no extra axiom. `#print axioms` on every declaration lists only `propext`, `Classical.choice`, `Quot.sound`.

Hypothesis bundle `OrificeFlValid x r`: both inputs finite; the exact head `|x - max r (1 / 2)|` within the finite binary64 range; the clamped head `max 0 (...)` is a zero or has sign bit clear (it is `sqrt`'s operand). Non-vacuity: `orificeFlValid_witness` exhibits `x = 1.0`, `r = 0.5` with a nonzero result.

### What the bound says, and a finding about its shape

The generated bound is a *mixed* error with a square-root absolute term, `(1 + u) * sqrt (u * |d|) + eta`: FloatLib's square-root rule takes the square root of the absolute error of the rounded subtraction. It is sound but loose for small heads (about `1.05e-8 * sqrt |d|`, where a relative bound of about `1.5 * u` is expected to hold), so this pack makes **no claim that it is tight**. A relative bound for `d > 0` follows from composing the two single-operation laws by hand; it is queued, not claimed.

The bound is relative to the *decoded binary64 inputs*, not to the decimal inputs a modeler typed. At the `#248` reproducer `r = 0.97` the literal rounds to the nearest binary64, and the subtraction `1 - r` then amplifies that input error by `r / (1 - r) ~ 32` (control `C6`). Lean says nothing about that amplification; the Abstraction & Placeholder Ledger in `FloodLeanOrificeFloatL4/Spec/OrificeFloatL4.lean` pairs it with a planned `L2` probe.

## Package layout

- `FloodLeanOrificeFloatL4/Spec/OrificeFloatL4.lean` — frozen definitions plus the Abstraction & Placeholder Ledger (six rows, each with a paired `L2` probe name; **none of the probes has been written or run**).
- `Challenge/OrificeFloatL4.lean`, `Challenge.lean` — frozen statements with `sorry`, checked by `lake comparator`.
- `FloodLeanOrificeFloatL4/Proof/OrificeFloatL4.lean` — proofs, with a proof-plan header and `first_unjustified_step:`.
- `FloodLeanOrificeFloatL4/Witness/OrificeFloatL4.lean` — non-vacuity witness; `Solution.lean` — import root.
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt` — frozen manifest (LF-normalized hashes, including `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`).

## What Lean Does NOT Prove (`domains/orifice_float_l4`)

| Aspect | Covered? | Scope Note |
| :--- | :---: | :--- |
| The compiled SWMM engine (`link.c`) computes `Q_orif_fl` | No | The theorems are about Lean's logical `Float.Model`. Compiler FMA contraction, x87 extended precision and libm differences in the engine are outside; ledger row `probe_compiler_contraction`. FloatLib `TRUST.md` states the same boundary for `roundoff` on native `Float`. |
| The weir regime, the Villemonte factor and the crown blend `Q_blend` | No | `Float.pow` is opaque to the kernel; only the orifice regime `x >= 1` is covered. |
| Rounding of the dimensionless inputs `x = (h1 - hcrest) / D_eff`, `r` | No | The inputs are taken as given binary64 values; decimal-literal conversion and the cancellation amplification near `r = 1` are outside. |
| Tightness of the error bound | No | The bound is sound and loose near zero head; see the finding above. |
| `FUDGE` guards, flap gates, `Link[j].dqdh` | No | Excluded, as in `domains/swmm` `T12`. |
| Convergence on real networks; physical validation, PE seal, regulatory approval | No | Validation is outside code verification (ASME VVUQ 1-2022; Oberkampf & Roy 2010; NASA-STD-7009B). |

## Verification commands

```bash
# Local gate (Mathlib cache + FloatLib build first; GATE_UNSANDBOXED runs are non-attesting):
GATE_PARANOID=1 bash gate/gate.sh --domain domains/orifice_float_l4
cd domains/orifice_float_l4 && lake build --wfail FloodLeanOrificeFloatL4
cd domains/orifice_float_l4 && lake env lean --run ../../gate/AxiomAudit.lean FloodLeanOrificeFloatL4

# Public Tier A (GitHub Actions + SLSA Build Provenance): run .github/workflows/verify-domain.yml with domain=orifice_float_l4
```
