import FloatLib.Floats.Formats.IEEE754
import FloatLib.Tactic.Roundoff

/-! `L4` spec `OrificeFloatL4`: the binary64 side-orifice orifice-regime discharge
`sqrt (max 0 (x - max r (1 / 2)))` on Lean's native `Float`, read through FloatLib's import
`ExecFloat.Binary.ofFloat` into the exact real reference `Q_orif` of `domains/swmm` (`T12`,
`USEPA/Stormwater-Management-Model#248`, `link.c`). Definitions only. Trusted; provers never
edit this file.

`Float` is the logical model of Lean `v4.36.0` core (`Float.Model`, lean4 PR `#14079`); FloatLib
(`lean-dojo/FloatLib`) proves the laws that move the import through `-`, `max` and `sqrt`.

Abstraction & Placeholder Ledger — OrificeFloatL4
| Item | Kind (abstract-input / skipped-branch / startup-override) | Source pointer | Paired L2 boundary probe |
| --- | --- | --- | --- |
| `x`, `r` are the dimensionless head and tailwater ratios `(h - hcrest) / D_eff` already rounded to binary64; the rounding of that division and of `h - hcrest` is not modeled | abstract-input | `domains/swmm` `Spec/T12_SwmmSideOrifice.lean` `Q_blend_dim` (`link.c` orifice branch) | `probe_ratio_inputs_vs_dimensional` (planned L2: compiled SWMM `orifice_getInflow` at `x` in `{1, 1.25}`, `r` in `{0.5, 0.97}`; not yet written) |
| decimal literals such as `0.97` enter as the nearest binary64, and the cancellation `x - r` near `r = 1` amplifies that input error by `r / (x - r)` (the `C6` cliff) | abstract-input | this file, `Q_orif_fl` argument `r`; `Challenge/OrificeFloatL4.lean` `orifice_fl_crown_point` | `probe_decimal_literal_cancellation` (planned L2: sweep `r` in `[0.9, 0.999]` against a 256-bit reference; not yet written) |
| `max 0 (...)` dry clamp: below `x <= max r (1 / 2)` the program returns `+0` and the real reference is `0` | skipped-branch | `Q_orif` in `Spec/T12_SwmmSideOrifice.lean` (`max 0`) | `probe_dry_clamp_x_le_mid` (planned L2: `x` in `{0.25, 0.5, 0.5 + 2^-52}` at `r = 0.5`; not yet written) |
| weir regime `x < 1` (`Villemonte` factor `(1 - (r / x) ^ (3 / 2)) ^ 0.385`) and the crown blend `Q_blend`: not modeled, `Float.pow` is opaque to the kernel | skipped-branch | `Q_weir`, `Q_blend` in `Spec/T12_SwmmSideOrifice.lean` | `probe_weir_pow_regime` (planned L2: `Q_weir` over `x` in `[0.01, 1)`, `r` in `[0, 0.99]`; not yet written) |
| the solver's `FUDGE` / `Link[j].dqdh` guards and flap-gate paths | skipped-branch | `link.c` (excluded by `domains/swmm` `T12`) | `probe_fudge_guard_boundary` (planned L2; not yet written) |
| the compiled `double` code may be contracted to a fused multiply-add or run in extended precision by the C compiler; `Q_orif_fl` has none of either, the engine's surrounding code might | startup-override | `link.c` build flags (not in this repository) | `probe_compiler_contraction` (planned L2: compare the engine's `Q_orif` bits with `Q_orif_fl`'s on the `P1` grid; not yet written) |
-/

namespace FloodLeanOrificeFloatL4

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-- binary64 orifice-regime discharge `sqrt (max 0 (x - max r (1 / 2)))` on Lean's native
`Float`, the same operations in the same order as `Q_orif` of `domains/swmm`. -/
def Q_orif_fl (x r : Float) : Float :=
  Float.sqrt (max 0 (x - max r 0.5))

/-- The exact real value of a native `Float`, read through FloatLib's import into `Binary64`. -/
noncomputable def toR (x : Float) : ℝ :=
  (ExecFloat.Binary.ofFloat x : Binary64).toReal

/-- Exact-real orifice-regime discharge, `Q_orif` of `domains/swmm` `T12`. -/
noncomputable def Q_orif_ref (x r : ℝ) : ℝ :=
  Real.sqrt (max 0 (x - max r (1 / 2)))

/-- The exact head above the orifice midpoint, `x - max r (1 / 2)`. -/
noncomputable def depth_ref (x r : ℝ) : ℝ :=
  x - max r (1 / 2)

/-- The error budget `(1 + u) * sqrt (u * |d|) + eta` of the absolute part, where `u` is binary64's
unit roundoff `2^(-53)` and `eta` its underflow allowance `2^(-1075)`. -/
noncomputable def orifBudget (d : ℝ) : ℝ :=
  (1 + Model.unitRoundoffAt FloatFormat.binary64) *
      Real.sqrt (max 0 (Model.unitRoundoffAt FloatFormat.binary64 * |d|)) +
    Model.underflowErrorAt FloatFormat.binary64

/-- Hypothesis bundle: finite inputs, the exact head within the finite binary64 range, and the
clamped head of the program is `+0`/`-0` or positive (it is the operand of `sqrt`). -/
structure OrificeFlValid (x r : Float) : Prop where
  hx : (ExecFloat.Binary.ofFloat x : Binary64).isFinite = true
  hr : (ExecFloat.Binary.ofFloat r : Binary64).isFinite = true
  hrange : |depth_ref (toR x) (toR r)| ≤ (Model.posMaxFinite FloatFormat.binary64).toReal
  hclamp : (ExecFloat.Binary.ofFloat (max 0 (x - max r 0.5)) : Binary64).isZero = true ∨
    (ExecFloat.Binary.ofFloat (max 0 (x - max r 0.5)) : Binary64).signBit = false

end FloodLeanOrificeFloatL4
