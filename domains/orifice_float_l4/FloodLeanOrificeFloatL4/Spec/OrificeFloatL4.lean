import FloatLib.Floats.Formats.IEEE754
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Real
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
import FloatLib.Numerics.MixedError.Basic

/-! `L4` spec `OrificeFloatL4`: the binary64 normalized side-orifice orifice-regime discharge
`sqrt (max 0 (x - max r (1 / 2)))` on Lean's native `Float`, read through FloatLib's import
`ExecFloat.Binary.ofFloat` into the exact real reference `Q_orif` of `domains/swmm` (`T12`,
`USEPA/Stormwater-Management-Model#248`, `link.c`). Definitions only. Trusted; provers never
edit this file.

The theorem covers this isolated normalized branch formula wherever `OrificeFlValid x r` holds
(including `x < 1`); the engine's regime choice at `x = 1`, dimensional midpoint
`hmidpt = (hcrest + hcrown) / 2`, flow coefficient `cOrif = C_d * A_eff * sqrt(2 * g)`, and
signed flow direction are outside the proof. The `max 0 (...)` dry clamp is modeled and checked
at `orifice_fl_dry_point`; surrounding engine guards (`FUDGE`, `dqdh`, flap gates) are excluded.

`Float` is the logical model of Lean `v4.36.0` core (`Float.Model`, lean4 PR `#14079`); FloatLib
(`lean-dojo/FloatLib`) proves the laws that move the import through `-`, `max` and `sqrt`.

Abstraction & Placeholder Ledger — OrificeFloatL4
| Item | Kind (abstract-input / skipped-branch / startup-override) | Source pointer | Paired L2 boundary probe |
| --- | --- | --- | --- |
| `x`, `r` are the dimensionless head and tailwater ratios `(h - hcrest) / D_eff` already rounded to binary64; the dimensional midpoint `hmidpt`, head subtraction, flow coefficient `cOrif`, and signed flow are outside `Q_orif_fl` | abstract-input | `domains/swmm` `Spec/T12_SwmmSideOrifice.lean` `Q_blend_dim` (`link.c` orifice branch) | `probes/probe_orifice_float_l4.py::probe_ratio_inputs_vs_dimensional` (PASS binary64 model probe, 6 dimensional fixtures + signed reverse flow, max rel diff `4.743e-15`; compiled C SWMM `link.c` L2 remains external) |
| decimal literals such as `0.97` enter as the nearest binary64, and the cancellation `x - r` near `r = 1` amplifies that input error by `r / (x - r)` (the `C6` cliff); engine decks store dimensional elevations rather than the ratio literal | abstract-input | this file, `Q_orif_fl` argument `r`; `Challenge/OrificeFloatL4.lean` `orifice_fl_crown_point` | `probes/probe_orifice_float_l4.py::probe_decimal_literal_cancellation` (PASS binary64 model probe: crown bits `0x3FC62B9586AD0A25`, Sterbenz exact `1 - fl(0.97)`, exact `97/3` amp, decoded err `7.42e-18` vs decimal err `8.43e-17` vs Lean budget `1.83e-09`, sweep `[0.9, 0.999]` max amp `999x`) |
| `max 0 (...)` dry clamp is modeled in `Q_orif_fl` (returning `+0` for `x <= max r (1 / 2)`), while surrounding engine dry-cutoff guards are excluded | skipped-branch | `Q_orif` in `Spec/T12_SwmmSideOrifice.lean` (`max 0`) | `probes/probe_orifice_float_l4.py::probe_dry_clamp_x_le_mid` (PASS binary64 model probe: 9 dry + 4 near-boundary + subnormal edge; dry `0x0000000000000000`, mid `0x3FE6A09E667F3BCD`; actual err `<= 0.62u` vs Lean mixed coeff `1.054e-08`) |
| weir regime `x < 1` (`Villemonte` factor `(1 - (r / x) ^ (3 / 2)) ^ 0.385`) and the crown blend `Q_blend`: not modeled, `Float.pow` is opaque to the kernel | skipped-branch | `Q_weir`, `Q_blend` in `Spec/T12_SwmmSideOrifice.lean` | `probes/probe_orifice_float_l4.py::probe_weir_pow_regime` (PASS binary64 model probe: 30 weir `pow` points + blend boundary, max weir err `5.10u`, `|Q_blend - Q_orif|(1, 0.97) = 0.0404`; `Float.pow` out-of-scope of L4) |
| non-finite `NaN`/`Inf` inputs, extreme-head overflow outside `OrificeFlValid.hrange`, and the solver's `FUDGE` / `Link[j].dqdh` / flap-gate guards | skipped-branch | `link.c` (excluded by `domains/swmm` `T12`) | `probes/probe_orifice_float_l4.py::probe_fudge_guard_boundary` (PASS binary64 model probe: 7 `NaN`/`Inf` checks + `hrange` overflow boundary + 4 `FUDGE=1e-4` neighborhood checks; compiled C engine guard path remains external) |
| the compiled `double` code may be contracted to a fused multiply-add or run in extended precision by the C compiler; `Q_orif_fl` has only `max`, `-`, `sqrt`, whereas the engine's surrounding dimensional code has multiply-add | startup-override | `link.c` build flags (not in this repository) | `probes/probe_orifice_float_l4.py::probe_compiler_contraction` (PASS binary64 model probe: 323-pair P1 grid [174 pos, 149 dry], 0 bound violations, 3/3 kernel bits exact, dimensional FMA vs non-FMA differed on 1/199 settings; compiled C `link.c` L2 with normalization `Q_dim / (cOrif * sqrt(D_eff))` remains external) |
-/

namespace FloodLeanOrificeFloatL4

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-- binary64 normalized orifice-regime discharge `sqrt (max 0 (x - max r (1 / 2)))` on Lean's
native `Float`, the same operations in the same order as normalized `Q_orif` of `domains/swmm`. -/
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
