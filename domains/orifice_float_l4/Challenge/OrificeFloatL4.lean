import FloodLeanOrificeFloatL4.Spec.OrificeFloatL4

/-! `L4` challenge `OrificeFloatL4`: frozen statements. Trusted; provers never edit this file. -/

namespace FloodLeanOrificeFloatL4

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-- L4.1 [H] `L4` headline. For every pair of native `Float` inputs satisfying the validity
bundle, the binary64 orifice-regime discharge is finite and approximates the exact real `Q_orif`
of its decoded inputs with relative error `u` (binary64's unit roundoff) and the absolute budget
`orifBudget`, a mixed error `|computed - reference| <= u * |reference| + budget`. -/
theorem orifice_fl_mixed_error (x r : Float) (h : OrificeFlValid x r) :
    (ExecFloat.Binary.ofFloat (Q_orif_fl x r) : Binary64).isFinite = true ∧
      MixedError (toR (Q_orif_fl x r)) (Q_orif_ref (toR x) (toR r))
        (Model.unitRoundoffAt FloatFormat.binary64)
        (orifBudget (depth_ref (toR x) (toR r))) := sorry

/-- L4.2 [H] The same bound with binary64's constants written out: unit roundoff `2^(-53)` and
underflow allowance `2^(-1075)`. -/
theorem orifice_fl_numeric_budget (x r : Float) (h : OrificeFlValid x r) :
    (ExecFloat.Binary.ofFloat (Q_orif_fl x r) : Binary64).isFinite = true ∧
      |toR (Q_orif_fl x r) - Q_orif_ref (toR x) (toR r)| ≤
        (2 : ℝ) ^ (-53 : ℤ) * Q_orif_ref (toR x) (toR r) +
          ((1 + (2 : ℝ) ^ (-53 : ℤ)) *
              Real.sqrt (max 0 ((2 : ℝ) ^ (-53 : ℤ) * |depth_ref (toR x) (toR r)|)) +
            (2 : ℝ) ^ (-1075 : ℤ)) := sorry

/-- L4.3 [H] Tight pure-relative `O(u)` error bound obtained by composing the single-operation
`Float.sub` (exact-zero underflow) and `Float.sqrt` (normal-range rounding, `sqrt(2^-1074) = 2^-537
>= 2^-1022`) laws across both dry (`d <= 0`, exact zero) and wet (`d > 0`) regimes:
`|toR (Q_orif_fl x r) - Q_orif_ref (toR x) (toR r)| <= (3/2 + u) * u * Q_orif_ref (toR x) (toR r)`
(`~1.67e-16` relative coefficient, an 8-orders-of-magnitude tightening over the mixed bound). -/
theorem orifice_fl_tight_relative_error (x r : Float) (h : OrificeFlValid x r) :
    (ExecFloat.Binary.ofFloat (Q_orif_fl x r) : Binary64).isFinite = true ∧
      |toR (Q_orif_fl x r) - Q_orif_ref (toR x) (toR r)| ≤
        ((3 / 2 : ℝ) + Model.unitRoundoffAt FloatFormat.binary64) *
          Model.unitRoundoffAt FloatFormat.binary64 * Q_orif_ref (toR x) (toR r) := sorry

/-- L4.4 [H] Dry clamp point: at `x = 1/4`, `r = 1/2` the head is negative and the program
returns `+0` (kernel-evaluated through the model, no `native` evaluator). -/
theorem orifice_fl_dry_point : Q_orif_fl 0.25 0.5 = 0 := sorry

/-- L4.5 [H] Orifice midpoint point: at `x = 1`, `r = 1/2` the head is exactly `1/2` and the
program returns the correctly rounded `sqrt (1/2)`. -/
theorem orifice_fl_half_point : Q_orif_fl 1.0 0.5 = Float.sqrt 0.5 := sorry

/-- L4.6 [H] Crown reproducer point of `USEPA/Stormwater-Management-Model#248`: at `x = 1`,
`r = 0.97` the program returns the binary64 pattern `0x3FC62B9586AD0A25`, the value of
`sqrt (fl (1 - fl 0.97))` where `fl 0.97` is the nearest binary64 to the decimal `0.97`. -/
theorem orifice_fl_crown_point : (Q_orif_fl 1.0 0.97).toBits = 4595408390987778597 := sorry

end FloodLeanOrificeFloatL4
