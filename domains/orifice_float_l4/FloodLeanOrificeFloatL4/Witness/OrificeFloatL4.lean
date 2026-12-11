import FloodLeanOrificeFloatL4.Spec.OrificeFloatL4
import FloodLeanOrificeFloatL4.Proof.OrificeFloatL4

/-! `OrificeFloatL4` non-vacuity witnesses: the hypothesis bundle `OrificeFlValid` is satisfiable
by concrete native `Float` inputs, with a nonzero result. -/

namespace FloodLeanOrificeFloatL4

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-- The decoded value of the native literal `1.0` is the real `1`. -/
theorem toR_one : toR 1.0 = 1 := by
  have h : (ExecFloat.Binary.ofFloat (1.0 : Float) : Binary64).toRat? = some 1 := by
    decide +kernel
  unfold toR
  rw [ExecFloat.Binary.toReal_of_toRat?_eq_some h]
  norm_num

/-- The decoded value of the native literal `0.5` is the real `1 / 2`. -/
theorem toR_half : toR 0.5 = 1 / 2 := by
  have h : (ExecFloat.Binary.ofFloat (0.5 : Float) : Binary64).toRat? = some (1 / 2) := by
    decide +kernel
  unfold toR
  rw [ExecFloat.Binary.toReal_of_toRat?_eq_some h]
  norm_num

/-- W1. Non-vacuity witness for `OrificeFlValid`: `x = 1`, `r = 1/2` (exact head `1/2`) satisfy
every field of the bundle, and the program returns a nonzero discharge (the correctly rounded
`sqrt (1/2)`, see `orifice_fl_half_point`). -/
theorem orificeFlValid_witness :
    ∃ x r : Float, OrificeFlValid x r ∧ Q_orif_fl x r ≠ 0 := by
  refine ⟨1.0, 0.5, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · decide +kernel
  · decide +kernel
  · have hone := Model.one_le_toReal_posMaxFinite FloatFormat.binary64
    rw [depth_ref, toR_one, toR_half]
    norm_num [abs_of_pos]
    linarith
  · decide +kernel
  · decide +kernel

end FloodLeanOrificeFloatL4
