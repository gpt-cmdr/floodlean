import FloodLeanCalendarHinnant.Spec.CalendarHinnant
import FloodLeanCalendarHinnant.Proof.CalendarHinnant

/-! `CalendarHinnant` non-vacuity witnesses and concrete point checks.

* `validDate_witness`, `inDayRange_witness`, `validTimestamp_witness`: the hypothesis bundles of
  `civil_from_days_days_from_civil`, `days_from_civil_civil_from_days` and
  `ms_since_epoch_roundtrip` are satisfiable, each at a boundary (a Feb 29 of a century leap year,
  the last day of year `9999`, the last millisecond of a day).
* `*_point_*`, `leap_year_*`, `feb28_to_mar1_*`, `days_from_civil_*`: concrete inputs pushed
  through the EXTRACTED functions. Each is derived from a Part B / Part C theorem of
  `Proof/CalendarHinnant.lean` (the extracted globals `time.DAY` / `hdf_civil.MS_PER_DAY` are
  `irreducible`, so the kernel does not evaluate the extracted bodies by `rfl`); the model value is
  then computed in `Int`.
-/

open Aeneas Aeneas.Std Result

namespace FloodLeanCalendarHinnant

open calendar_hinnant

/-- W1. Non-vacuity witness for `ValidDate`: `2000-02-29` is a valid date (a Feb 29 that exists
only because `2000` is divisible by `400`). -/
theorem validDate_witness : ∃ y m d : Int, ValidDate y m d ∧ m = 2 ∧ d = 29 :=
  ⟨2000, 2, 29, by simp [ValidDate, monthLength, IsLeapYear], rfl, rfl⟩

/-- W2. Non-vacuity witness for `InDayRange`: the range is not empty and contains both of its
ends (`0001-01-01` and `9999-12-31`). -/
theorem inDayRange_witness : ∃ z : Int, InDayRange z ∧ z = maxDay ∧ InDayRange minDay :=
  ⟨maxDay, by simp [InDayRange, minDay, maxDay], rfl, by simp [InDayRange, minDay, maxDay]⟩

/-- W3. Non-vacuity witness for `ValidTimestamp`: `9999-12-31T23:59:59.999`, the largest valid
timestamp (every field at its upper bound). -/
theorem validTimestamp_witness :
    ∃ t : hdf_civil.CivilTimestamp, ValidTimestamp t ∧ t.hour.val = 23 ∧ t.millisecond.val = 999 :=
  ⟨ts 9999#i32 12#u8 31#u8 23#u8 59#u8 59#u8 999#u16,
    by simp [ValidTimestamp, ValidDate, monthLength, ts], by simp [ts], by simp [ts]⟩

/-- P1. Unix civil epoch: `days_from_civil(1970, 1, 1) = 0`. -/
theorem days_from_civil_epoch_zero :
    time.days_from_civil 1970#i64 1#u32 1#u32 ⦃ z => z.val = 0 ⦄ := by
  apply WP.spec_mono (time_dfc_spec _ _ _ (by simp) (by simp) (by simp))
  intro z hz
  rw [hz]; simp [Hinnant.dfc]

/-- P2. HEC epoch: `1900-01-01` is HEC julian day `1` and day `-25567` since 1970. -/
theorem days_from_civil_hec_epoch :
    (time.ymd_to_julian 1900#i64 1#u32 1#u32 ⦃ j => j.val = 1 ⦄) ∧
    (time.days_from_civil 1900#i64 1#u32 1#u32 ⦃ z => z.val = -25567 ⦄) := by
  have hd : time.days_from_civil 1900#i64 1#u32 1#u32 ⦃ z => z.val = -25567 ⦄ := by
    apply WP.spec_mono (time_dfc_spec _ _ _ (by simp) (by simp) (by simp))
    intro z hz
    rw [hz]; simp [Hinnant.dfc]
  refine ⟨?_, hd⟩
  unfold time.ymd_to_julian
  apply WP.spec_bind hd
  intro z hz
  step*

/-- P3. `1900` is NOT a leap year (divisible by 100, not by 400). -/
theorem leap_year_1900_false : hdf_civil.leap 1900#i32 ⦃ b => b = false ⦄ := by
  apply WP.spec_mono (leap_spec _)
  intro b hb
  cases b
  · rfl
  · have := hb.mp rfl
    simp [IsLeapYear] at this

/-- P4. `2000` IS a leap year (divisible by 400). -/
theorem leap_year_2000_true : hdf_civil.leap 2000#i32 ⦃ b => b = true ⦄ := by
  apply WP.spec_mono (leap_spec _)
  intro b hb
  exact hb.mpr (by simp [IsLeapYear])

/-- P5. `1900-02-28 -> 1900-03-01` is ONE day (no Feb 29 in 1900). -/
theorem feb28_to_mar1_1900 :
    time.days_from_civil 1900#i64 2#u32 28#u32
    ⦃ a => time.days_from_civil 1900#i64 3#u32 1#u32 ⦃ b => b.val - a.val = 1 ⦄ ⦄ := by
  apply WP.spec_mono (time_dfc_spec _ _ _ (by simp) (by simp) (by simp))
  intro a ha
  apply WP.spec_mono (time_dfc_spec _ _ _ (by simp) (by simp) (by simp))
  intro b hb
  rw [ha, hb]; simp [Hinnant.dfc]

/-- P6. `2000-02-28 -> 2000-03-01` is TWO days (via Feb 29, 2000). -/
theorem feb28_to_mar1_2000 :
    time.days_from_civil 2000#i64 2#u32 28#u32
    ⦃ a => time.days_from_civil 2000#i64 3#u32 1#u32 ⦃ b => b.val - a.val = 2 ⦄ ⦄ := by
  apply WP.spec_mono (time_dfc_spec _ _ _ (by simp) (by simp) (by simp))
  intro a ha
  apply WP.spec_mono (time_dfc_spec _ _ _ (by simp) (by simp) (by simp))
  intro b hb
  rw [ha, hb]; simp [Hinnant.dfc]

/-- Shared route of the millisecond point checks: the value is `dfc * 86_400_000 + time of day`. -/
theorem ms_point (t : hdf_civil.CivilTimestamp) (h : ValidTimestamp t) (v : Int)
    (hv : Hinnant.dfc t.year.val t.month.val t.day.val * 86400000 +
      ((t.hour.val * 3600 + t.minute.val * 60 + t.second.val) * 1000 + t.millisecond.val : Nat)
      = v) :
    t.ms_since_epoch ⦃ r => r.val = v ⦄ := by
  apply WP.spec_mono (ms_since_epoch_spec t h)
  intro r hr
  obtain ⟨z, hz, hzv⟩ := spec_exists_ok (hdf_dfc_spec t.year t.month t.day (by
    obtain ⟨⟨_, _, m1, m2, _, _⟩, _⟩ := h; omega))
  rw [hz, WP.spec_ok] at hr
  rw [hr, hzv, ← hv]
  push_cast; ring

/-- P7. `0001-01-01T00:00:00.000` is `-62_135_596_800_000` ms. -/
theorem ms_since_epoch_point_0001 :
    (ts 1#i32 1#u8 1#u8 0#u8 0#u8 0#u8 0#u16).ms_since_epoch
    ⦃ r => r.val = -62135596800000 ⦄ :=
  ms_point _ (by simp [ValidTimestamp, ValidDate, monthLength, ts]) _
    (by simp [ts, Hinnant.dfc])

/-- P8. `1970-01-01T00:00:00.000` is `0` ms. -/
theorem ms_since_epoch_point_1970 :
    (ts 1970#i32 1#u8 1#u8 0#u8 0#u8 0#u8 0#u16).ms_since_epoch ⦃ r => r.val = 0 ⦄ :=
  ms_point _ (by simp [ValidTimestamp, ValidDate, monthLength, ts]) _
    (by simp [ts, Hinnant.dfc])

/-- P9. `2000-02-29T23:59:59.999` is `951_868_799_999` ms. -/
theorem ms_since_epoch_point_2000_leap_day :
    (ts 2000#i32 2#u8 29#u8 23#u8 59#u8 59#u8 999#u16).ms_since_epoch
    ⦃ r => r.val = 951868799999 ⦄ :=
  ms_point _ (by simp [ValidTimestamp, ValidDate, monthLength, IsLeapYear, ts]) _
    (by simp [ts, Hinnant.dfc])

/-- P10. `9999-12-31T23:59:59.999` is `253_402_300_799_999` ms (the largest valid timestamp; no
`i64` overflow). -/
theorem ms_since_epoch_point_9999 :
    (ts 9999#i32 12#u8 31#u8 23#u8 59#u8 59#u8 999#u16).ms_since_epoch
    ⦃ r => r.val = 253402300799999 ⦄ :=
  ms_point _ (by simp [ValidTimestamp, ValidDate, monthLength, ts]) _
    (by simp [ts, Hinnant.dfc])

end FloodLeanCalendarHinnant
