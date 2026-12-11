import FloodLeanCalendarHinnant.Spec.CalendarHinnant

/-! `L1-code` challenge `CalendarHinnant`: frozen statements over the MACHINE-EXTRACTED
`calendar_hinnant.time.*` (shipping `ras-commander-fast-dss` `dss-core` `time.rs`) and
`calendar_hinnant.hdf_civil.*` (shipping `ras-commander-fast-hdf` `src/hdf/time.rs`) definitions
(`FloodLeanCalendarHinnant/Extracted/Funs.lean`). Trusted; provers never edit this file. Every
statement is an Aeneas Hoare triple `f x ⦃ r => P r ⦄`, which includes `f x = ok _`: no panic,
no `i64` overflow trap, no division by zero, termination. -/

open Aeneas Aeneas.Std Result

namespace FloodLeanCalendarHinnant

open calendar_hinnant

/-- H1 [H] **Hinnant round trip, dates -> days -> dates** (`fast-dss`): for every valid Gregorian
    date of years `0001..=9999`, `days_from_civil` succeeds (no overflow, no panic), lands in the
    day range, and `civil_from_days` recovers exactly `(y, m, d)`. -/
theorem civil_from_days_days_from_civil (y : I64) (m d : U32)
    (h : ValidDate y.val m.val d.val) :
    time.days_from_civil y m d
    ⦃ z => InDayRange z.val ∧ time.civil_from_days z = ok (y, m, d) ⦄ := sorry

/-- H2 [H] **Hinnant round trip, days -> dates -> days** (`fast-dss`): every day index of the
    range of years `0001..=9999` is decoded by `civil_from_days` into a VALID Gregorian date, and
    `days_from_civil` maps that date back to exactly the same index (so the day count is onto the
    range). -/
theorem days_from_civil_civil_from_days (z : I64) (h : InDayRange z.val) :
    time.civil_from_days z
    ⦃ r => ValidDate r.1.val r.2.1.val r.2.2.val ∧
        time.days_from_civil r.1 r.2.1 r.2.2 = ok z ⦄ := sorry

/-- H3 [H] **Strict order isomorphism** (`fast-dss`): on valid dates, calendar (lexicographic)
    order and day-count order coincide exactly. -/
theorem days_from_civil_strict_mono (y₁ y₂ : I64) (m₁ d₁ m₂ d₂ : U32) (z₁ z₂ : I64)
    (h₁ : ValidDate y₁.val m₁.val d₁.val) (h₂ : ValidDate y₂.val m₂.val d₂.val)
    (e₁ : time.days_from_civil y₁ m₁ d₁ = ok z₁) (e₂ : time.days_from_civil y₂ m₂ d₂ = ok z₂) :
    DateLt y₁.val m₁.val d₁.val y₂.val m₂.val d₂.val ↔ z₁.val < z₂.val := sorry

/-- H4 [H] **HEC julian round trip** (`fast-dss`): `ymd_to_julian` (HEC day 1 = 1900-01-01,
    offset `25_568`) never panics on a valid date and `julian_to_ymd` inverts it exactly. -/
theorem ymd_to_julian_julian_to_ymd (y : I64) (m d : U32)
    (h : ValidDate y.val m.val d.val) :
    time.ymd_to_julian y m d
    ⦃ j => InDayRange (j.val - 25568) ∧ time.julian_to_ymd j = ok (y, m, d) ⦄ := sorry

/-- H5 [H] **HEC seconds split round trip** (`fast-dss`): for `|julian| ≤ 10^12` and a time of
    day `0 ≤ s < 86400`, `split (hec_seconds j s) false = (j, s)`, and with `end_of_day` the same
    unless `s = 0`. -/
theorem split_hec_seconds (j s : I64)
    (hj : -1000000000000 ≤ j.val ∧ j.val ≤ 1000000000000) (hs : 0 ≤ s.val ∧ s.val < 86400) :
    time.hec_seconds j s
    ⦃ t => time.split t false = ok (j, s) ∧ (s.val ≠ 0 → time.split t true = ok (j, s)) ⦄ := sorry

/-- H6 [H] **HEC `24:00` convention** (`fast-dss`): `24:00` of day `j` is the same instant as
    `00:00` of day `j + 1`; `split` renders it as `(j, 86400)` with `end_of_day` and as
    `(j + 1, 0)` without. -/
theorem hec_seconds_24h (j j₁ : I64)
    (hj : -1000000000000 ≤ j.val ∧ j.val ≤ 1000000000000) (h₁ : j₁.val = j.val + 1) :
    time.hec_seconds j 86400#i64
    ⦃ t => time.hec_seconds j₁ 0#i64 = ok t ∧ time.split t true = ok (j, 86400#i64) ∧
        time.split t false = ok (j₁, 0#i64) ⦄ := sorry

/-- H7 [H] **Cross-engine agreement**: on every valid date, the `fast-hdf` `days_from_civil`
    (`i32`/`u8` inputs) and the `fast-dss` `days_from_civil` (`i64`/`u32` inputs) both succeed
    and return the SAME day count. -/
theorem hdf_days_from_civil_agrees (y : I32) (m d : U8) (y' : I64) (m' d' : U32)
    (hy : y'.val = y.val) (hm : m'.val = m.val) (hd : d'.val = d.val)
    (h : ValidDate y.val m.val d.val) :
    hdf_civil.days_from_civil y m d ⦃ z => time.days_from_civil y' m' d' = ok z ⦄ := sorry

/-- H8 [H] **Hinnant round trip** (`fast-hdf`): `civil_from_days ∘ days_from_civil` is the
    identity on valid dates of years `0001..=9999`, with no panic in either direction. -/
theorem hdf_civil_from_days_days_from_civil (y : I32) (m d : U8)
    (h : ValidDate y.val m.val d.val) :
    hdf_civil.days_from_civil y m d
    ⦃ z => InDayRange z.val ∧
        hdf_civil.civil_from_days z ⦃ r => r.1.val = y.val ∧ r.2.1 = m ∧ r.2.2 = d ⦄ ⦄ := sorry

/-- H9 [H] **Gregorian leap rule** (`fast-hdf` `leap`): for EVERY `i32` year, `leap y` never
    panics and is `true` exactly on Gregorian leap years. -/
theorem leap_spec (y : I32) :
    hdf_civil.leap y ⦃ b => (b = true ↔ IsLeapYear y.val) ⦄ := sorry

/-- H10 [H] **Month lengths** (`fast-hdf` `days_in_month`): for every `i32` year and month
    `1..=12`, the result is the Gregorian month length (29 for February exactly in leap years). -/
theorem days_in_month_spec (y : I32) (m : U8) (hm : 1 ≤ m.val ∧ m.val ≤ 12) :
    hdf_civil.days_in_month y m ⦃ r => (r.val : Int) = monthLength y.val m.val ⦄ := sorry

/-- H11 [H] **Millisecond timestamp, exact value** (`fast-hdf` `CivilTimestamp::ms_since_epoch`):
    on every valid timestamp it never overflows `i64` and equals
    `days * 86_400_000 + ((h * 3600 + mi * 60 + s) * 1000 + ms)`, `days` being the extracted
    `days_from_civil` of its date. -/
theorem ms_since_epoch_spec (t : hdf_civil.CivilTimestamp) (h : ValidTimestamp t) :
    hdf_civil.CivilTimestamp.ms_since_epoch t
    ⦃ ms => hdf_civil.days_from_civil t.year t.month t.day
      ⦃ z => ms.val = z.val * 86400000 +
          ((t.hour.val * 3600 + t.minute.val * 60 + t.second.val) * 1000 + t.millisecond.val) ⦄ ⦄ :=
  sorry

/-- H12 [H] **Millisecond timestamp round trip** (`fast-hdf`): the integer core of
    `from_ms_since_epoch` (`div_euclid` / `rem_euclid` by `86_400_000`, the extracted
    `civil_from_days`, and the field split) recovers every field of every valid timestamp. -/
theorem ms_since_epoch_roundtrip (t : hdf_civil.CivilTimestamp) (h : ValidTimestamp t) :
    hdf_civil.CivilTimestamp.ms_since_epoch t
    ⦃ ms => (∃ z : I64, z.val = ms.val / 86400000 ∧
          hdf_civil.civil_from_days z
            ⦃ r => r.1.val = t.year.val ∧ r.2.1 = t.month ∧ r.2.2 = t.day ⦄) ∧
        ms.val % 86400000 / 3600000 = t.hour.val ∧
        ms.val % 86400000 / 60000 % 60 = t.minute.val ∧
        ms.val % 86400000 / 1000 % 60 = t.second.val ∧
        ms.val % 86400000 % 1000 = t.millisecond.val ⦄ := sorry

/-- H13 [H] **Millisecond timestamp strict order isomorphism** (`fast-hdf`): on valid timestamps,
    lexicographic field order and `ms_since_epoch` order coincide exactly. -/
theorem ms_since_epoch_strict_mono (a b : hdf_civil.CivilTimestamp) (ma mb : I64)
    (ha : ValidTimestamp a) (hb : ValidTimestamp b)
    (ea : hdf_civil.CivilTimestamp.ms_since_epoch a = ok ma)
    (eb : hdf_civil.CivilTimestamp.ms_since_epoch b = ok mb) :
    TimestampLt a b ↔ ma.val < mb.val := sorry

/-- P1 [point] Unix civil epoch: `days_from_civil(1970, 1, 1) = 0`. -/
theorem days_from_civil_epoch_zero :
    time.days_from_civil 1970#i64 1#u32 1#u32 ⦃ z => z.val = 0 ⦄ := sorry

/-- P2 [point] HEC epoch: `1900-01-01` is HEC julian day `1` and day `-25567` since 1970. -/
theorem days_from_civil_hec_epoch :
    (time.ymd_to_julian 1900#i64 1#u32 1#u32 ⦃ j => j.val = 1 ⦄) ∧
    (time.days_from_civil 1900#i64 1#u32 1#u32 ⦃ z => z.val = -25567 ⦄) := sorry

/-- P3 [point] `1900` is NOT a leap year (divisible by 100, not by 400). -/
theorem leap_year_1900_false : hdf_civil.leap 1900#i32 ⦃ b => b = false ⦄ := sorry

/-- P4 [point] `2000` IS a leap year (divisible by 400). -/
theorem leap_year_2000_true : hdf_civil.leap 2000#i32 ⦃ b => b = true ⦄ := sorry

/-- P5 [point] `1900-02-28 -> 1900-03-01` is ONE day (no Feb 29 in 1900). -/
theorem feb28_to_mar1_1900 :
    time.days_from_civil 1900#i64 2#u32 28#u32
    ⦃ a => time.days_from_civil 1900#i64 3#u32 1#u32 ⦃ b => b.val - a.val = 1 ⦄ ⦄ := sorry

/-- P6 [point] `2000-02-28 -> 2000-03-01` is TWO days (via Feb 29, 2000). -/
theorem feb28_to_mar1_2000 :
    time.days_from_civil 2000#i64 2#u32 28#u32
    ⦃ a => time.days_from_civil 2000#i64 3#u32 1#u32 ⦃ b => b.val - a.val = 2 ⦄ ⦄ := sorry

/-- P7 [point] `0001-01-01T00:00:00.000` is `-62_135_596_800_000` ms. -/
theorem ms_since_epoch_point_0001 :
    (ts 1#i32 1#u8 1#u8 0#u8 0#u8 0#u8 0#u16).ms_since_epoch
    ⦃ r => r.val = -62135596800000 ⦄ := sorry

/-- P8 [point] `1970-01-01T00:00:00.000` is `0` ms. -/
theorem ms_since_epoch_point_1970 :
    (ts 1970#i32 1#u8 1#u8 0#u8 0#u8 0#u8 0#u16).ms_since_epoch ⦃ r => r.val = 0 ⦄ := sorry

/-- P9 [point] `2000-02-29T23:59:59.999` is `951_868_799_999` ms. -/
theorem ms_since_epoch_point_2000_leap_day :
    (ts 2000#i32 2#u8 29#u8 23#u8 59#u8 59#u8 999#u16).ms_since_epoch
    ⦃ r => r.val = 951868799999 ⦄ := sorry

/-- P10 [point] `9999-12-31T23:59:59.999` is `253_402_300_799_999` ms (the largest valid
    timestamp; no `i64` overflow). -/
theorem ms_since_epoch_point_9999 :
    (ts 9999#i32 12#u8 31#u8 23#u8 59#u8 59#u8 999#u16).ms_since_epoch
    ⦃ r => r.val = 253402300799999 ⦄ := sorry

end FloodLeanCalendarHinnant
