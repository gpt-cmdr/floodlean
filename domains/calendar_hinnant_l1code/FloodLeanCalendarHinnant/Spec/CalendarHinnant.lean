module
public import FloodLeanCalendarHinnant.Extracted.Funs

/-! `L1-code` spec `CalendarHinnant`: the reference (proleptic Gregorian) calendar notions the
frozen statements in `Challenge/CalendarHinnant.lean` are written in. Definitions only. Trusted;
provers never edit this file.

The functions under test are NOT defined here, and Howard Hinnant's algorithm is NOT restated
here. They are the machine-extracted definitions in
`FloodLeanCalendarHinnant/Extracted/Funs.lean` (Charon `0.1.338` -> Aeneas
`nightly-2026.12.10-0a8562f`, from `rust_src/src/time.rs` = shipping `dss-core` `time.rs` and
`rust_src/src/hdf_civil.rs` = verbatim line ranges of shipping `fast-hdf` `src/hdf/time.rs`,
pinned in `spec/extract.lock`), plus the five `core` models of
`FloodLeanCalendarHinnant/Extracted/FunsExternal.lean` (the trusted core model surface). The
reference notions below are the Gregorian leap rule, month lengths, the lexicographic date and
clock order, and the day range of years `0001..=9999`; the theorems characterise the extracted
day count as THE order isomorphism between valid dates and that integer interval, anchored at
`1970-01-01 = 0`.

Abstraction & Placeholder Ledger — CalendarHinnant
| Item | Kind (abstract-input / skipped-branch / startup-override) | Source pointer | Paired L2 boundary probe |
| --- | --- | --- | --- |
| `<i64 as From<u8/u16/u32>>::from`, `i64::div_euclid`, `i64::rem_euclid` are hand-written models, not extracted bodies | abstract-input | `Extracted/FunsExternal.lean` (5 definitions, 0 axioms) | upstream `dss-core` `time.rs` unit tests (`epoch_and_known_dates`, `twenty_four_hundred_round_trips`) and `fast-hdf` time-axis tests run the shipping binary |
| only verbatim line ranges 20, 43-54, 61-93, 132-138, 156 of `fast-hdf` `src/hdf/time.rs` are extracted; `CivilTimestamp::new`, `from_ms_since_epoch` (`Error`/`String`/`format!`), `Display`, the stamp parsers and the HDF5 time-axis readers are outside the boundary | skipped-branch | `rust_src/src/hdf_civil.rs`, `rust_src/README.md`, `spec/extract.lock` | `ms_since_epoch_roundtrip` proves the integer core of `from_ms_since_epoch` (`div_euclid`/`rem_euclid` + `civil_from_days` + field split) over the extracted `civil_from_days`; the `Result`-wrapping is covered only by upstream tests |
| `CivilTimestamp` validity (`1..=9999`, month, day, `hour <= 23`, ...) is a hypothesis (`ValidTimestamp`), mirroring the checks `CivilTimestamp::new` performs before any value exists | abstract-input | `Spec/CalendarHinnant.lean` `ValidTimestamp`; upstream `new` | upstream `fast-hdf` tests of `CivilTimestamp::new` rejections |
| theorems are about the `rustc nightly-2026-11-25` MIR of the pinned sources, not the stable release binaries of `fast-dss` / `fast-hdf` | startup-override | `spec/extract.lock` | upstream `cargo test` on the shipping toolchain |
-/

@[expose] public section

namespace FloodLeanCalendarHinnant

open Aeneas Aeneas.Std

/-- The proleptic Gregorian leap-year rule: divisible by 4 and not by 100, or divisible by 400. -/
def IsLeapYear (y : Int) : Prop := (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0

instance (y : Int) : Decidable (IsLeapYear y) := by unfold IsLeapYear; infer_instance

/-- Gregorian length of month `m` (`1..=12`) of year `y`. -/
def monthLength (y m : Int) : Int :=
  if m = 2 then (if IsLeapYear y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
  else 31

/-- Hypothesis bundle: `(y, m, d)` is a valid proleptic Gregorian date of year `0001..=9999`
(the range `CivilTimestamp::new` accepts). -/
def ValidDate (y m d : Int) : Prop :=
  1 ≤ y ∧ y ≤ 9999 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthLength y m

/-- Strict lexicographic (calendar) order on dates. -/
def DateLt (y₁ m₁ d₁ y₂ m₂ d₂ : Int) : Prop :=
  y₁ < y₂ ∨ (y₁ = y₂ ∧ (m₁ < m₂ ∨ (m₁ = m₂ ∧ d₁ < d₂)))

/-- First day index of the supported range (the day count of `0001-01-01`). -/
def minDay : Int := -719162

/-- Last day index of the supported range (the day count of `9999-12-31`). -/
def maxDay : Int := 2932896

/-- Hypothesis bundle: `z` lies in the day range of years `0001..=9999`. -/
def InDayRange (z : Int) : Prop := minDay ≤ z ∧ z ≤ maxDay

/-- Hypothesis bundle: a `CivilTimestamp` holding a valid date and clock time, exactly the
values `CivilTimestamp::new` accepts (`hour <= 23`, `minute <= 59`, `second <= 59`,
`millisecond <= 999`). -/
def ValidTimestamp (t : calendar_hinnant.hdf_civil.CivilTimestamp) : Prop :=
  ValidDate t.year.val t.month.val t.day.val ∧
    t.hour.val ≤ 23 ∧ t.minute.val ≤ 59 ∧ t.second.val ≤ 59 ∧ t.millisecond.val ≤ 999

/-- Strict lexicographic order on the seven fields
`(year, month, day, hour, minute, second, millisecond)`. -/
def TimestampLt (a b : calendar_hinnant.hdf_civil.CivilTimestamp) : Prop :=
  DateLt a.year.val a.month.val a.day.val b.year.val b.month.val b.day.val ∨
  (a.year.val = b.year.val ∧ a.month.val = b.month.val ∧ a.day.val = b.day.val ∧
    (a.hour.val < b.hour.val ∨ (a.hour.val = b.hour.val ∧
      (a.minute.val < b.minute.val ∨ (a.minute.val = b.minute.val ∧
        (a.second.val < b.second.val ∨ (a.second.val = b.second.val ∧
          a.millisecond.val < b.millisecond.val)))))))

/-- The timestamp `y-m-dTh:mi:s.ms` as an extracted `CivilTimestamp` value (point checks). -/
def ts (y : I32) (m d h mi s : U8) (ms : U16) : calendar_hinnant.hdf_civil.CivilTimestamp :=
  { year := y, month := m, day := d, hour := h, minute := mi, second := s, millisecond := ms }

end FloodLeanCalendarHinnant
