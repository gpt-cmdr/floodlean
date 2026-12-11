import Solution

/-! Axiom audit of every frozen theorem of `domains/calendar_hinnant_l1code` (`comparator.json`).
Run from the pack root: `lake env lean spec/PrintAxioms.lean`. Each line must read
`depends on axioms: [propext, Classical.choice, Quot.sound]` (or a subset);
`scripts/check_l1code_hygiene.py --axioms-from <log>` enforces it. -/

#print axioms FloodLeanCalendarHinnant.civil_from_days_days_from_civil
#print axioms FloodLeanCalendarHinnant.days_from_civil_civil_from_days
#print axioms FloodLeanCalendarHinnant.days_from_civil_strict_mono
#print axioms FloodLeanCalendarHinnant.ymd_to_julian_julian_to_ymd
#print axioms FloodLeanCalendarHinnant.split_hec_seconds
#print axioms FloodLeanCalendarHinnant.hec_seconds_24h
#print axioms FloodLeanCalendarHinnant.hdf_days_from_civil_agrees
#print axioms FloodLeanCalendarHinnant.hdf_civil_from_days_days_from_civil
#print axioms FloodLeanCalendarHinnant.leap_spec
#print axioms FloodLeanCalendarHinnant.days_in_month_spec
#print axioms FloodLeanCalendarHinnant.ms_since_epoch_spec
#print axioms FloodLeanCalendarHinnant.ms_since_epoch_roundtrip
#print axioms FloodLeanCalendarHinnant.ms_since_epoch_strict_mono
#print axioms FloodLeanCalendarHinnant.days_from_civil_epoch_zero
#print axioms FloodLeanCalendarHinnant.days_from_civil_hec_epoch
#print axioms FloodLeanCalendarHinnant.leap_year_1900_false
#print axioms FloodLeanCalendarHinnant.leap_year_2000_true
#print axioms FloodLeanCalendarHinnant.feb28_to_mar1_1900
#print axioms FloodLeanCalendarHinnant.feb28_to_mar1_2000
#print axioms FloodLeanCalendarHinnant.ms_since_epoch_point_0001
#print axioms FloodLeanCalendarHinnant.ms_since_epoch_point_1970
#print axioms FloodLeanCalendarHinnant.ms_since_epoch_point_2000_leap_day
#print axioms FloodLeanCalendarHinnant.ms_since_epoch_point_9999
