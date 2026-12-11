//! Extraction harness module for the FloodLean `L1-code` pack `domains/calendar_hinnant_l1code`.
//! Every line between a `// >>> upstream` marker and the next `// <<< upstream` marker is a
//! VERBATIM, byte-identical line range of `src/hdf/time.rs` in gpt-cmdr/ras-commander-fast-hdf at
//! commit 7e9428b389273554913c019ef89e4c077a1a9bdf (blob cca9c22c3a866491da916ee54489f26bb398b6a6).
//! The marker lines and this header are the only harness text; `spec/extract.lock` pins the
//! SHA-256 of each verbatim segment and `scripts/check_l1code_hygiene.py --upstream-hdf` re-checks
//! them against an upstream checkout. The rest of the upstream module (HDF5 session readers,
//! string parsers, `Error`-returning constructors) is outside the extraction boundary.
// >>> upstream src/hdf/time.rs lines 20-20
const MS_PER_DAY: i64 = 86_400_000;
// <<< upstream
// >>> upstream src/hdf/time.rs lines 43-54
/// Validated civil (zone-less) calendar instant. Hour is 0..=23; 24:00 is normalized by parsing.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[non_exhaustive]
pub struct CivilTimestamp {
    pub year: i32,
    pub month: u8,
    pub day: u8,
    pub hour: u8,
    pub minute: u8,
    pub second: u8,
    pub millisecond: u16,
}
// <<< upstream
// >>> upstream src/hdf/time.rs lines 61-93
fn leap(y: i32) -> bool {
    (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
}
fn days_in_month(y: i32, m: u8) -> u8 {
    match m {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        _ if leap(y) => 29,
        _ => 28,
    }
}
/// Days since 1970-01-01 (proleptic Gregorian).
fn days_from_civil(y: i32, m: u8, d: u8) -> i64 {
    let y = i64::from(y) - i64::from(m <= 2);
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let mp = (i64::from(m) + 9) % 12;
    let doy = (153 * mp + 2) / 5 + i64::from(d) - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}
fn civil_from_days(z: i64) -> (i64, u8, u8) {
    let z = z + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u8;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u8;
    (yoe + era * 400 + i64::from(m <= 2), m, d)
}
impl CivilTimestamp {
// <<< upstream
// >>> upstream src/hdf/time.rs lines 132-138
    /// Civil milliseconds since [`TimeEpoch::CivilUnix1970`].
    pub fn ms_since_epoch(&self) -> i64 {
        days_from_civil(self.year, self.month, self.day) * MS_PER_DAY
            + (i64::from(self.hour) * 3600 + i64::from(self.minute) * 60 + i64::from(self.second))
                * 1000
            + i64::from(self.millisecond)
    }
// <<< upstream
// >>> upstream src/hdf/time.rs lines 156-156
}
// <<< upstream
