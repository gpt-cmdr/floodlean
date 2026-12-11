//! Extraction harness for the FloodLean `L1-code` pack `domains/calendar_hinnant_l1code`.
//! `time.rs` is a byte-identical copy of the shipping `dss-core` module; `hdf_civil.rs` holds
//! verbatim line ranges of the shipping `fast-hdf` module (see `../README.md` for the pinned
//! upstream commits and SHA-256).
pub mod hdf_civil;
pub mod time;
