# `rust_src/` — pinned Rust source of the `L1-code` pack

Two shipping modules are extracted; neither is modified.

* `src/time.rs` is a **byte-identical copy** of `crates/dss-core/src/time.rs` in
  [`gpt-cmdr/ras-commander-fast-dss`](https://github.com/gpt-cmdr/ras-commander-fast-dss) at commit
  `b0615c4045f69315dc8ef9f81d1c7dc14e5d6535` (blob `4be06a2f`), SHA-256
  `b1f68b06b7a80c1fdfd2e846d762c22740aeeb9a368bc31418cefebad30b41f4`. It holds the HEC time base
  (`hec_seconds`, `split`, `julian_to_ymd`, `ymd_to_julian`) and Howard Hinnant's
  `days_from_civil` / `civil_from_days` on `i64` / `u32`. Its `#[cfg(test)]` module is not
  compiled by Charon.
* `src/hdf_civil.rs` holds **verbatim, byte-identical line ranges** `20`, `43-54`, `61-93`,
  `132-138` and `156` of `src/hdf/time.rs` in
  [`gpt-cmdr/ras-commander-fast-hdf`](https://github.com/gpt-cmdr/ras-commander-fast-hdf) at commit
  `7e9428b389273554913c019ef89e4c077a1a9bdf` (blob `cca9c22c`, file SHA-256
  `0d1ca90b4a5cd35954c4e89119f914833c53f8c71f6db683e87185039e437502`): `MS_PER_DAY`, the
  `CivilTimestamp` struct, `leap`, `days_in_month`, the `i32`/`u8` `days_from_civil` /
  `civil_from_days`, and `CivilTimestamp::ms_since_epoch`. Each range sits between a
  `// >>> upstream src/hdf/time.rs lines A-B` and a `// <<< upstream` marker line; the marker
  lines and the `//!` header are the only harness text. The rest of the upstream module (HDF5
  session readers, string parsers, `Error`-returning constructors such as `CivilTimestamp::new`
  and `from_ms_since_epoch`) depends on the `fast-hdf` crate and is outside the extraction
  boundary. `spec/extract.lock` pins the SHA-256 of every segment;
  `scripts/check_l1code_hygiene.py` checks them on every run and, with
  `--upstream-hdf <checkout>/src/hdf/time.rs`, re-checks them line by line against the upstream
  file.

`src/lib.rs` (`pub mod hdf_civil; pub mod time;`), `Cargo.toml` (crate `calendar_hinnant`, no
dependencies) and `Cargo.lock` are the minimal harness `charon cargo --preset=aeneas` needs. The
crate name fixes the Lean namespace `calendar_hinnant` and the item paths
`calendar_hinnant::{time,hdf_civil}` used by `--start-from`.

To re-sync after an upstream change: copy the new `time.rs` / the changed line ranges here, re-run
`scripts/regen_extract.py` on Linux (it fails on the stale hashes), update `spec/extract.lock` and
`spec/SHA256SUMS.txt` from a clean regeneration, and re-check the proofs. Never hand-edit
`FloodLeanCalendarHinnant/Extracted/Types.lean` or `Funs.lean`.
