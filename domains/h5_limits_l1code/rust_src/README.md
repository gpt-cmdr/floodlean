# `rust_src/` — pinned Rust source of the `L1-code` pack

`src/limits.rs` is a **byte-identical copy** of `crates/fast-unsteady-h5/src/limits.rs` in
[`gpt-cmdr/ras-commander-fast-unsteady`](https://github.com/gpt-cmdr/ras-commander-fast-unsteady)
at commit `697dcfc93c62197e48fbbade95740e3cd7009d55` (branch
`refactor/h5-limits-aeneas-extractable`, parent `d1d1cc50bac55b11490d82c5b0ac0351136d88a0`),
SHA-256 `0c41790e3fade534a016a18194042113bda18d4641fac9c83b3baa86a660b0ee`.

That commit makes `element_count` and `chunk_grid_count` extractable by Aeneas (an early
`return` / `?` inside a `while` loop becomes a flag read after the loop and an `Option<u64>`
accumulator) without changing any public signature or result, and adds the differential test
`crates/fast-unsteady-h5/tests/limits_refactor_equivalence.rs` (pre-refactor bodies vs refactored
vs an exact `u128` model). The source extracted here is therefore the shipping source, not a
modified copy, once that commit is merged upstream.

`src/lib.rs` (`pub mod limits;`), `Cargo.toml` (crate `h5_limits`, no dependencies) and
`Cargo.lock` are the minimal harness `charon cargo --preset=aeneas` needs. The crate name fixes the
Lean namespace `h5_limits` and the item paths `h5_limits::limits::*` used by `--start-from`.

To re-sync after an upstream change: copy the new `limits.rs` here, re-run
`scripts/regen_extract.py` on Linux (it will fail on the stale hashes), update
`spec/extract.lock` and `spec/SHA256SUMS.txt` from a clean regeneration, and re-check the proofs.
Never hand-edit `FloodLeanH5Limits/Extracted/Types.lean` or `Funs.lean`.
