import FloodLeanH5Limits.Extracted.Funs

/-! `L1-code` spec `H5Limits`: the exact-integer reference quantities and hypothesis bundles the
frozen statements in `Challenge/H5Limits.lean` are written in. Definitions only. Trusted;
provers never edit this file.

The functions under test are NOT defined here. They are the machine-extracted definitions in
`FloodLeanH5Limits/Extracted/Funs.lean` (Charon `0.1.338` -> Aeneas
`nightly-2026.12.10-0a8562f`, from `rust_src/src/limits.rs`, pinned in `spec/extract.lock`),
plus the four `core` models of `FloodLeanH5Limits/Extracted/FunsExternal.lean` (the trusted core
model surface). Every theorem is stated over `h5_limits.limits.*` as extracted.

Abstraction & Placeholder Ledger — H5Limits
| Item | Kind (abstract-input / skipped-branch / startup-override) | Source pointer | Paired L2 boundary probe |
| --- | --- | --- | --- |
| `usize` width is `System.Platform.numBits` (32 or 64), left generic by Aeneas; `allocatable_len_spec` and `heap_objects_add_spec` hold for both widths | abstract-input | `Extracted/Funs.lean` `limits.MAX_ALLOC_LEN`, `limits.heap_objects_add` | upstream `crates/fast-unsteady-h5/src/limits.rs` unit tests (`cargo test`, 64-bit host); no 32-bit target run |
| `?` on `Option`, `Result::ok` and `<usize as TryFrom<u64>>::try_from` are hand-written models, not extracted bodies | abstract-input | `Extracted/FunsExternal.lean` (4 definitions, 0 axioms) | upstream `limits.rs` unit tests exercise every `?` / `try_from` path through the shipping binary |
| the rest of `limits.rs` (`chunk_grid_count`, `chunk_ends_fit`, `btree_total_bytes`, the size helpers) is outside the extracted closure (`--start-from`, `spec/extract.lock`) | skipped-branch | `rust_src/src/limits.rs` | upstream `tests/limits_refactor_equivalence.rs` (`chunk_grid_count`) and the module's unit tests; no Lean statement |
| the loop refactor of `element_count` / `chunk_grid_count` is staged on upstream branch `refactor/h5-limits-aeneas-extractable` (`697dcfc9`, shipping source once merged upstream); the theorem is about its nightly MIR, not the stable release binary | startup-override | `rust_src/README.md`, `spec/extract.lock` (`rustc nightly-2026-11-25`) | upstream `tests/limits_refactor_equivalence.rs` (pre-refactor bodies vs refactored vs `u128` model, exhaustive rank 0-4 + zero at every position rank 1-6 + 50k random) |
-/

namespace FloodLeanH5Limits

open Aeneas Aeneas.Std

/-- Exact (mathematical, unbounded) product of the extents of `l`. -/
def prodOf (l : List U64) : Nat := (l.map (·.val)).prod

/-- Exact product of an optional shape; the scalar shape `none` has one element. -/
def shapeProd : Option (Slice U64) → Nat
  | none => 1
  | some s => prodOf s.val

/-- Hypothesis bundle of `element_count_zero_extent`: some extent of `shape` is zero (at any
position, whatever the other extents are). -/
def HasZeroExtent (shape : Slice U64) : Prop := ∃ x ∈ shape.val, x.val = 0

/-- Hypothesis bundle of `heap_guard_cannot_be_defeated`: the EXACT sum of the two counts
reaches the HDF5 global-heap object limit `65535`, even if it would wrap `usize`. -/
def HeapSumAtLimit (total added : Usize) : Prop := 65535 ≤ total.val + added.val

/-- The rank-2 shape `[a, b]` as an Aeneas `Slice` (for the concrete point checks). -/
def rank2 (a b : U64) : Slice U64 :=
  Slice.from [a, b] (by simp only [List.length_cons, List.length_nil]; scalar_tac)

/-- The rank-3 shape `[a, b, c]` as an Aeneas `Slice` (for the concrete point checks). -/
def rank3 (a b c : U64) : Slice U64 :=
  Slice.from [a, b, c] (by simp only [List.length_cons, List.length_nil]; scalar_tac)

end FloodLeanH5Limits
