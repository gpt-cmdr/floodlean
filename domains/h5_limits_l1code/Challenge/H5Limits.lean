import FloodLeanH5Limits.Spec.H5Limits

/-! `L1-code` challenge `H5Limits`: frozen statements over the MACHINE-EXTRACTED
`h5_limits.limits.*` definitions (`FloodLeanH5Limits/Extracted/Funs.lean`). Trusted; provers never
edit this file. Every statement is an Aeneas Hoare triple `f x ⦃ r => P r ⦄`, which includes
`f x = ok _`: no panic, no overflow trap, termination. -/

open Aeneas Aeneas.Std Result

namespace FloodLeanH5Limits

open h5_limits

/-- H1 [H] **T1** `header_body_add acc len` never panics (the `Triple` itself asserts `ok`), and
    * `some v`  implies `v = acc + len + 6` and `v ≤ u32::MAX`  (so the body always fits the
      encoder's `u32` size field);
    * `none` happens exactly when the exact sum exceeds `u32::MAX` (complete, not just sound). -/
theorem header_body_add_spec (acc len : U64) :
    limits.header_body_add acc len
    ⦃ r => match r with
      | some v => v.val = acc.val + len.val + 6 ∧ v.val ≤ 4294967295
      | none => ¬ (acc.val + len.val + 6 ≤ 4294967295) ⦄ := sorry

/-- H2 [H] **T2a** `heap_objects_add` is `min (t + a) usize::MAX`: it never wraps and is monotone in both
    arguments. -/
theorem heap_objects_add_spec (t a : Usize) :
    limits.heap_objects_add t a
    ⦃ r => r.val = min (t.val + a.val) Usize.max ∧ t.val ≤ r.val ∧ a.val ≤ r.val ⦄ := sorry

/-- H3 [H] **T2b** the `>= 65535` global-heap check fires exactly on counts `>= 65535`. -/
theorem heap_objects_exceed_spec (t : Usize) :
    limits.heap_objects_exceed t ⦃ b => b = true ↔ 65535 ≤ t.val ⦄ := sorry

/-- H4 [H] **T2c (the safety consequence)**: whatever `total` and `added` are, even ones whose exact sum
    would wrap `usize`, the guard still rejects as soon as the exact sum is `>= 65535`. -/
theorem heap_guard_cannot_be_defeated (total added : Usize)
    (h : HeapSumAtLimit total added) :
    (do let s ← limits.heap_objects_add total added; limits.heap_objects_exceed s)
    ⦃ b => b = true ⦄ := sorry

/-- H5 [H] **T3** `allocatable_len bytes` never panics; `some n` implies `n = bytes ≤ isize::MAX`
    (for the compiled pointer width `w`, `isize::MAX = 2^(w-1) - 1`); `none` iff `bytes > isize::MAX`. -/
theorem allocatable_len_spec (bytes : U64) :
    limits.allocatable_len bytes
    ⦃ r => match r with
      | some n => n.val = bytes.val ∧ n.val ≤ 2 ^ (System.Platform.numBits - 1) - 1
      | none => ¬ (bytes.val ≤ 2 ^ (System.Platform.numBits - 1) - 1) ⦄ := sorry

/-- H6 [H] **T4** `element_count shape` never panics, and returns the exact product `P` of all extents when
    `P ≤ u64::MAX` and `none` exactly when `P > u64::MAX` -- for *every* slice, in every order
    (so any zero extent gives `some 0`, whatever the other extents are). -/
theorem element_count_spec (shape : Slice U64) :
    limits.element_count shape
    ⦃ r => match r with
      | some n => n.val = prodOf shape.val ∧ n.val ≤ U64.max
      | none => U64.max < prodOf shape.val ⦄ := sorry

/-- H7 [H] **T4'** whenever *any* extent is `0` -- at any position, with arbitrarily huge other extents --
    `element_count` returns exactly `some 0` (no overflow, no panic). -/
theorem element_count_zero_extent (shape : Slice U64) (h : HasZeroExtent shape) :
    limits.element_count shape ⦃ r => r = some 0#u64 ⦄ := sorry

/-- H8 [H] **T5** `shape_byte_len w shape` never panics, returns the exact byte size `w * prod(shape)` when
    it fits `u64`, and `none` exactly when the exact size exceeds `u64::MAX`; `w = 0` always gives
    `some 0` (even when the shape product itself would overflow). -/
theorem shape_byte_len_spec (w : U32) (shape : Option (Slice U64)) :
    limits.shape_byte_len w shape
    ⦃ r => match r with
      | some n => n.val = w.val * shapeProd shape ∧ n.val ≤ U64.max
      | none => U64.max < w.val * shapeProd shape ⦄ := sorry

/-- H9 [H] **T5'** a zero element size gives `some 0` for *every* shape (even one whose product
    overflows `u64`). -/
theorem shape_byte_len_zero_elem_size (shape : Option (Slice U64)) :
    limits.shape_byte_len 0#u32 shape ⦃ r => r = some 0#u64 ⦄ := sorry

/-- P1 [point] `header_body_add 0 0 = some 6` (one empty message costs its 6-byte prefix). -/
theorem header_body_add_point_fits :
    limits.header_body_add 0#u64 0#u64 ⦃ r => r = some 6#u64 ⦄ := sorry

/-- P2 [point] The largest accepted body: `header_body_add (u32::MAX - 6) 0 = some u32::MAX`. -/
theorem header_body_add_point_limit :
    limits.header_body_add 4294967289#u64 0#u64 ⦃ r => r = some 4294967295#u64 ⦄ := sorry

/-- P3 [point] One byte more is rejected: `header_body_add (u32::MAX - 5) 0 = none`. -/
theorem header_body_add_point_reject :
    limits.header_body_add 4294967290#u64 0#u64 ⦃ r => r = none ⦄ := sorry

/-- P4 [point] `element_count [2^32, 2^32] = none` (the exact product `2^64` overflows `u64`). -/
theorem element_count_point_overflow :
    limits.element_count (rank2 4294967296#u64 4294967296#u64) ⦃ r => r = none ⦄ := sorry

/-- P5 [point] `element_count [2^32 - 1, 2^32 + 1] = some u64::MAX` (the exact product fits exactly). -/
theorem element_count_point_exact :
    limits.element_count (rank2 4294967295#u64 4294967297#u64)
      ⦃ r => r = some 18446744073709551615#u64 ⦄ := sorry

/-- P6 [point] `element_count [u64::MAX, 0, u64::MAX] = some 0`: the zero extent wins. -/
theorem element_count_point_zero_wins :
    limits.element_count (rank3 18446744073709551615#u64 0#u64 18446744073709551615#u64)
      ⦃ r => r = some 0#u64 ⦄ := sorry

/-- P7 [point] The heap guard fires on `40000 + 40000` objects. -/
theorem heap_guard_point :
    (do let s ← limits.heap_objects_add 40000#usize 40000#usize; limits.heap_objects_exceed s)
      ⦃ b => b = true ⦄ := sorry

end FloodLeanH5Limits
