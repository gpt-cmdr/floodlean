import FloodLeanH5Limits.Spec.H5Limits
import FloodLeanH5Limits.Proof.H5Limits

/-! `H5Limits` non-vacuity witnesses and concrete point checks.

* `hasZeroExtent_witness`, `heapSumAtLimit_witness`: the hypothesis bundles of
  `element_count_zero_extent` and `heap_guard_cannot_be_defeated` are satisfiable, in their
  hardest form (the nonzero extents overflow `u64` together; neither count alone reaches the
  limit).
* `*_point_*`: concrete inputs pushed through the EXTRACTED functions. Each is derived from the
  corresponding headline triple (the extracted globals are `irreducible`, so the kernel does not
  evaluate them by `rfl`); together they show that both the `some` and the `none` branch of every
  `⇔`-style headline statement is reachable.
-/

open Aeneas Aeneas.Std Result

namespace FloodLeanH5Limits

open h5_limits

/-- W1. Non-vacuity witness for `HasZeroExtent`: `[u64::MAX, 0, u64::MAX]` has a zero extent,
and its nonzero extents alone overflow `u64` (so `element_count_zero_extent` really covers the
case where a zero extent must win over an overflowing product). -/
theorem hasZeroExtent_witness :
    ∃ shape : Slice U64, HasZeroExtent shape ∧
      U64.max < prodOf (shape.val.filter (fun x => x.val ≠ 0)) := by
  refine ⟨rank3 18446744073709551615#u64 0#u64 18446744073709551615#u64, ?_, ?_⟩
  · exact ⟨0#u64, by simp [rank3], by simp⟩
  · simp [rank3, prodOf, U64.max, U64.numBits]

/-- W2. Non-vacuity witness for `HeapSumAtLimit`: `40000 + 40000 ≥ 65535` although neither
count reaches the limit on its own. -/
theorem heapSumAtLimit_witness :
    ∃ total added : Usize, HeapSumAtLimit total added ∧ total.val < 65535 ∧ added.val < 65535 :=
  ⟨40000#usize, 40000#usize, by simp [HeapSumAtLimit], by simp, by simp⟩

/-- P1. `header_body_add 0 0 = some 6` (one empty message costs its 6-byte prefix). -/
theorem header_body_add_point_fits :
    limits.header_body_add 0#u64 0#u64 ⦃ r => r = some 6#u64 ⦄ := by
  apply WP.spec_mono (header_body_add_spec 0#u64 0#u64)
  intro r hr
  rcases r with _ | v
  · simp at hr
  · have : v = 6#u64 := by
      apply UScalar.eq_of_val_eq
      simpa using hr.1
    rw [this]

/-- P2. The largest accepted body: `header_body_add (u32::MAX - 6) 0 = some u32::MAX`. -/
theorem header_body_add_point_limit :
    limits.header_body_add 4294967289#u64 0#u64 ⦃ r => r = some 4294967295#u64 ⦄ := by
  apply WP.spec_mono (header_body_add_spec 4294967289#u64 0#u64)
  intro r hr
  rcases r with _ | v
  · simp at hr
  · have : v = 4294967295#u64 := by
      apply UScalar.eq_of_val_eq
      simpa using hr.1
    rw [this]

/-- P3. One byte more is rejected: `header_body_add (u32::MAX - 5) 0 = none`. -/
theorem header_body_add_point_reject :
    limits.header_body_add 4294967290#u64 0#u64 ⦃ r => r = none ⦄ := by
  apply WP.spec_mono (header_body_add_spec 4294967290#u64 0#u64)
  intro r hr
  rcases r with _ | v
  · rfl
  · simp at hr
    omega

/-- P4. `element_count [2^32, 2^32] = none` (the exact product `2^64` overflows `u64`). -/
theorem element_count_point_overflow :
    limits.element_count (rank2 4294967296#u64 4294967296#u64) ⦃ r => r = none ⦄ := by
  apply WP.spec_mono (element_count_spec _)
  intro r hr
  rcases r with _ | n
  · rfl
  · simp [rank2, prodOf, U64.max, U64.numBits] at hr
    omega

/-- P5. `element_count [2^32 - 1, 2^32 + 1] = some u64::MAX` (the exact product fits exactly). -/
theorem element_count_point_exact :
    limits.element_count (rank2 4294967295#u64 4294967297#u64)
      ⦃ r => r = some 18446744073709551615#u64 ⦄ := by
  apply WP.spec_mono (element_count_spec _)
  intro r hr
  rcases r with _ | n
  · simp [rank2, prodOf, U64.max, U64.numBits] at hr
  · have : n = 18446744073709551615#u64 := by
      apply UScalar.eq_of_val_eq
      simp [rank2, prodOf] at hr
      simpa using hr.1
    rw [this]

/-- P6. `element_count [u64::MAX, 0, u64::MAX] = some 0`: the zero extent wins. -/
theorem element_count_point_zero_wins :
    limits.element_count (rank3 18446744073709551615#u64 0#u64 18446744073709551615#u64)
      ⦃ r => r = some 0#u64 ⦄ :=
  element_count_zero_extent _ ⟨0#u64, by simp [rank3], by simp⟩

/-- P7. The heap guard fires on `40000 + 40000` objects. -/
theorem heap_guard_point :
    (do let s ← limits.heap_objects_add 40000#usize 40000#usize; limits.heap_objects_exceed s)
      ⦃ b => b = true ⦄ :=
  heap_guard_cannot_be_defeated _ _ (by simp [HeapSumAtLimit])

end FloodLeanH5Limits
