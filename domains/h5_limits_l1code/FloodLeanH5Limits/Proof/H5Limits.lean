import FloodLeanH5Limits.Spec.H5Limits

/-! Proof plan — `H5Limits` (`L1-code`, Lean `v4.36.0`, Aeneas `step*` + `loop.spec_decr_nat`)
Strategy: every statement is an Aeneas Hoare triple `f x ⦃ r => P r ⦄` over the MACHINE-EXTRACTED
definitions of `Extracted/Funs.lean`; the triple itself asserts `f x = ok _`, i.e. no panic, no
overflow trap and termination. Straight-line code is discharged with `step*` and
`scalar_tac`/`omega`/`grind`; the two `while` loops of `element_count` use
`loop.spec_decr_nat` with the measure `shape.length - i` and the invariant "the outcome of the
remaining fold equals the outcome of the original fold" (`zeroFrom` for loop 0, `F`/`prodFrom` for
loop 1). The `core` models of `Extracted/FunsExternal.lean` get `@[step]` specs first.
Lemmas: `MAX_HEADER_BODY_LEN_eq` · `MESSAGE_PREFIX_LEN_val` · `MAX_HEAP_OBJECTS_val` ·
`MAX_ALLOC_LEN_val` · `opt_branch_spec` · `opt_from_residual_spec` · `result_ok_spec` ·
`usize_try_from_u64_spec` · `zeroFrom_succ` · `zeroFrom_end` · `loop0_spec` · `prodFrom_succ` ·
`prodFrom_end` · `prodFrom_pos` · `loop1_spec` · `prodOf_eq_prodFrom_zero` · `prodOf_zero_of_mem`
(all proved) · headline: `header_body_add_spec` · `heap_objects_add_spec` ·
`heap_objects_exceed_spec` · `heap_guard_cannot_be_defeated` · `allocatable_len_spec` ·
`element_count_spec` · `element_count_zero_extent` · `shape_byte_len_spec` ·
`shape_byte_len_zero_elem_size` (all proved; 0 `sorry`)
first_unjustified_step: that Charon `0.1.338` + Aeneas `nightly-2026.12.10-0a8562f` translate the
`rustc nightly-2026-11-25` MIR of `rust_src/src/limits.rs` faithfully, and that the four
hand-written `core` models in `Extracted/FunsExternal.lean` match `core`'s documented behaviour.
Neither step is kernel-checked. Within the kernel no step is unjustified. The loop refactor is
staged on upstream branch `refactor/h5-limits-aeneas-extractable` (`697dcfc9`, shipping source once
merged upstream).
-/

open Aeneas Aeneas.Std Result

namespace FloodLeanH5Limits

open h5_limits

/-! ### Part A: helper lemmas on extracted constants and modelled `core` items -/

theorem MAX_HEADER_BODY_LEN_eq : limits.MAX_HEADER_BODY_LEN = ok (4294967295#u64) := by
  unfold limits.MAX_HEADER_BODY_LEN; rfl

theorem MESSAGE_PREFIX_LEN_val : limits.MESSAGE_PREFIX_LEN.val = 6 := by
  unfold limits.MESSAGE_PREFIX_LEN; rfl

theorem MAX_HEAP_OBJECTS_val : ∃ c, limits.MAX_HEAP_OBJECTS = ok c ∧ c.val = 65535 := by
  unfold limits.MAX_HEAP_OBJECTS
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq]
  have h := System.Platform.numBits_eq
  have : (core.num.U16.MAX : U16).val = 65535 := by simp [core.num.U16.MAX, U16.rMax]
  rw [this]
  apply Nat.mod_eq_of_lt
  rcases h with h | h <;> simp [UScalarTy.numBits, h]

/-- `isize::MAX as usize` is `2^(w-1) - 1` for pointer width `w` (so the result holds for both the
32-bit and the 64-bit target, the extracted code is width-generic). -/
theorem MAX_ALLOC_LEN_val :
    ∃ c, limits.MAX_ALLOC_LEN = ok c ∧ c.val = 2 ^ (System.Platform.numBits - 1) - 1 := by
  unfold limits.MAX_ALLOC_LEN
  refine ⟨_, rfl, ?_⟩
  rw [IScalar.hcast_val_eq]
  have hm : (core.num.Isize.MAX : Isize).val = 2 ^ (System.Platform.numBits - 1) - 1 := by
    simp [core.num.Isize.MAX, Isize.max, Isize.numBits]
  rw [hm]
  have h := System.Platform.numBits_eq
  rcases h with h | h <;> simp [UScalarTy.numBits, h]

@[step]
theorem opt_branch_spec {T : Type} (o : Option T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    ⦃ cf => match o with
      | some v => cf = core.ops.control_flow.ControlFlow.Continue v
      | none => cf = core.ops.control_flow.ControlFlow.Break none ⦄ := by
  cases o <;> simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch]

@[step]
theorem opt_from_residual_spec (T : Type) (r : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r
    ⦃ x => x = (none : Option T) ⦄ := by
  cases r with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some n => exact nomatch n

@[step]
theorem result_ok_spec {T E : Type} (r : core.result.Result T E) :
    core.result.Result.ok r
    ⦃ o => match r with
      | core.result.Result.Ok v => o = some v
      | core.result.Result.Err _ => o = none ⦄ := by
  cases r <;> simp [core.result.Result.ok]

@[step]
theorem usize_try_from_u64_spec (b : U64) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from b
    ⦃ r => match r with
      | core.result.Result.Ok v => v.val = b.val ∧ b.val ≤ Usize.max
      | core.result.Result.Err _ => Usize.max < b.val ⦄ := by
  unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.tryFromUScalar
  split
  · rename_i h
    have := UScalar.cast_inBounds_spec (src_ty := .U64) .Usize b
      (by simpa [UScalar.max, Usize.max, Usize.numBits] using h)
    simp only [lift, WP.spec_ok] at this ⊢
    refine ⟨this, ?_⟩
    simpa [UScalar.max, Usize.max, Usize.numBits] using h
  · rename_i h
    simp only [WP.spec_ok]
    simpa [UScalar.max, Usize.max, Usize.numBits] using h

/-! ### Part B: theorem 1 — `header_body_add` -/

/-- **T1** `header_body_add acc len` never panics (the `Triple` itself asserts `ok`), and
    * `some v`  implies `v = acc + len + 6` and `v ≤ u32::MAX`  (so the body always fits the
      encoder's `u32` size field);
    * `none` happens exactly when the exact sum exceeds `u32::MAX` (complete, not just sound). -/
theorem header_body_add_spec (acc len : U64) :
    limits.header_body_add acc len
    ⦃ r => match r with
      | some v => v.val = acc.val + len.val + 6 ∧ v.val ≤ 4294967295
      | none => ¬ (acc.val + len.val + 6 ≤ 4294967295) ⦄ := by
  unfold limits.header_body_add
  simp only [MAX_HEADER_BODY_LEN_eq]
  step*
  all_goals rcases o with _ | z
  all_goals (try rcases o1 with _ | z1)
  all_goals simp_all [MESSAGE_PREFIX_LEN_val]
  all_goals scalar_tac

/-! ### Part C: theorem 2 — global-heap object counting is monotone and saturating -/

/-- **T2a** `heap_objects_add` is `min (t + a) usize::MAX`: it never wraps and is monotone in both
    arguments. -/
theorem heap_objects_add_spec (t a : Usize) :
    limits.heap_objects_add t a
    ⦃ r => r.val = min (t.val + a.val) Usize.max ∧ t.val ≤ r.val ∧ a.val ≤ r.val ⦄ := by
  unfold limits.heap_objects_add
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add]
  simp only [UScalar.max, UScalarTy.numBits, WP.spec_ok, UScalar.val, BitVec.toNat_ofNat]
  have hpos : 0 < 2 ^ System.Platform.numBits := by positivity
  have ht : t.val < 2 ^ System.Platform.numBits := by scalar_tac
  have ha : a.val < 2 ^ System.Platform.numBits := by scalar_tac
  have hmax : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max, Usize.numBits]
  simp only [hmax]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [UScalar.val] at ht ha
  omega

/-- **T2b** the `>= 65535` global-heap check fires exactly on counts `>= 65535`. -/
theorem heap_objects_exceed_spec (t : Usize) :
    limits.heap_objects_exceed t ⦃ b => b = true ↔ 65535 ≤ t.val ⦄ := by
  unfold limits.heap_objects_exceed
  obtain ⟨c, hc, hv⟩ := MAX_HEAP_OBJECTS_val
  rw [hc]
  simp
  rw [hv]

/-- **T2c (the safety consequence)**: whatever `total` and `added` are, even ones whose exact sum
    would wrap `usize`, the guard still rejects as soon as the exact sum is `>= 65535`. -/
theorem heap_guard_cannot_be_defeated (total added : Usize)
    (h : HeapSumAtLimit total added) :
    (do let s ← limits.heap_objects_add total added; limits.heap_objects_exceed s)
    ⦃ b => b = true ⦄ := by
  unfold HeapSumAtLimit at h
  have h1 := heap_objects_add_spec total added
  apply WP.spec_bind h1
  intro s hs
  apply WP.spec_mono (heap_objects_exceed_spec s)
  intro b hb
  rw [hb]
  have hmax : Usize.max ≥ 65535 := by
    have := System.Platform.numBits_eq
    rcases this with h | h <;> simp [Usize.max, Usize.numBits, h]
  have : 65535 ≤ s.val := by
    rw [hs.1]; omega
  exact this

/-! ### Part D: theorem 3 — `allocatable_len` -/

/-- **T3** `allocatable_len bytes` never panics; `some n` implies `n = bytes ≤ isize::MAX`
    (for the compiled pointer width `w`, `isize::MAX = 2^(w-1) - 1`); `none` iff `bytes > isize::MAX`. -/
theorem allocatable_len_spec (bytes : U64) :
    limits.allocatable_len bytes
    ⦃ r => match r with
      | some n => n.val = bytes.val ∧ n.val ≤ 2 ^ (System.Platform.numBits - 1) - 1
      | none => ¬ (bytes.val ≤ 2 ^ (System.Platform.numBits - 1) - 1) ⦄ := by
  unfold limits.allocatable_len
  obtain ⟨c, hc, hv⟩ := MAX_ALLOC_LEN_val
  simp only [hc]
  step*
  all_goals grind


/-! ### Part E: theorems 4 and 5 — `element_count` and `shape_byte_len` (loops, via `loop.spec_decr_nat`) -/


/-- some extent at index `>= i` is zero -/
def zeroFrom (l : List U64) (i : Nat) : Prop := ∃ x ∈ l.drop i, x.val = 0

theorem zeroFrom_succ (l : List U64) (i : Nat) (hi : i < l.length) :
    zeroFrom l i ↔ (l[i]'hi).val = 0 ∨ zeroFrom l (i + 1) := by
  unfold zeroFrom
  constructor
  · rintro ⟨x, hx, hz⟩
    rw [List.drop_eq_getElem_cons hi, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl hz
    · exact Or.inr ⟨x, hx, hz⟩
  · rintro (h | ⟨x, hx, hz⟩)
    · exact ⟨l[i], by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self, h⟩
    · exact ⟨x, by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_of_mem _ hx, hz⟩

theorem zeroFrom_end (l : List U64) (i : Nat) (hi : l.length ≤ i) : ¬ zeroFrom l i := by
  unfold zeroFrom
  simp [List.drop_eq_nil_of_le hi]

theorem loop0_spec (shape : Slice U64) (h0 : Bool) (i0 : Usize)
    (hi0 : i0.val ≤ shape.length) :
    limits.element_count_loop0 shape h0 i0
    ⦃ r => (r = true ↔ (h0 = true ∨ zeroFrom shape.val i0.val)) ⦄ := by
  unfold limits.element_count_loop0
  apply loop.spec_decr_nat
    (fun p : Bool × Usize => shape.length - p.2.val)
    (fun p : Bool × Usize => p.2.val ≤ shape.length ∧
      ((p.1 = true ∨ zeroFrom shape.val p.2.val) ↔ (h0 = true ∨ zeroFrom shape.val i0.val)))
    (fun r => r = true ↔ (h0 = true ∨ zeroFrom shape.val i0.val))
  · rintro ⟨h, i⟩ ⟨hi, heq⟩
    simp only
    unfold limits.element_count_loop0.body
    step*
    · rename_i hlt0
      have hlt : i.val < shape.length := by
        have := Slice.len_val shape
        scalar_tac
      have hs := zeroFrom_succ shape.val i.val hlt
      by_cases hz : i2 = 0#u64
      · simp only [hz, ite_true]
        step*
        simp_all [Slice.length]
        scalar_tac
      · simp only [hz, ite_false]
        step*
        have hz' : ¬ ((shape.val[i.val]'hlt).val = 0) := by
          intro h0
          apply hz
          rw [i2_post]
          apply UScalar.eq_of_val_eq
          simpa using h0
        simp only at heq
        rw [hs] at heq
        refine ⟨by omega, ?_, by omega⟩
        rw [show i3.val = i.val + 1 from i3_post]
        tauto
    · rename_i hlt0
      have hge : shape.length ≤ i.val := by
        have := Slice.len_val shape
        scalar_tac
      have := zeroFrom_end shape.val i.val hge
      simp_all
  · exact ⟨hi0, Iff.rfl⟩

def prodFrom (l : List U64) (i : Nat) : Nat := prodOf (l.drop i)

theorem prodFrom_succ (l : List U64) (i : Nat) (hi : i < l.length) :
    prodFrom l i = (l[i]'hi).val * prodFrom l (i + 1) := by
  unfold prodFrom prodOf
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.prod_cons]

theorem prodFrom_end (l : List U64) (i : Nat) (hi : l.length ≤ i) : prodFrom l i = 1 := by
  unfold prodFrom prodOf
  simp [List.drop_eq_nil_of_le hi]

theorem prodFrom_pos (l : List U64) (hnz : ∀ x ∈ l, x.val ≠ 0) (i : Nat) : 0 < prodFrom l i := by
  unfold prodFrom prodOf
  apply List.prod_pos
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  have := hnz x (List.mem_of_mem_drop hx)
  omega

/-- the exact (mathematical) outcome of folding `checked_mul` from state `n` over the tail whose
product is `P`: `none` iff the exact product overflows `u64` -/
def F (n : Option U64) (P : Nat) : Option Nat :=
  match n with
  | none => none
  | some a => if a.val * P ≤ U64.max then some (a.val * P) else none

theorem loop1_spec (shape : Slice U64) (hnz : ∀ x ∈ shape.val, x.val ≠ 0)
    (n0 : Option U64) (j0 : Usize) (hj0 : j0.val ≤ shape.length) :
    limits.element_count_loop1 shape n0 j0
    ⦃ (r : Option U64) => r.map (·.val) = F n0 (prodFrom shape.val j0.val) ⦄ := by
  unfold limits.element_count_loop1
  apply loop.spec_decr_nat
    (fun p : Option U64 × Usize => shape.length - p.2.val)
    (fun p : Option U64 × Usize => p.2.val ≤ shape.length ∧
      F p.1 (prodFrom shape.val p.2.val) = F n0 (prodFrom shape.val j0.val))
    (fun (r : Option U64) => r.map (·.val) = F n0 (prodFrom shape.val j0.val))
  · rintro ⟨n, j⟩ ⟨hj, heq⟩
    simp only
    unfold limits.element_count_loop1.body
    step*
    · rename_i hlt0
      have hlt : j.val < shape.length := by
        have := Slice.len_val shape
        scalar_tac
      have hps := prodFrom_succ shape.val j.val hlt
      have hpos := prodFrom_pos shape.val hnz (j.val + 1)
      have hx : (shape.val[j.val]'hlt).val ≠ 0 := hnz _ (List.getElem_mem hlt)
      rcases n with _ | a
      · simp only
        step*
        simp only [F] at heq ⊢
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        exact heq
      · simp only []
        step*
        have hcm := U64.checked_mul_bv_spec a x
        have hxv : x.val = (shape.val[j.val]'hlt).val := by rw [x_post]
        rw [show j1.val = j.val + 1 from j1_post]
        refine ⟨by omega, ?_, by omega⟩
        simp only at heq
        rw [← heq, hps]
        rcases hc : a.checked_mul x with _ | b
        · rw [hc] at hcm
          simp only [F]
          have : U64.max < a.val * ((shape.val[j.val]'hlt).val * prodFrom shape.val (j.val + 1)) := by
            rw [← Nat.mul_assoc, ← hxv]
            have : a.val * x.val ≤ a.val * x.val * prodFrom shape.val (j.val + 1) :=
              Nat.le_mul_of_pos_right _ hpos
            omega
          simp only [Nat.not_le.mpr this, ite_false]
        · rw [hc] at hcm
          obtain ⟨h1, h2, _⟩ := hcm
          simp only [F]
          rw [h2, hxv, Nat.mul_assoc]
    · rename_i hlt0
      have hge : shape.length ≤ j.val := by
        have := Slice.len_val shape
        scalar_tac
      have h1 := prodFrom_end shape.val j.val hge
      simp only at heq
      rw [h1] at heq
      rw [← heq]
      cases n <;> simp [F]
      scalar_tac
  · exact ⟨hj0, rfl⟩

theorem prodOf_eq_prodFrom_zero (l : List U64) : prodOf l = prodFrom l 0 := by
  simp [prodFrom]

theorem prodOf_zero_of_mem (l : List U64) (h : ∃ x ∈ l, x.val = 0) : prodOf l = 0 := by
  obtain ⟨x, hx, hz⟩ := h
  unfold prodOf
  apply List.prod_eq_zero
  simp only [List.mem_map]
  exact ⟨x, hx, hz⟩

/-- **T4** `element_count shape` never panics, and returns the exact product `P` of all extents when
    `P ≤ u64::MAX` and `none` exactly when `P > u64::MAX` -- for *every* slice, in every order
    (so any zero extent gives `some 0`, whatever the other extents are). -/
@[step]
theorem element_count_spec (shape : Slice U64) :
    limits.element_count shape
    ⦃ r => match r with
      | some n => n.val = prodOf shape.val ∧ n.val ≤ U64.max
      | none => U64.max < prodOf shape.val ⦄ := by
  unfold limits.element_count
  apply WP.spec_bind (loop0_spec shape false 0#usize (by simp))
  intro hz hzp
  by_cases hzt : hz = true
  · simp only [hzt, ite_true, WP.spec_ok]
    have : zeroFrom shape.val 0 := by
      have := hzp.mp hzt
      simpa using this
    have hP : prodOf shape.val = 0 := by
      obtain ⟨x, hx, hxz⟩ := this
      exact prodOf_zero_of_mem _ ⟨x, by simpa using hx, hxz⟩
    simp [hP]
  · have hzf : hz = false := by simpa using hzt
    simp only [hzf, Bool.false_eq_true, ite_false]
    have hnz0 : ¬ zeroFrom shape.val 0 := by
      intro hh
      apply hzt
      exact hzp.mpr (Or.inr (by simpa using hh))
    have hnz : ∀ x ∈ shape.val, x.val ≠ 0 := by
      intro x hx hxz
      apply hnz0
      exact ⟨x, by simpa using hx, hxz⟩
    apply WP.spec_mono (loop1_spec shape hnz (some 1#u64) 0#usize (by simp))
    intro r hr
    have h0 : (0#usize).val = 0 := by scalar_tac
    rw [h0, ← prodOf_eq_prodFrom_zero] at hr
    rcases r with _ | n
    · simp [F] at hr
      exact hr
    · simp [F] at hr
      exact ⟨hr.2, by scalar_tac⟩

/-- **T5** `shape_byte_len w shape` never panics, returns the exact byte size `w * prod(shape)` when
    it fits `u64`, and `none` exactly when the exact size exceeds `u64::MAX`; `w = 0` always gives
    `some 0` (even when the shape product itself would overflow). -/
theorem shape_byte_len_spec (w : U32) (shape : Option (Slice U64)) :
    limits.shape_byte_len w shape
    ⦃ r => match r with
      | some n => n.val = w.val * shapeProd shape ∧ n.val ≤ U64.max
      | none => U64.max < w.val * shapeProd shape ⦄ := by
  unfold limits.shape_byte_len
  by_cases hw : w = 0#u32
  · simp only [hw, ite_true, WP.spec_ok]
    simp [shapeProd]
  · simp only [hw, ite_false]
    rcases shape with _ | s
    · simp only [shapeProd]
      step*
      have hcm := U64.checked_mul_bv_spec 1#u64 i
      rcases hc : U64.checked_mul 1#u64 i with _ | n
      · rw [hc] at hcm
        simp_all
      · rw [hc] at hcm
        simp_all
    · simp only [shapeProd]
      step*
      · have hi : i.val = w.val := by
          rw [i_post]
          have := UScalar.cast_inBounds_spec (src_ty := .U32) .U64 w (by scalar_tac)
          simp [lift] at this ⊢
        have hcm := U64.checked_mul_bv_spec val i
        have hcf : cf = core.ops.control_flow.ControlFlow.Continue val := by assumption
        rw [hcf] at cf_post
        rcases o with _ | v
        · cases cf_post
        · simp only at cf_post o_post
          injection cf_post with hv
          subst hv
          have hvP : val.val = prodOf s.val := o_post.1
          rcases hc : val.checked_mul i with _ | n
          · rw [hc] at hcm
            simp only at hcm ⊢
            rw [Nat.mul_comm, ← hvP, ← hi]; exact hcm
          · rw [hc] at hcm
            simp only at hcm ⊢
            obtain ⟨h1, h2, _⟩ := hcm
            refine ⟨?_, by scalar_tac⟩
            rw [h2, hvP, hi, Nat.mul_comm]
      · have hcf : cf = core.ops.control_flow.ControlFlow.Break residual := by assumption
        rw [hcf] at cf_post
        rcases o with _ | v
        · simp only at o_post
          rw [r_post]
          simp only
          have hw1 : 1 ≤ w.val := by
            have : w.val ≠ 0 := by simpa using hw
            omega
          have : prodOf s.val ≤ w.val * prodOf s.val := Nat.le_mul_of_pos_left _ hw1
          omega
        · cases cf_post


/-! ### Part F: corollaries stated directly on the extracted functions -/

/-- **T4'** whenever *any* extent is `0` -- at any position, with arbitrarily huge other extents --
    `element_count` returns exactly `some 0` (no overflow, no panic). -/
theorem element_count_zero_extent (shape : Slice U64) (h : HasZeroExtent shape) :
    limits.element_count shape ⦃ r => r = some 0#u64 ⦄ := by
  apply WP.spec_mono (element_count_spec shape)
  intro r hr
  have hP := prodOf_zero_of_mem shape.val h
  rcases r with _ | n
  · simp only [hP] at hr; omega
  · simp only [hP] at hr
    have : n = 0#u64 := by
      apply UScalar.eq_of_val_eq
      simpa using hr.1
    rw [this]

/-- **T5'** a zero element size gives `some 0` for *every* shape (even one whose product
    overflows `u64`). -/
theorem shape_byte_len_zero_elem_size (shape : Option (Slice U64)) :
    limits.shape_byte_len 0#u32 shape ⦃ r => r = some 0#u64 ⦄ := by
  unfold limits.shape_byte_len
  simp

end FloodLeanH5Limits
