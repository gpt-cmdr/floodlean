import FloodLeanCalendarHinnant.Proof.Hinnant

/-! Proof plan — `CalendarHinnant` (`L1-code`, Lean `v4.36.0`, Aeneas `step*`)
Strategy: every headline statement is an Aeneas Hoare triple `f x ⦃ r => P r ⦄` (or an
implication from `f x = ok _`) over the MACHINE-EXTRACTED definitions of `Extracted/Funs.lean`;
the triple itself asserts `f x = ok _`, i.e. no panic, no `i64` overflow trap, no division by
zero and termination. Two layers:
* Part B ("extraction = exact-integer model"): `step*` walks each extracted body; Rust's
  truncating `/` and `%` on `i64` are replaced by `Int` `/`, `%` through the nonnegativity of
  their dividends (`I64.div_nn_spec`, `I64.rem_nn_spec`), and the result is identified with the
  `Int` model `Hinnant.dfc` / `Hinnant.cfdY`, `cfdM`, `cfdD` of `Proof/Hinnant.lean`. For
  `civil_from_days` the model facts `Hinnant.cfd_dec` / `Hinnant.month_dec` (`0 ≤ doy ≤ 365`, the
  day of month fits) are injected half-way, which also discharges the `as u32` / `as u8` casts.
* Part C: the headline theorems follow from the model theorems (`Hinnant.cfd_spec`,
  `Hinnant.cfd_dfc`, `Hinnant.dfc_lt_iff`, `Hinnant.dfc_inj`, `Hinnant.dfc_range`), which are
  proved over `Int` with no reference to the extracted code.
The five `core` models of `Extracted/FunsExternal.lean` get `@[step]` specs first (Part A).
Lemmas: `spec_exists_ok` · `spec_of_eq_ok` · `i64_tryMk_spec` · `ediv_bounds` ·
`from_u8_spec` · `from_u16_spec` · `from_u32_spec` · `div_euclid_spec` · `rem_euclid_spec` ·
`I64.div_nn_spec` · `I64.rem_nn_spec` · `from_bool_spec` · `from_i32_spec` · `hcast_u32_spec` ·
`hcast_u8_spec` · `DAY_eq` · `MS_PER_DAY_eq` · `time_dfc_spec` · `hdf_dfc_spec` ·
`time_cfd_spec` · `hdf_cfd_spec` · `hec_seconds_spec` · `split_spec` (all proved) · headline
H1–H13 (all proved; 0 `sorry`).
first_unjustified_step: that Charon `0.1.338` + Aeneas `nightly-2026.12.10-0a8562f` translate the
`rustc nightly-2026-11-25` MIR of `rust_src/src/time.rs` and `rust_src/src/hdf_civil.rs`
faithfully, and that the five hand-written `core` models in `Extracted/FunsExternal.lean` match
`core`'s documented behaviour. Neither step is kernel-checked. Within the kernel no step is
unjustified.
-/

open Aeneas Aeneas.Std Result

namespace FloodLeanCalendarHinnant

open calendar_hinnant

/-! ### Part A: Hoare-triple plumbing and the modelled `core` items -/

theorem spec_exists_ok {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

theorem spec_of_eq_ok {α : Type} {m : Result α} {P : α → Prop} {x : α}
    (h : m ⦃ y => P y ⦄) (e : m = ok x) : P x := by
  subst e; exact (WP.spec_ok x).mp h

theorem i64_tryMk_spec (v : Int) (h : IScalar.min .I64 ≤ v ∧ v ≤ IScalar.max .I64) :
    IScalar.tryMk .I64 v ⦃ r => r.val = v ⦄ := by
  have h' := IScalar.tryMkOpt_eq .I64 v
  unfold IScalar.tryMk
  cases hc : IScalar.tryMkOpt .I64 v with
  | none =>
    rw [hc] at h'; simp only [IScalar.inBounds] at h'
    simp only [IScalar.min, IScalar.max, IScalarTy.numBits] at h h'
    omega
  | some r => rw [hc] at h'; simp [Result.ofOption, WP.spec_ok]; exact h'.1

/-- Model of `<i64 as From<u8>>::from` is the exact zero-extension. -/
@[step] theorem from_u8_spec (x : U8) :
    I64.Insts.CoreConvertFromU8.from x ⦃ r => r.val = x.val ⦄ := by
  unfold I64.Insts.CoreConvertFromU8.from
  exact UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)

/-- Model of `<i64 as From<u16>>::from` is the exact zero-extension. -/
@[step] theorem from_u16_spec (x : U16) :
    I64.Insts.CoreConvertFromU16.from x ⦃ r => r.val = x.val ⦄ := by
  unfold I64.Insts.CoreConvertFromU16.from
  exact UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)

/-- Model of `<i64 as From<u32>>::from` is the exact zero-extension. -/
@[step] theorem from_u32_spec (x : U32) :
    I64.Insts.CoreConvertFromU32.from x ⦃ r => r.val = x.val ⦄ := by
  unfold I64.Insts.CoreConvertFromU32.from
  exact UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)

theorem ediv_bounds (x y : Int) (hy : 0 < y) : min x 0 ≤ x / y ∧ x / y ≤ max x 0 := by
  constructor
  · by_cases h : 0 ≤ x
    · have := Int.ediv_nonneg h hy.le; omega
    · have : x ≤ x / y := by
        rw [Int.le_ediv_iff_mul_le hy]; nlinarith
      omega
  · by_cases h : 0 ≤ x
    · have := Int.ediv_le_self y h; omega
    · have : x / y < 0 := Int.ediv_neg_of_neg_of_pos (by omega) hy
      omega

/-- Model of `i64::div_euclid` by a positive divisor never fails and is `Int` division. -/
@[step] theorem div_euclid_spec (x y : I64) (hy : 0 < y.val) :
    core.num.I64.div_euclid x y ⦃ r => r.val = x.val / y.val ⦄ := by
  unfold core.num.I64.div_euclid
  have : ¬ y.val = 0 := by omega
  simp only [this, ite_false]
  apply i64_tryMk_spec
  have := ediv_bounds x.val y.val hy
  have : IScalar.min .I64 ≤ x.val ∧ x.val ≤ IScalar.max .I64 := by scalar_tac
  simp only [IScalar.min, IScalar.max] at *
  omega

/-- Model of `i64::rem_euclid` by a positive divisor never fails and is `Int` `%`. -/
@[step] theorem rem_euclid_spec (x y : I64) (hy : 0 < y.val) :
    core.num.I64.rem_euclid x y ⦃ r => r.val = x.val % y.val ⦄ := by
  unfold core.num.I64.rem_euclid
  have : ¬ y.val = 0 := by omega
  have h2 : ¬ (x.val = IScalar.min .I64 ∧ y.val = -1) := by omega
  simp only [this, h2, ite_false]
  apply i64_tryMk_spec
  have := Int.emod_nonneg x.val (by omega : y.val ≠ 0)
  have := Int.emod_lt_of_pos x.val hy
  have : y.val ≤ IScalar.max .I64 := by scalar_tac
  simp only [IScalar.min, IScalar.max] at *
  omega

/-- Rust's truncating `i64` `/` agrees with `Int` `/` on a nonnegative dividend. -/
@[step] theorem I64.div_nn_spec (x y : I64) (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    x / y ⦃ z => z.val = x.val / y.val ⦄ := by
  have := I64.div_spec (x := x) (y := y) (by omega) (by omega)
  rw [Int.tdiv_eq_ediv_of_nonneg hx] at this; exact this

/-- Rust's truncating `i64` `%` agrees with `Int` `%` on a nonnegative dividend. -/
@[step] theorem I64.rem_nn_spec (x y : I64) (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    x % y ⦃ z => z.val = x.val % y.val ⦄ := by
  have := I64.rem_spec (x := x) (y := y) (by omega)
  rw [Int.tmod_eq_emod_of_nonneg hx] at this; exact this

@[step] theorem from_bool_spec (b : Bool) :
    lift (core.convert.num.FromI64Bool.from b)
    ⦃ r => r.val = (if b then 1 else 0) ∧ 0 ≤ r.val ∧ r.val ≤ 1 ⦄ := by
  cases b <;> simp [lift, core.convert.num.FromI64Bool.from, WP.spec_ok]

@[step] theorem from_i32_spec (x : I32) :
    lift (core.convert.num.FromI64I32.from x) ⦃ r => r.val = x.val ⦄ := by
  simp [lift, WP.spec_ok, core.convert.num.FromI64I32.from_val_eq]

@[step] theorem hcast_u32_spec (x : I64) (h : 0 ≤ x.val ∧ x.val ≤ 4294967295) :
    lift (IScalar.hcast .U32 x) ⦃ y => (y.val : Int) = x.val ⦄ := by
  have := IScalar.hcast_inBounds_spec .U32 x (by scalar_tac)
  apply WP.spec_mono this; intro y hy; rw [hy]

@[step] theorem hcast_u8_spec (x : I64) (h : 0 ≤ x.val ∧ x.val ≤ 255) :
    lift (IScalar.hcast .U8 x) ⦃ y => (y.val : Int) = x.val ⦄ := by
  have := IScalar.hcast_inBounds_spec .U8 x (by scalar_tac)
  apply WP.spec_mono this; intro y hy; rw [hy]

theorem DAY_eq : time.DAY = 86400#i64 := by unfold time.DAY; rfl

theorem MS_PER_DAY_eq : hdf_civil.MS_PER_DAY = 86400000#i64 := by
  unfold hdf_civil.MS_PER_DAY; rfl

/-! ### Part B: each extracted function computes its exact-integer model -/

theorem time_dfc_spec (y : I64) (m d : U32) (hy : -1000000000 ≤ y.val ∧ y.val ≤ 1000000000)
    (hm : 1 ≤ m.val ∧ m.val ≤ 12) (hd : d.val ≤ 31) :
    time.days_from_civil y m d ⦃ z => z.val = Hinnant.dfc y.val m.val d.val ⦄ := by
  unfold time.days_from_civil
  split
  · have h' : ((m.val : Nat) : Int) ≤ 2 := by scalar_tac
    step*
    simp only [Hinnant.dfc, h', ite_true]
    simp only [*]
  · have h' : ¬ ((m.val : Nat) : Int) ≤ 2 := by scalar_tac
    step*
    simp only [Hinnant.dfc, h', ite_false]
    simp only [*]

theorem hdf_dfc_spec (y : I32) (m d : U8) (hm : 1 ≤ m.val ∧ m.val ≤ 12) :
    hdf_civil.days_from_civil y m d ⦃ z => z.val = Hinnant.dfc y.val m.val d.val ⦄ := by
  unfold hdf_civil.days_from_civil
  by_cases hm2 : m ≤ 2#u8
  · have h' : ((m.val : Nat) : Int) ≤ 2 := by scalar_tac
    simp only [hm2, decide_true]
    step*
    simp only [Hinnant.dfc, h', ite_true]
    simp only [*, ite_true]
  · have h' : ¬ ((m.val : Nat) : Int) ≤ 2 := by scalar_tac
    simp only [hm2, decide_false]
    step*
    simp only [Hinnant.dfc, h', ite_false]
    simp only [*, ite_false, Bool.false_eq_true, sub_zero]

theorem time_cfd_spec (z : I64) (hz : -1000000000 ≤ z.val ∧ z.val ≤ 1000000000) :
    time.civil_from_days z ⦃ r => r.1.val = Hinnant.cfdY z.val ∧ r.2.1.val = Hinnant.cfdM z.val ∧
      r.2.2.val = Hinnant.cfdD z.val ⦄ := by
  unfold time.civil_from_days
  iterate 17 step
  have hera : era.val = Hinnant.cfdEra z.val := by
    rw [era_post, z1_post]; rfl
  have e_doe : doe.val = Hinnant.cfdDoe z.val := by
    rw [doe_post, i_post, hera, z1_post]; rfl
  have e_yoe : yoe.val = Hinnant.yoeOf (Hinnant.cfdDoe z.val) := by
    rw [yoe_post, i6_post, i4_post, i2_post, i1_post, i3_post, i5_post, e_doe]; rfl
  have e_doy : doy.val = Hinnant.cfdDoy z.val := by
    rw [doy_post, i11_post, i9_post, i7_post, i8_post, i10_post, e_doe, e_yoe]; rfl
  obtain ⟨y0, y1, d0, d1, -, -⟩ := Hinnant.cfd_dec z.val
  obtain ⟨m0, m1, k0, k1⟩ := Hinnant.month_dec (Hinnant.cfdDoy z.val) d0 d1
  rw [← e_doy] at d0 d1 m0 m1 k0 k1
  rw [← e_yoe] at y0 y1
  iterate 3 step
  have e_mp : mp.val = Hinnant.mpOf doy.val := by
    rw [mp_post, i13_post, i12_post]; rfl
  rw [← e_mp] at m0 m1 k0 k1
  iterate 5 step
  step
  · constructor
    · omega
    · split_ifs at k1 <;> omega
  have hD : (d.val : Int) = Hinnant.cfdD z.val := by
    rw [d_post, i18_post, i17_post, i16_post, i15_post, i14_post, e_mp, e_doy]; rfl
  split
  · have hlt' : mp.val < 10 := by scalar_tac
    step
    step
    · omega
    step*
    have hM : (m.val : Int) = Hinnant.cfdM z.val := by
      rw [m_post, i19_post]
      simp only [Hinnant.cfdM, Hinnant.mOf, ← e_doy, ← e_mp, hlt', ite_true]
    refine ⟨?_, hM, hD⟩
    rw [y_post, i21_post, i20_post, i22_post, e_yoe, hera]
    unfold Hinnant.cfdY
    by_cases hc : Hinnant.cfdM z.val ≤ 2
    · have : m ≤ 2#u32 := by scalar_tac
      simp only [this, hc, decide_true, ite_true]
    · have : ¬ m ≤ 2#u32 := by scalar_tac
      simp only [this, hc, decide_false, ite_false, Bool.false_eq_true]
  · have hlt' : ¬ mp.val < 10 := by scalar_tac
    step
    step
    · omega
    step*
    have hM : (m.val : Int) = Hinnant.cfdM z.val := by
      rw [m_post, i19_post]
      simp only [Hinnant.cfdM, Hinnant.mOf, ← e_doy, ← e_mp, hlt', ite_false]
    refine ⟨?_, hM, hD⟩
    rw [y_post, i21_post, i20_post, i22_post, e_yoe, hera]
    unfold Hinnant.cfdY
    by_cases hc : Hinnant.cfdM z.val ≤ 2
    · have : m ≤ 2#u32 := by scalar_tac
      simp only [this, hc, decide_true, ite_true]
    · have : ¬ m ≤ 2#u32 := by scalar_tac
      simp only [this, hc, decide_false, ite_false, Bool.false_eq_true]

theorem hdf_cfd_spec (z : I64) (hz : -1000000000 ≤ z.val ∧ z.val ≤ 1000000000) :
    hdf_civil.civil_from_days z ⦃ r => r.1.val = Hinnant.cfdY z.val ∧
      r.2.1.val = Hinnant.cfdM z.val ∧ r.2.2.val = Hinnant.cfdD z.val ⦄ := by
  unfold hdf_civil.civil_from_days
  iterate 17 step
  have hera : era.val = Hinnant.cfdEra z.val := by
    rw [era_post, z1_post]; rfl
  have e_doe : doe.val = Hinnant.cfdDoe z.val := by
    rw [doe_post, i_post, hera, z1_post]; rfl
  have e_yoe : yoe.val = Hinnant.yoeOf (Hinnant.cfdDoe z.val) := by
    rw [yoe_post, i6_post, i4_post, i2_post, i1_post, i3_post, i5_post, e_doe]; rfl
  have e_doy : doy.val = Hinnant.cfdDoy z.val := by
    rw [doy_post, i11_post, i9_post, i7_post, i8_post, i10_post, e_doe, e_yoe]; rfl
  obtain ⟨y0, y1, d0, d1, -, -⟩ := Hinnant.cfd_dec z.val
  obtain ⟨m0, m1, k0, k1⟩ := Hinnant.month_dec (Hinnant.cfdDoy z.val) d0 d1
  rw [← e_doy] at d0 d1 m0 m1 k0 k1
  rw [← e_yoe] at y0 y1
  iterate 3 step
  have e_mp : mp.val = Hinnant.mpOf doy.val := by
    rw [mp_post, i13_post, i12_post]; rfl
  rw [← e_mp] at m0 m1 k0 k1
  iterate 5 step
  step
  · constructor
    · omega
    · split_ifs at k1 <;> omega
  have hD : (d.val : Int) = Hinnant.cfdD z.val := by
    rw [d_post, i18_post, i17_post, i16_post, i15_post, i14_post, e_mp, e_doy]; rfl
  split
  · have hlt' : mp.val < 10 := by scalar_tac
    step
    step
    · omega
    step*
    have hM : (m.val : Int) = Hinnant.cfdM z.val := by
      rw [m_post, i19_post]
      simp only [Hinnant.cfdM, Hinnant.mOf, ← e_doy, ← e_mp, hlt', ite_true]
    refine ⟨?_, hM, hD⟩
    rw [i23_post, i21_post, i20_post, i22_post, e_yoe, hera]
    unfold Hinnant.cfdY
    by_cases hc : Hinnant.cfdM z.val ≤ 2
    · have : m ≤ 2#u8 := by scalar_tac
      simp only [this, hc, decide_true, ite_true]
    · have : ¬ m ≤ 2#u8 := by scalar_tac
      simp only [this, hc, decide_false, ite_false, Bool.false_eq_true]
  · have hlt' : ¬ mp.val < 10 := by scalar_tac
    step
    step
    · omega
    step*
    have hM : (m.val : Int) = Hinnant.cfdM z.val := by
      rw [m_post, i19_post]
      simp only [Hinnant.cfdM, Hinnant.mOf, ← e_doy, ← e_mp, hlt', ite_false]
    refine ⟨?_, hM, hD⟩
    rw [i23_post, i21_post, i20_post, i22_post, e_yoe, hera]
    unfold Hinnant.cfdY
    by_cases hc : Hinnant.cfdM z.val ≤ 2
    · have : m ≤ 2#u8 := by scalar_tac
      simp only [this, hc, decide_true, ite_true]
    · have : ¬ m ≤ 2#u8 := by scalar_tac
      simp only [this, hc, decide_false, ite_false, Bool.false_eq_true]

theorem hec_seconds_spec (j s : I64)
    (hj : -2000000000000 ≤ j.val ∧ j.val ≤ 2000000000000) (hs : 0 ≤ s.val ∧ s.val ≤ 86400) :
    time.hec_seconds j s ⦃ t => t.val = j.val * 86400 + s.val ⦄ := by
  unfold time.hec_seconds
  simp only [DAY_eq]
  step*

theorem split_spec (t : I64) (b : Bool) :
    time.split t b ⦃ r =>
      (b = true ∧ t.val % 86400 = 0 → r.1.val = t.val / 86400 - 1 ∧ r.2.val = 86400) ∧
      (¬ (b = true ∧ t.val % 86400 = 0) → r.1.val = t.val / 86400 ∧ r.2.val = t.val % 86400) ⦄ := by
  unfold time.split
  simp only [DAY_eq]
  step*

/-! ### Part C: headline theorems -/

theorem monthLength_le (y m : Int) : monthLength y m ≤ 31 := by
  unfold monthLength; split_ifs <;> omega

theorem inDayRange_bounds (z : Int) (h : InDayRange z) :
    -1000000000 ≤ z ∧ z ≤ 1000000000 := by
  unfold InDayRange minDay maxDay at h; omega

/-- H1 [H] **Hinnant round trip, dates -> days -> dates** (`fast-dss`): for every valid Gregorian
    date of years `0001..=9999`, `days_from_civil` succeeds (no overflow, no panic), lands in the
    day range, and `civil_from_days` recovers exactly `(y, m, d)`. -/
theorem civil_from_days_days_from_civil (y : I64) (m d : U32)
    (h : ValidDate y.val m.val d.val) :
    time.days_from_civil y m d
    ⦃ z => InDayRange z.val ∧ time.civil_from_days z = ok (y, m, d) ⦄ := by
  have hv := h
  obtain ⟨y1, y2, m1, m2, d1, d2⟩ := h
  have := monthLength_le y.val m.val
  apply WP.spec_mono (time_dfc_spec y m d (by omega) (by omega) (by omega))
  intro z hz
  have hr := Hinnant.dfc_range _ _ _ hv
  rw [← hz] at hr
  refine ⟨hr, ?_⟩
  obtain ⟨r, hr', hP⟩ := spec_exists_ok (time_cfd_spec z (inDayRange_bounds _ hr))
  rw [hr']
  obtain ⟨a, b, c⟩ := Hinnant.cfd_dfc _ _ _ hv
  rw [hz, a, b, c] at hP
  obtain ⟨ry, rm, rd⟩ := r
  obtain ⟨e1, e2, e3⟩ := hP
  have : ry = y := IScalar.eq_of_val_eq e1
  have : rm = m := UScalar.eq_of_val_eq (by exact_mod_cast e2)
  have : rd = d := UScalar.eq_of_val_eq (by exact_mod_cast e3)
  subst_vars; rfl

/-- H2 [H] **Hinnant round trip, days -> dates -> days** (`fast-dss`): every day index of the
    range of years `0001..=9999` is decoded by `civil_from_days` into a VALID Gregorian date, and
    `days_from_civil` maps that date back to exactly the same index (so the day count is onto the
    range). -/
theorem days_from_civil_civil_from_days (z : I64) (h : InDayRange z.val) :
    time.civil_from_days z
    ⦃ r => ValidDate r.1.val r.2.1.val r.2.2.val ∧
        time.days_from_civil r.1 r.2.1 r.2.2 = ok z ⦄ := by
  apply WP.spec_mono (time_cfd_spec z (inDayRange_bounds _ h))
  intro r hr
  obtain ⟨hv, he⟩ := Hinnant.cfd_spec z.val h
  obtain ⟨e1, e2, e3⟩ := hr
  rw [← e1, ← e2, ← e3] at hv he
  refine ⟨hv, ?_⟩
  obtain ⟨y1, y2, m1, m2, d1, d2⟩ := hv
  have := monthLength_le r.1.val r.2.1.val
  obtain ⟨w, hw, hP⟩ := spec_exists_ok
    (time_dfc_spec r.1 r.2.1 r.2.2 (by omega) (by omega) (by omega))
  rw [hw, he] at *
  rw [IScalar.eq_of_val_eq hP]

/-- H3 [H] **Strict order isomorphism** (`fast-dss`): on valid dates, calendar (lexicographic)
    order and day-count order coincide exactly. -/
theorem days_from_civil_strict_mono (y₁ y₂ : I64) (m₁ d₁ m₂ d₂ : U32) (z₁ z₂ : I64)
    (h₁ : ValidDate y₁.val m₁.val d₁.val) (h₂ : ValidDate y₂.val m₂.val d₂.val)
    (e₁ : time.days_from_civil y₁ m₁ d₁ = ok z₁) (e₂ : time.days_from_civil y₂ m₂ d₂ = ok z₂) :
    DateLt y₁.val m₁.val d₁.val y₂.val m₂.val d₂.val ↔ z₁.val < z₂.val := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h₂
  have := monthLength_le y₁.val m₁.val
  have := monthLength_le y₂.val m₂.val
  have hz₁ := spec_of_eq_ok (time_dfc_spec y₁ m₁ d₁ (by omega) (by omega) (by omega)) e₁
  have hz₂ := spec_of_eq_ok (time_dfc_spec y₂ m₂ d₂ (by omega) (by omega) (by omega)) e₂
  rw [hz₁, hz₂]
  exact Hinnant.dfc_lt_iff _ _ _ _ _ _ ⟨a3, a4, a5, a6⟩ ⟨b3, b4, b5, b6⟩

/-- H4 [H] **HEC julian round trip** (`fast-dss`): `ymd_to_julian` (HEC day 1 = 1900-01-01,
    offset `25_568`) never panics on a valid date and `julian_to_ymd` inverts it exactly. -/
theorem ymd_to_julian_julian_to_ymd (y : I64) (m d : U32)
    (h : ValidDate y.val m.val d.val) :
    time.ymd_to_julian y m d
    ⦃ j => InDayRange (j.val - 25568) ∧ time.julian_to_ymd j = ok (y, m, d) ⦄ := by
  unfold time.ymd_to_julian
  apply WP.spec_bind (civil_from_days_days_from_civil y m d h)
  intro z ⟨hr, hc⟩
  have hb := inDayRange_bounds _ hr
  step*
  have hj : j.val - 25568 = z.val := by omega
  refine ⟨by rw [hj]; exact hr, ?_⟩
  unfold time.julian_to_ymd
  have hs : (j - 25568#i64) ⦃ i => i = z ⦄ := by
    step*
  obtain ⟨i, hi, rfl⟩ := spec_exists_ok hs
  simp [hi, hc]

/-- H5 [H] **HEC seconds split round trip** (`fast-dss`): for `|julian| ≤ 10^12` and a time of
    day `0 ≤ s < 86400`, `split (hec_seconds j s) false = (j, s)`, and with `end_of_day` the same
    unless `s = 0`. -/
theorem split_hec_seconds (j s : I64)
    (hj : -1000000000000 ≤ j.val ∧ j.val ≤ 1000000000000) (hs : 0 ≤ s.val ∧ s.val < 86400) :
    time.hec_seconds j s
    ⦃ t => time.split t false = ok (j, s) ∧ (s.val ≠ 0 → time.split t true = ok (j, s)) ⦄ := by
  apply WP.spec_mono (hec_seconds_spec j s (by omega) (by omega))
  intro t ht
  constructor
  · obtain ⟨r, hr, hP⟩ := spec_exists_ok (split_spec t false)
    rw [hr]
    have := hP.2 (by simp)
    obtain ⟨r1, r2⟩ := r
    rw [IScalar.eq_of_val_eq (show r1.val = j.val by simp only at this; omega),
      IScalar.eq_of_val_eq (show r2.val = s.val by simp only at this; omega)]
  · intro hs0
    obtain ⟨r, hr, hP⟩ := spec_exists_ok (split_spec t true)
    rw [hr]
    have := hP.2 (by omega)
    obtain ⟨r1, r2⟩ := r
    rw [IScalar.eq_of_val_eq (show r1.val = j.val by simp only at this; omega),
      IScalar.eq_of_val_eq (show r2.val = s.val by simp only at this; omega)]

/-- H6 [H] **HEC `24:00` convention** (`fast-dss`): `24:00` of day `j` is the same instant as
    `00:00` of day `j + 1`; `split` renders it as `(j, 86400)` with `end_of_day` and as
    `(j + 1, 0)` without. -/
theorem hec_seconds_24h (j j₁ : I64)
    (hj : -1000000000000 ≤ j.val ∧ j.val ≤ 1000000000000) (h₁ : j₁.val = j.val + 1) :
    time.hec_seconds j 86400#i64
    ⦃ t => time.hec_seconds j₁ 0#i64 = ok t ∧ time.split t true = ok (j, 86400#i64) ∧
        time.split t false = ok (j₁, 0#i64) ⦄ := by
  apply WP.spec_mono (hec_seconds_spec j 86400#i64 (by omega) (by simp))
  intro t ht
  have h86 : (86400#i64).val = 86400 := by simp
  have h0 : (0#i64).val = 0 := by simp
  rw [h86] at ht
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t', ht', hP⟩ := spec_exists_ok
      (hec_seconds_spec j₁ 0#i64 (by omega) (by simp))
    rw [h0] at hP
    rw [ht', IScalar.eq_of_val_eq (show t'.val = t.val by rw [hP, ht, h₁]; ring)]
  · obtain ⟨r, hr, hP⟩ := spec_exists_ok (split_spec t true)
    rw [hr]
    have := hP.1 ⟨rfl, by omega⟩
    obtain ⟨r1, r2⟩ := r
    rw [IScalar.eq_of_val_eq (show r1.val = j.val by simp only at this; omega),
      IScalar.eq_of_val_eq (show r2.val = (86400#i64).val by simp only at this; omega)]
  · obtain ⟨r, hr, hP⟩ := spec_exists_ok (split_spec t false)
    rw [hr]
    have := hP.2 (by simp)
    obtain ⟨r1, r2⟩ := r
    rw [IScalar.eq_of_val_eq (show r1.val = j₁.val by simp only at this; omega),
      IScalar.eq_of_val_eq (show r2.val = (0#i64).val by simp only at this; omega)]

/-- H7 [H] **Cross-engine agreement**: on every valid date, the `fast-hdf` `days_from_civil`
    (`i32`/`u8` inputs) and the `fast-dss` `days_from_civil` (`i64`/`u32` inputs) both succeed
    and return the SAME day count. -/
theorem hdf_days_from_civil_agrees (y : I32) (m d : U8) (y' : I64) (m' d' : U32)
    (hy : y'.val = y.val) (hm : m'.val = m.val) (hd : d'.val = d.val)
    (h : ValidDate y.val m.val d.val) :
    hdf_civil.days_from_civil y m d ⦃ z => time.days_from_civil y' m' d' = ok z ⦄ := by
  obtain ⟨y1, y2, m1, m2, d1, d2⟩ := h
  have := monthLength_le y.val m.val
  apply WP.spec_mono (hdf_dfc_spec y m d (by omega))
  intro z hz
  obtain ⟨w, hw, hP⟩ := spec_exists_ok
    (time_dfc_spec y' m' d' (by omega) (by omega) (by omega))
  rw [hw, IScalar.eq_of_val_eq (show w.val = z.val by rw [hP, hz, hy, hm, hd])]

/-- H8 [H] **Hinnant round trip** (`fast-hdf`): `civil_from_days ∘ days_from_civil` is the
    identity on valid dates of years `0001..=9999`, with no panic in either direction. -/
theorem hdf_civil_from_days_days_from_civil (y : I32) (m d : U8)
    (h : ValidDate y.val m.val d.val) :
    hdf_civil.days_from_civil y m d
    ⦃ z => InDayRange z.val ∧
        hdf_civil.civil_from_days z ⦃ r => r.1.val = y.val ∧ r.2.1 = m ∧ r.2.2 = d ⦄ ⦄ := by
  have hv := h
  obtain ⟨y1, y2, m1, m2, d1, d2⟩ := h
  apply WP.spec_mono (hdf_dfc_spec y m d (by omega))
  intro z hz
  have hr := Hinnant.dfc_range _ _ _ hv
  rw [← hz] at hr
  refine ⟨hr, ?_⟩
  apply WP.spec_mono (hdf_cfd_spec z (inDayRange_bounds _ hr))
  intro r hP
  obtain ⟨a, b, c⟩ := Hinnant.cfd_dfc _ _ _ hv
  rw [hz, a, b, c] at hP
  obtain ⟨e1, e2, e3⟩ := hP
  exact ⟨e1, UScalar.eq_of_val_eq (by exact_mod_cast e2), UScalar.eq_of_val_eq (by exact_mod_cast e3)⟩

/-- H9 [H] **Gregorian leap rule** (`fast-hdf` `leap`): for EVERY `i32` year, `leap y` never
    panics and is `true` exactly on Gregorian leap years. -/
theorem leap_spec (y : I32) :
    hdf_civil.leap y ⦃ b => (b = true ↔ IsLeapYear y.val) ⦄ := by
  unfold hdf_civil.leap IsLeapYear
  have t4 : y.val.tmod 4 = 0 ↔ y.val % 4 = 0 := by
    rw [← Int.dvd_iff_tmod_eq_zero, Int.dvd_iff_emod_eq_zero]
  have t100 : y.val.tmod 100 = 0 ↔ y.val % 100 = 0 := by
    rw [← Int.dvd_iff_tmod_eq_zero, Int.dvd_iff_emod_eq_zero]
  have t400 : y.val.tmod 400 = 0 ↔ y.val % 400 = 0 := by
    rw [← Int.dvd_iff_tmod_eq_zero, Int.dvd_iff_emod_eq_zero]
  step*

/-- H10 [H] **Month lengths** (`fast-hdf` `days_in_month`): for every `i32` year and month
    `1..=12`, the result is the Gregorian month length (29 for February exactly in leap years). -/
theorem days_in_month_spec (y : I32) (m : U8) (hm : 1 ≤ m.val ∧ m.val ≤ 12) :
    hdf_civil.days_in_month y m ⦃ r => (r.val : Int) = monthLength y.val m.val ⦄ := by
  have hl := leap_spec y
  unfold hdf_civil.days_in_month monthLength
  obtain ⟨h1, h2⟩ := hm
  split
  case h_12 =>
    rename_i _ n1 n3 n5 n7 n8 n10 n12 n4 n6 n9 n11
    have hv : m.val = 2 := by
      by_contra hne
      have : m.val = 1 ∨ m.val = 3 ∨ m.val = 4 ∨ m.val = 5 ∨ m.val = 6 ∨ m.val = 7 ∨
          m.val = 8 ∨ m.val = 9 ∨ m.val = 10 ∨ m.val = 11 ∨ m.val = 12 := by omega
      rcases this with h|h|h|h|h|h|h|h|h|h|h
      · exact n1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact n3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact n4 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact n5 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact n6 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact n7 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact n8 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact n9 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact n10 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact n11 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      · exact n12 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    apply WP.spec_bind hl
    intro b hb
    simp only [hv, Nat.cast_ofNat, ite_true]
    cases b
    · have : ¬ IsLeapYear y.val := fun h => absurd (hb.mpr h) (by simp)
      simp only [this, ite_false, Bool.false_eq_true, WP.spec_ok]; rfl
    · have : IsLeapYear y.val := hb.mp rfl
      simp only [this, ite_true, WP.spec_ok]; rfl
  all_goals (simp only [WP.spec_ok]; rfl)

/-- H11 [H] **Millisecond timestamp, exact value** (`fast-hdf` `CivilTimestamp::ms_since_epoch`):
    on every valid timestamp it never overflows `i64` and equals
    `days * 86_400_000 + ((h * 3600 + mi * 60 + s) * 1000 + ms)`, `days` being the extracted
    `days_from_civil` of its date. -/
theorem ms_since_epoch_spec (t : hdf_civil.CivilTimestamp) (h : ValidTimestamp t) :
    hdf_civil.CivilTimestamp.ms_since_epoch t
    ⦃ ms => hdf_civil.days_from_civil t.year t.month t.day
      ⦃ z => ms.val = z.val * 86400000 +
          ((t.hour.val * 3600 + t.minute.val * 60 + t.second.val) * 1000 + t.millisecond.val) ⦄ ⦄ := by
  obtain ⟨hv, hh, hmi, hs, hms⟩ := h
  have hr := Hinnant.dfc_range _ _ _ hv
  obtain ⟨y1, y2, m1, m2, d1, d2⟩ := hv
  have hdfc := hdf_dfc_spec t.year t.month t.day (by omega)
  unfold hdf_civil.CivilTimestamp.ms_since_epoch
  simp only [MS_PER_DAY_eq]
  apply WP.spec_bind hdfc
  intro z hz
  rw [← hz] at hr
  have hb := inDayRange_bounds _ hr
  step*
  apply WP.spec_mono hdfc
  intro z' hz'
  rw [← hz] at hz'
  rw [hz']
  simp only [*]
  ring

/-- H12 [H] **Millisecond timestamp round trip** (`fast-hdf`): the integer core of
    `from_ms_since_epoch` (`div_euclid` / `rem_euclid` by `86_400_000`, the extracted
    `civil_from_days`, and the field split) recovers every field of every valid timestamp. -/
theorem ms_since_epoch_roundtrip (t : hdf_civil.CivilTimestamp) (h : ValidTimestamp t) :
    hdf_civil.CivilTimestamp.ms_since_epoch t
    ⦃ ms => (∃ z : I64, z.val = ms.val / 86400000 ∧
          hdf_civil.civil_from_days z
            ⦃ r => r.1.val = t.year.val ∧ r.2.1 = t.month ∧ r.2.2 = t.day ⦄) ∧
        ms.val % 86400000 / 3600000 = t.hour.val ∧
        ms.val % 86400000 / 60000 % 60 = t.minute.val ∧
        ms.val % 86400000 / 1000 % 60 = t.second.val ∧
        ms.val % 86400000 % 1000 = t.millisecond.val ⦄ := by
  have hv := h.1
  obtain ⟨-, hh, hmi, hs, hms⟩ := id h
  obtain ⟨y1, y2, m1, m2, d1, d2⟩ := id hv
  obtain ⟨z, hz, hzP⟩ := spec_exists_ok (hdf_dfc_spec t.year t.month t.day (by omega))
  obtain ⟨hr, hc⟩ := spec_of_eq_ok (hdf_civil_from_days_days_from_civil _ _ _ h.1) hz
  apply WP.spec_mono (ms_since_epoch_spec t h)
  intro ms hm
  have hm' := spec_of_eq_ok hm hz
  refine ⟨⟨z, by omega, hc⟩, by omega, by omega, by omega, by omega⟩

/-- H13 [H] **Millisecond timestamp strict order isomorphism** (`fast-hdf`): on valid timestamps,
    lexicographic field order and `ms_since_epoch` order coincide exactly. -/
theorem ms_since_epoch_strict_mono (a b : hdf_civil.CivilTimestamp) (ma mb : I64)
    (ha : ValidTimestamp a) (hb : ValidTimestamp b)
    (ea : hdf_civil.CivilTimestamp.ms_since_epoch a = ok ma)
    (eb : hdf_civil.CivilTimestamp.ms_since_epoch b = ok mb) :
    TimestampLt a b ↔ ma.val < mb.val := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ah, ami, asec, ams⟩ := id ha
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, bh, bmi, bsec, bms⟩ := id hb
  obtain ⟨za, eza, hza⟩ := spec_exists_ok (hdf_dfc_spec a.year a.month a.day (by omega))
  obtain ⟨zb, ezb, hzb⟩ := spec_exists_ok (hdf_dfc_spec b.year b.month b.day (by omega))
  have hma := ms_since_epoch_spec a ha
  rw [ea, WP.spec_ok, eza, WP.spec_ok] at hma
  have hmb := ms_since_epoch_spec b hb
  rw [eb, WP.spec_ok, ezb, WP.spec_ok] at hmb
  have iff1 := Hinnant.dfc_lt_iff _ _ _ _ _ _ ⟨a3, a4, a5, a6⟩ ⟨b3, b4, b5, b6⟩
  have inj := Hinnant.dfc_inj a.year.val a.month.val a.day.val b.year.val b.month.val b.day.val
    ⟨a3, a4, a5, a6⟩ ⟨b3, b4, b5, b6⟩
  rw [← hza, ← hzb] at iff1 inj
  unfold TimestampLt
  rw [iff1]
  constructor
  · rintro (h | ⟨e1, e2, e3, h⟩)
    · omega
    · have : za.val = zb.val := by rw [hza, hzb, e1, e2, e3]
      omega
  · intro hlt
    by_cases hd : za.val < zb.val
    · exact Or.inl hd
    · right
      have heq : za.val = zb.val := by omega
      obtain ⟨e1, e2, e3⟩ := inj heq
      refine ⟨e1, by exact_mod_cast e2, by exact_mod_cast e3, ?_⟩
      omega

end FloodLeanCalendarHinnant
