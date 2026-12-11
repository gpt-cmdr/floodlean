module
public import Mathlib.Tactic.IntervalCases
public import FloodLeanCalendarHinnant.Spec.CalendarHinnant

/-! Proof plan — `Hinnant` exact-integer model (`L1-code` support layer, Lean `v4.36.0`)
Strategy: restate Howard Hinnant's `days_from_civil` (`dfc`) and `civil_from_days`
(`cfdY`/`cfdM`/`cfdD`) over `Int`, exactly in the shape both extracted Rust bodies have (Part B
of `Proof/CalendarHinnant.lean` proves that shape equality per function). Prove: (1) the era
decomposition — every `doe ∈ [0, 146096]` is `base yoe + doy` with `yoe ≤ 399`, `doy ≤ 365`
(`exists_rep`) and Hinnant's year formula recovers `yoe` (`yoe_fwd`, 400 cases by
`interval_cases` + `omega`); (2) the closed form `dfc y m d = J y + cum y m + d - 1` with
`J y = F (y-1) + 306 - 719468` and `F y = 365y + y/4 - y/100 + y/400` (`dfc_eq`, `F_step`);
(3) strict monotonicity and injectivity on valid dates (`dfc_strict_mono`, `dfc_lt_iff`,
`dfc_inj`) and the range `J 1 = minDay`, `J 10000 = maxDay + 1` (`dfc_range`); (4) decoding
(`cfd_dec`, `month_dec`, `cfd_month_day`, `cfd_spec`) and the round trip by injectivity
(`cfd_dfc`). Everything is linear integer arithmetic with literal divisors (`omega`).
Lemmas: `yoe_fwd` · `month_fwd` · `exists_year` · `base_step` · `exists_rep` · `F_step` ·
`F_mono_nat` · `J_mono` · `J_succ` · `dfc_eq` · `cum_ml` · `cum_step` · `cum_mono` · `cum_lt` ·
`dfc_lo` · `dfc_hi` · `dfc_strict_mono` · `dfc_lt_iff` · `dfc_inj` · `J_one` · `J_10000` ·
`dfc_range` · `month_dec` · `cfdDoe_bounds` · `cfd_dec` · `dfc_of` · `cfd_month_day` ·
`cfd_spec` · `cfd_dfc` (all proved; 0 `sorry`)
first_unjustified_step: none within this file (pure `Int` mathematics, kernel-checked); the link
to the Rust code is the shape equality proved in `Proof/CalendarHinnant.lean` Part B, whose own
first unjustified step is the trusted Charon/Aeneas translation and the five `core` models.
-/

@[expose] public section

namespace FloodLeanCalendarHinnant.Hinnant

/-- Days in the Hinnant (March-based) years `0..yoe-1` of an era. -/
def base (yoe : Int) : Int := 365 * yoe + yoe / 4 - yoe / 100

/-- The March-based year `yoe` of an era contains a Feb 29 (its civil year `yoe + 1` is leap). -/
def leapc (yoe : Int) : Prop := (yoe + 1) % 4 = 0 ∧ ((yoe + 1) % 100 ≠ 0 ∨ yoe = 399)

instance (yoe : Int) : Decidable (leapc yoe) := by unfold leapc; infer_instance

theorem yoe_fwd (yoe doy : Int) (h0 : 0 ≤ yoe) (h1 : yoe ≤ 399) (hd : 0 ≤ doy) (hd2 : doy ≤ 365)
    (hl : doy = 365 → leapc yoe) :
    (base yoe + doy - (base yoe + doy) / 1460 + (base yoe + doy) / 36524
      - (base yoe + doy) / 146096) / 365 = yoe := by
  unfold leapc at hl; unfold base
  interval_cases yoe <;> omega

theorem month_fwd (mp k : Int) (h0 : 0 ≤ mp) (h1 : mp ≤ 11) (hk : 0 ≤ k)
    (hlen : k < (if mp = 11 then 29 else if mp = 1 ∨ mp = 3 ∨ mp = 6 ∨ mp = 8 then 30 else 31)) :
    (5 * ((153 * mp + 2) / 5 + k) + 2) / 153 = mp := by
  have : mp = 0 ∨ mp = 1 ∨ mp = 2 ∨ mp = 3 ∨ mp = 4 ∨ mp = 5 ∨ mp = 6 ∨ mp = 7 ∨ mp = 8 ∨
      mp = 9 ∨ mp = 10 ∨ mp = 11 := by omega
  rcases this with h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp at hlen <;> omega

theorem exists_year (doe : Int) (h0 : 0 ≤ doe) :
    ∃ n : Nat, n ≤ 399 ∧ base (n : Int) ≤ doe ∧ (doe < base ((n : Int) + 1) ∨ n = 399) := by
  classical
  have hex : ∃ n : Nat, doe < base ((n : Int) + 1) ∨ n = 399 := ⟨399, Or.inr rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inr rfl), ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; simp [base]; omega
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    simp only [not_or] at this
    have e : ((Nat.find hex - 1 : Nat) : Int) + 1 = ((Nat.find hex : Nat) : Int) := by omega
    rw [e] at this; omega

theorem div4_step (n : Int) : (n + 1) / 4 - n / 4 = if (n + 1) % 4 = 0 then 1 else 0 := by
  split <;> omega

theorem div100_step (n : Int) : (n + 1) / 100 - n / 100 = if (n + 1) % 100 = 0 then 1 else 0 := by
  split <;> omega

/-- One March-based year of an era is 365 days, plus one when it holds a Feb 29. -/
theorem base_step (n : Int) (h0 : 0 ≤ n) (h1 : n ≤ 398) :
    base (n + 1) - base n = if leapc n then 366 else 365 := by
  have a := div4_step n; have b := div100_step n
  unfold base leapc
  split <;> split at a <;> split at b <;> omega

/-- Every day of an era is `base y + doy` for a March-based year `y` and a day-of-year `doy`. -/
theorem exists_rep (doe : Int) (h0 : 0 ≤ doe) (h1 : doe ≤ 146096) :
    ∃ y doy, 0 ≤ y ∧ y ≤ 399 ∧ 0 ≤ doy ∧ doy ≤ 365 ∧ (doy = 365 → leapc y) ∧ doe = base y + doy := by
  obtain ⟨n, hle, hb, hn⟩ := exists_year doe h0
  refine ⟨n, doe - base n, by omega, by omega, by omega, ?_, ?_, by omega⟩
  · by_cases h399 : n = 399
    · subst h399; norm_num [base] at hb ⊢; omega
    · have hn' : doe < base ((n : Int) + 1) := by rcases hn with hn | hn <;> [exact hn; omega]
      have hs := base_step n (by omega) (by omega)
      split at hs <;> omega
  · intro h365
    by_cases h399 : n = 399
    · subst h399; unfold leapc; omega
    · have hn' : doe < base ((n : Int) + 1) := by rcases hn with hn | hn <;> [exact hn; omega]
      have hs := base_step n (by omega) (by omega)
      split at hs
      · assumption
      · omega

/-! ### Exact-integer model of Hinnant's two functions (both shipping modules have this shape) -/

/-- `days_from_civil` over `Int` (Rust `/`, `%` agree with `Int./`, `Int.%` on the operands
that occur, which are nonnegative; `div_euclid` is `Int./`). -/
def dfc (y m d : Int) : Int :=
  (if m ≤ 2 then y - 1 else y) / 400 * 146097 +
    (((if m ≤ 2 then y - 1 else y) - (if m ≤ 2 then y - 1 else y) / 400 * 400) * 365 +
      ((if m ≤ 2 then y - 1 else y) - (if m ≤ 2 then y - 1 else y) / 400 * 400) / 4 -
      ((if m ≤ 2 then y - 1 else y) - (if m ≤ 2 then y - 1 else y) / 400 * 400) / 100 +
      ((153 * ((m + 9) % 12) + 2) / 5 + d - 1)) - 719468

def yoeOf (doe : Int) : Int := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
def mpOf (doy : Int) : Int := (5 * doy + 2) / 153
def mOf (mp : Int) : Int := if mp < 10 then mp + 3 else mp - 9

/-- `civil_from_days` over `Int`, as components. -/
def cfdEra (z : Int) : Int := (z + 719468) / 146097
def cfdDoe (z : Int) : Int := z + 719468 - cfdEra z * 146097
def cfdDoy (z : Int) : Int := cfdDoe z - (365 * yoeOf (cfdDoe z) + yoeOf (cfdDoe z) / 4 - yoeOf (cfdDoe z) / 100)
def cfdM (z : Int) : Int := mOf (mpOf (cfdDoy z))
def cfdD (z : Int) : Int := cfdDoy z - (153 * mpOf (cfdDoy z) + 2) / 5 + 1
def cfdY (z : Int) : Int := yoeOf (cfdDoe z) + cfdEra z * 400 + (if cfdM z ≤ 2 then 1 else 0)

/-! ### Closed form and calendar order -/

def F (y : Int) : Int := 365 * y + y / 4 - y / 100 + y / 400

/-- Day count of January 1 of year `y`. -/
def J (y : Int) : Int := F (y - 1) + 306 - 719468

/-- Days of year `y` before month `m` (January-based). -/
def cum (y m : Int) : Int :=
  if m = 1 then 0 else if m = 2 then 31 else
  (if IsLeapYear y then 1 else 0) + (59 + (153 * (m - 3) + 2) / 5)

theorem F_step (y : Int) : F y - F (y - 1) = if IsLeapYear y then 366 else 365 := by
  have a := div4_step (y - 1); have b := div100_step (y - 1)
  have c : y / 400 - (y - 1) / 400 = if y % 400 = 0 then 1 else 0 := by split <;> omega
  simp only [sub_add_cancel] at a b
  unfold F IsLeapYear
  split <;> split at a <;> split at b <;> split at c <;> omega

theorem F_mono_nat (a : Int) (n : Nat) : F a + 365 * n ≤ F (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := F_step (a + (n : Int) + 1)
    simp only [add_sub_cancel_right] at this
    push_cast
    rw [show a + ((n : Int) + 1) = a + n + 1 by ring]
    split at this <;> omega

theorem J_mono {a b : Int} (h : a ≤ b) : J a + 365 * (b - a) ≤ J b := by
  have := F_mono_nat (a - 1) (b - a).toNat
  have e : (((b - a).toNat : Nat) : Int) = b - a := Int.toNat_of_nonneg (by omega)
  rw [e] at this
  unfold J; rw [show a - 1 + (b - a) = b - 1 by ring] at this; omega

theorem J_succ (y : Int) : J (y + 1) = J y + (if IsLeapYear y then 366 else 365) := by
  have := F_step y; unfold J; simp only [add_sub_cancel_right]; omega

theorem dfc_eq (y m d : Int) (h1 : 1 ≤ m) (h2 : m ≤ 12) : dfc y m d = J y + cum y m + d - 1 := by
  have hs := F_step y
  unfold dfc J cum F at *
  by_cases hm : m ≤ 2
  · simp only [hm, ite_true]
    have : m = 1 ∨ m = 2 := by omega
    rcases this with h | h <;> subst h <;> simp <;> omega
  · simp only [hm, ite_false]
    have : ¬ m = 1 := by omega
    have : ¬ m = 2 := by omega
    simp only [*, ite_false]
    split at hs <;> simp only [*, ite_true, ite_false] <;> omega

theorem cum_ml (y m : Int) (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    cum y m + monthLength y m ≤ 365 + (if IsLeapYear y then 1 else 0) := by
  unfold cum monthLength
  interval_cases m <;> split_ifs <;> omega

theorem cum_step (y m : Int) (h1 : 1 ≤ m) (h2 : m ≤ 11) :
    cum y (m + 1) = cum y m + monthLength y m := by
  unfold cum monthLength
  interval_cases m <;> split_ifs <;> omega

theorem cum_mono (y a b : Int) (h : a ≤ b) : cum y a ≤ cum y b := by
  unfold cum
  split_ifs <;> omega

theorem cum_lt (y m₁ m₂ : Int) (h1 : 1 ≤ m₁) (h2 : m₂ ≤ 12) (h : m₁ < m₂) :
    cum y m₁ + monthLength y m₁ ≤ cum y m₂ := by
  rw [← cum_step y m₁ h1 (by omega)]
  exact cum_mono y _ _ (by omega)

theorem dfc_lo (y m d : Int) (h1 : 1 ≤ m) (h2 : m ≤ 12) (hd : 1 ≤ d) : J y ≤ dfc y m d := by
  rw [dfc_eq y m d h1 h2]
  have : 0 ≤ cum y m := by unfold cum; interval_cases m <;> split_ifs <;> omega
  omega

theorem dfc_hi (y m d : Int) (h1 : 1 ≤ m) (h2 : m ≤ 12) (hd : d ≤ monthLength y m) :
    dfc y m d < J (y + 1) := by
  rw [dfc_eq y m d h1 h2, J_succ]
  have := cum_ml y m h1 h2
  split at this <;> simp only [*, ite_true, ite_false] <;> omega

theorem dfc_strict_mono (y₁ m₁ d₁ y₂ m₂ d₂ : Int)
    (h₁ : 1 ≤ m₁ ∧ m₁ ≤ 12 ∧ 1 ≤ d₁ ∧ d₁ ≤ monthLength y₁ m₁)
    (h₂ : 1 ≤ m₂ ∧ m₂ ≤ 12 ∧ 1 ≤ d₂ ∧ d₂ ≤ monthLength y₂ m₂)
    (h : DateLt y₁ m₁ d₁ y₂ m₂ d₂) : dfc y₁ m₁ d₁ < dfc y₂ m₂ d₂ := by
  obtain ⟨a1, a2, a3, a4⟩ := h₁
  obtain ⟨b1, b2, b3, b4⟩ := h₂
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · have x := dfc_hi y₁ m₁ d₁ a1 a2 a4
    have y := dfc_lo y₂ m₂ d₂ b1 b2 b3
    have z := J_mono (show y₁ + 1 ≤ y₂ by omega)
    omega
  · rw [dfc_eq _ _ _ a1 a2, dfc_eq _ _ _ b1 b2]
    have := cum_lt y₁ m₁ m₂ a1 b2 h
    omega
  · rw [dfc_eq _ _ _ a1 a2, dfc_eq _ _ _ b1 b2]; omega

theorem dfc_lt_iff (y₁ m₁ d₁ y₂ m₂ d₂ : Int)
    (h₁ : 1 ≤ m₁ ∧ m₁ ≤ 12 ∧ 1 ≤ d₁ ∧ d₁ ≤ monthLength y₁ m₁)
    (h₂ : 1 ≤ m₂ ∧ m₂ ≤ 12 ∧ 1 ≤ d₂ ∧ d₂ ≤ monthLength y₂ m₂) :
    DateLt y₁ m₁ d₁ y₂ m₂ d₂ ↔ dfc y₁ m₁ d₁ < dfc y₂ m₂ d₂ := by
  constructor
  · exact dfc_strict_mono _ _ _ _ _ _ h₁ h₂
  · intro hlt
    by_contra hn
    have : (y₁ = y₂ ∧ m₁ = m₂ ∧ d₁ = d₂) ∨ DateLt y₂ m₂ d₂ y₁ m₁ d₁ := by
      unfold DateLt at hn ⊢; omega
    rcases this with ⟨rfl, rfl, rfl⟩ | h
    · omega
    · have := dfc_strict_mono _ _ _ _ _ _ h₂ h₁ h; omega

theorem dfc_inj (y₁ m₁ d₁ y₂ m₂ d₂ : Int)
    (h₁ : 1 ≤ m₁ ∧ m₁ ≤ 12 ∧ 1 ≤ d₁ ∧ d₁ ≤ monthLength y₁ m₁)
    (h₂ : 1 ≤ m₂ ∧ m₂ ≤ 12 ∧ 1 ≤ d₂ ∧ d₂ ≤ monthLength y₂ m₂)
    (h : dfc y₁ m₁ d₁ = dfc y₂ m₂ d₂) : y₁ = y₂ ∧ m₁ = m₂ ∧ d₁ = d₂ := by
  by_contra hn
  have : DateLt y₁ m₁ d₁ y₂ m₂ d₂ ∨ DateLt y₂ m₂ d₂ y₁ m₁ d₁ := by unfold DateLt; omega
  rcases this with h' | h'
  · have := dfc_strict_mono _ _ _ _ _ _ h₁ h₂ h'; omega
  · have := dfc_strict_mono _ _ _ _ _ _ h₂ h₁ h'; omega

theorem J_one : J 1 = minDay := by norm_num [J, F, minDay]
theorem J_10000 : J 10000 = maxDay + 1 := by norm_num [J, F, maxDay]

theorem dfc_range (y m d : Int) (h : ValidDate y m d) : InDayRange (dfc y m d) := by
  obtain ⟨y1, y2, m1, m2, d1, d2⟩ := h
  have lo := dfc_lo y m d m1 m2 d1
  have hi := dfc_hi y m d m1 m2 d2
  have a := J_mono (show 1 ≤ y by omega)
  have b := J_mono (show y + 1 ≤ 10000 by omega)
  rw [J_one] at a; rw [J_10000] at b
  unfold InDayRange; omega

/-! ### Decoding (`civil_from_days`) -/

theorem month_dec (doy : Int) (h0 : 0 ≤ doy) (h1 : doy ≤ 365) :
    0 ≤ mpOf doy ∧ mpOf doy ≤ 11 ∧ 0 ≤ doy - (153 * mpOf doy + 2) / 5 ∧
    doy - (153 * mpOf doy + 2) / 5 <
      (if mpOf doy = 11 then (if doy = 365 then 29 else 28)
       else if mpOf doy = 1 ∨ mpOf doy = 3 ∨ mpOf doy = 6 ∨ mpOf doy = 8 then 30 else 31) := by
  unfold mpOf
  have : (5 * doy + 2) / 153 = 0 ∨ (5 * doy + 2) / 153 = 1 ∨ (5 * doy + 2) / 153 = 2 ∨
      (5 * doy + 2) / 153 = 3 ∨ (5 * doy + 2) / 153 = 4 ∨ (5 * doy + 2) / 153 = 5 ∨
      (5 * doy + 2) / 153 = 6 ∨ (5 * doy + 2) / 153 = 7 ∨ (5 * doy + 2) / 153 = 8 ∨
      (5 * doy + 2) / 153 = 9 ∨ (5 * doy + 2) / 153 = 10 ∨ (5 * doy + 2) / 153 = 11 := by omega
  rcases this with h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> simp <;> (try split_ifs) <;> omega

theorem cfdDoe_bounds (z : Int) : 0 ≤ cfdDoe z ∧ cfdDoe z ≤ 146096 := by
  unfold cfdDoe cfdEra; omega

/-- The decoded March-based year, day of year and leap flag. -/
theorem cfd_dec (z : Int) :
    0 ≤ yoeOf (cfdDoe z) ∧ yoeOf (cfdDoe z) ≤ 399 ∧ 0 ≤ cfdDoy z ∧ cfdDoy z ≤ 365 ∧
    (cfdDoy z = 365 → leapc (yoeOf (cfdDoe z))) ∧
    cfdDoe z = base (yoeOf (cfdDoe z)) + cfdDoy z := by
  obtain ⟨b0, b1⟩ := cfdDoe_bounds z
  obtain ⟨y, doy, y0, y1, d0, d1, hl, he⟩ := exists_rep (cfdDoe z) b0 b1
  have hy : yoeOf (cfdDoe z) = y := by rw [he]; exact yoe_fwd y doy y0 y1 d0 d1 hl
  have hd : cfdDoy z = doy := by unfold cfdDoy; rw [hy]; unfold base at he; omega
  rw [hy, hd]; exact ⟨y0, y1, d0, d1, hl, he⟩

theorem dfc_of (y m d y' : Int) (hy : (if m ≤ 2 then y - 1 else y) = y') :
    dfc y m d = y' / 400 * 146097 + ((y' - y' / 400 * 400) * 365 + (y' - y' / 400 * 400) / 4 -
      (y' - y' / 400 * 400) / 100 + ((153 * ((m + 9) % 12) + 2) / 5 + d - 1)) - 719468 := by
  unfold dfc; rw [hy]

theorem cfd_month_day (z : Int) :
    1 ≤ cfdM z ∧ cfdM z ≤ 12 ∧ 1 ≤ cfdD z ∧ cfdD z ≤ monthLength (cfdY z) (cfdM z) ∧
    dfc (cfdY z) (cfdM z) (cfdD z) = z := by
  obtain ⟨y0, y1, d0, d1, hl, he⟩ := cfd_dec z
  obtain ⟨m0, m1, k0, k1⟩ := month_dec (cfdDoy z) d0 d1
  have hz : z = cfdEra z * 146097 + cfdDoe z - 719468 := by unfold cfdDoe; ring
  unfold cfdY cfdM cfdD
  generalize cfdDoe z = doe at *
  generalize cfdDoy z = doy at *
  generalize yoeOf doe = Y at *
  generalize cfdEra z = era at *
  generalize mpOf doy = mp at *
  unfold base at he
  have hM : (if mOf mp ≤ 2 then Y + era * 400 + (if mOf mp ≤ 2 then 1 else 0) - 1
      else Y + era * 400 + (if mOf mp ≤ 2 then 1 else 0)) = Y + era * 400 := by
    split_ifs <;> omega
  have hmod : (mOf mp + 9) % 12 = mp := by unfold mOf; split_ifs <;> omega
  have hera : (Y + era * 400) / 400 = era := by omega
  have hyoe : Y + era * 400 - era * 400 = Y := by ring
  refine ⟨?_, ?_, by omega, ?_, ?_⟩
  · unfold mOf; split_ifs <;> omega
  · unfold mOf; split_ifs <;> omega
  · unfold monthLength IsLeapYear mOf
    unfold leapc at hl
    split_ifs at k1 ⊢ <;> omega
  · rw [dfc_of _ _ _ _ hM, hera, hyoe, hmod]
    omega

theorem cfd_spec (z : Int) (hz : InDayRange z) :
    ValidDate (cfdY z) (cfdM z) (cfdD z) ∧ dfc (cfdY z) (cfdM z) (cfdD z) = z := by
  obtain ⟨m0, m1, d0, d1, he⟩ := cfd_month_day z
  refine ⟨⟨?_, ?_, m0, m1, d0, d1⟩, he⟩
  · by_contra h
    have hi := dfc_hi (cfdY z) _ _ m0 m1 d1
    have := J_mono (show cfdY z + 1 ≤ 1 by omega)
    rw [J_one] at this; unfold InDayRange at hz; omega
  · by_contra h
    have lo := dfc_lo (cfdY z) _ _ m0 m1 d0
    have := J_mono (show 10000 ≤ cfdY z by omega)
    rw [J_10000] at this; unfold InDayRange at hz; omega

/-- Round trip date -> days -> date, from injectivity. -/
theorem cfd_dfc (y m d : Int) (h : ValidDate y m d) :
    cfdY (dfc y m d) = y ∧ cfdM (dfc y m d) = m ∧ cfdD (dfc y m d) = d := by
  obtain ⟨hv, he⟩ := cfd_spec _ (dfc_range y m d h)
  obtain ⟨_, _, a1, a2, a3, a4⟩ := hv
  obtain ⟨_, _, b1, b2, b3, b4⟩ := h
  exact dfc_inj _ _ _ _ _ _ ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ he

end FloodLeanCalendarHinnant.Hinnant
