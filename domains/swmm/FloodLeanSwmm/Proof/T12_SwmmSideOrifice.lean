module

public import FloodLeanSwmm.Spec.T12_SwmmSideOrifice
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! T12 prover file for `SwmmSideOrifice`: EPA SWMM side-orifice crown transition blend
(blend proposed by `@cbuahin` in a comment on `USEPA/Stormwater-Management-Model#248`,
`src/solver/link.c`). Leaf lemmas first, then the frozen statements under their frozen names. -/

@[expose] public section

noncomputable section

namespace FloodLeanSwmm.SwmmSideOrifice

-- ---- leaf lemmas

private lemma continuousOn_union_closed {f : ℝ → ℝ} {s t : Set ℝ}
    (hs : IsClosed s) (ht : IsClosed t)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) :
    ContinuousOn f (s ∪ t) := by
  intro x hx
  rw [ContinuousWithinAt, nhdsWithin_union]
  rcases hx with hxs | hxt
  · by_cases hxt : x ∈ t
    · exact Filter.Tendsto.sup (hfs x hxs) (hft x hxt)
    · have hbot : nhdsWithin x t = ⊥ := by
        apply Filter.not_neBot.mp
        rw [← mem_closure_iff_nhdsWithin_neBot, ht.closure_eq]
        exact hxt
      rw [hbot, sup_bot_eq]
      exact hfs x hxs
  · by_cases hxs : x ∈ s
    · exact Filter.Tendsto.sup (hfs x hxs) (hft x hxt)
    · have hbot : nhdsWithin x s = ⊥ := by
        apply Filter.not_neBot.mp
        rw [← mem_closure_iff_nhdsWithin_neBot, hs.closure_eq]
        exact hxs
      rw [hbot, bot_sup_eq]
      exact hft x hxt

private lemma strictMonoOn_union_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : StrictMonoOn f (Set.Icc a b)) (h2 : StrictMonoOn f (Set.Ici b)) :
    StrictMonoOn f (Set.Ici a) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · exact h1 ⟨hx, hxb⟩ ⟨hy, hyb⟩ hxy
    · have hby : b < y := lt_of_not_ge hyb
      by_cases hx_eq : x = b
      · subst hx_eq
        exact h2 le_rfl (le_of_lt hby) hby
      · have hxb' : x < b := lt_of_le_of_ne hxb hx_eq
        exact lt_trans (h1 ⟨hx, hxb⟩ ⟨hab, le_rfl⟩ hxb') (h2 le_rfl (le_of_lt hby) hby)
  · have hbx : b < x := lt_of_not_ge hxb
    exact h2 (le_of_lt hbx) (le_of_lt (lt_trans hbx hxy)) hxy

private lemma strictMonoOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictMonoOn f (Set.Icc a b)) (h2 : StrictMonoOn f (Set.Icc b c)) :
    StrictMonoOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · have hby : b < y := lt_of_not_ge hyb
      by_cases hx_eq : x = b
      · subst hx_eq
        exact h2 ⟨le_rfl, hbc⟩ ⟨le_of_lt hby, hy.2⟩ hby
      · have hxb' : x < b := lt_of_le_of_ne hxb hx_eq
        exact lt_trans (h1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb')
          (h2 ⟨le_rfl, hbc⟩ ⟨le_of_lt hby, hy.2⟩ hby)
  · have hbx : b < x := lt_of_not_ge hxb
    exact h2 ⟨le_of_lt hbx, hx.2⟩ ⟨le_of_lt (lt_trans hbx hxy), hy.2⟩ hxy

private lemma antitoneOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : AntitoneOn f (Set.Icc a b)) (h2 : AntitoneOn f (Set.Icc b c)) :
    AntitoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · have hby : b ≤ y := le_of_not_ge hyb
      exact le_trans (h2 ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby)
        (h1 ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb)
  · have hbx : b ≤ x := le_of_not_ge hxb
    exact h2 ⟨hbx, hx.2⟩ ⟨le_trans hbx hxy, hy.2⟩ hxy

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x ∧ 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hsubo : Set.Ioo x y ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy (hcont.mono hsub)
    (fun z hz => (hderiv z (hsubo hz)).1)
  have hpos : 0 < f' c := (hderiv c (hsubo hc)).2
  have hdiff : 0 < y - x := sub_pos.mpr hxy
  have hq : 0 < (f y - f x) / (y - x) := hslope ▸ hpos
  linarith [(div_pos_iff_of_pos_right hdiff).mp hq]

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x ∧ f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
    have hsubo : Set.Ioo x y ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt (hcont.mono hsub)
      (fun z hz => (hderiv z (hsubo hz)).1)
    have hnonpos : f' c ≤ 0 := (hderiv c (hsubo hc)).2
    have hdiff : 0 < y - x := sub_pos.mpr hlt
    have hq : (f y - f x) / (y - x) ≤ 0 := hslope ▸ hnonpos
    have hmul : f y - f x ≤ 0 := by
      have h1 := mul_nonpos_of_nonpos_of_nonneg hq hdiff.le
      rwa [div_mul_cancel₀ _ hdiff.ne'] at h1
    linarith

/-- Self-contained derivative of `Real.sqrt` at any positive point. -/
private lemma hasDerivAt_real_sqrt {a : ℝ} (ha : 0 < a) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt a)) a := by
  have h := Real.hasDerivAt_rpow_const (x := a) (p := (1 / 2 : ℝ)) (Or.inl ha.ne')
  have hfun : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt :=
    funext fun x => (Real.sqrt_eq_rpow x).symm
  have hderiv : (1 / 2 : ℝ) * a ^ ((1 / 2 : ℝ) - 1) = 1 / (2 * Real.sqrt a) := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
    ring
  rwa [hfun, hderiv] at h

/-- Helper to pass from `HasDerivAt (f + g)` to `HasDerivAt (fun x => f x + g x)`. -/
private lemma hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x :=
  (hf.add hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

/-- Helper to pass from `HasDerivAt (f - g)` to `HasDerivAt (fun x => f x - g x)`. -/
private lemma hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x :=
  (hf.sub hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

/-- Helper to pass from `HasDerivAt (f * g)` to `HasDerivAt (fun x => f x * g x)`. -/
private lemma hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x :=
  (hf.mul hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

/-- Exact algebraic convexity inequality: for `r ≥ 1 / 2`, `1 - r^(3/2) ≤ (3/2) * (1 - r)`. -/
private lemma one_sub_rpow_three_halves_le {r : ℝ} (hr0 : 1 / 2 ≤ r) :
    1 - r ^ (3 / 2 : ℝ) ≤ (3 / 2) * (1 - r) := by
  have hr_nonneg : 0 ≤ r := by linarith
  have hlin_nonneg : 0 ≤ (3 * r - 1) / 2 := by linarith
  have hsq : ((3 * r - 1) / 2) ^ 2 ≤ (r ^ (3 / 2 : ℝ)) ^ 2 := by
    have hpow : (r ^ (3 / 2 : ℝ)) ^ 2 = r ^ 3 := by
      rw [← Real.rpow_natCast (r ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hr_nonneg]
      norm_num
    rw [hpow]
    have hdiff : r ^ 3 - ((3 * r - 1) / 2) ^ 2 = (4 * r - 1) * (r - 1) ^ 2 / 4 := by ring
    nlinarith [sq_nonneg (r - 1)]
  have hle : (3 * r - 1) / 2 ≤ r ^ (3 / 2 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hlin_nonneg, Real.sqrt_sq (Real.rpow_nonneg hr_nonneg _)] at h1
  linarith

/-- For `r ∈ (0, 1)`, `Q_weir 1 r` simplifies to `(1 / sqrt 2) * (1 - r^(3/2))^(77/200)`. -/
private lemma Q_weir_one_of_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Q_weir 1 r = (1 / Real.sqrt 2) * (1 - r ^ (3 / 2 : ℝ)) ^ villemonteExp := by
  unfold Q_weir sub
  have hnot0 : ¬ r ≤ 0 := not_le.mpr hr0
  have hnot1 : ¬ (1 : ℝ) ≤ r := not_le.mpr hr1
  simp [hnot0, hnot1]

/-- For `r ≤ 0`, `Q_weir 1 r = 1 / sqrt 2`. -/
private lemma Q_weir_one_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    Q_weir 1 r = 1 / Real.sqrt 2 := by
  unfold Q_weir sub
  simp [hr]

/-- For `r ≤ 1 / 2`, `Q_orif 1 r = 1 / sqrt 2`. -/
private lemma Q_orif_one_of_le_half {r : ℝ} (hr : r ≤ 1 / 2) :
    Q_orif 1 r = 1 / Real.sqrt 2 := by
  unfold Q_orif
  rw [max_eq_right hr]
  have hhalf : max (0 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
  rw [hhalf, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]

/-- For `r ∈ [1 / 2, 1]`, `Q_orif 1 r = sqrt (1 - r)`. -/
private lemma Q_orif_one_of_mem_Icc_half {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) :
    Q_orif 1 r = Real.sqrt (1 - r) := by
  unfold Q_orif
  rw [max_eq_left hr0, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - r)]

/-- Uniform upper bound on crown mismatch: `deltaQ r < 1 / 20` for all `r ∈ (0, 1)`. -/
private lemma deltaQ_lt_one_twentieth {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    deltaQ r < 1 / 20 := by
  rcases le_or_gt r (1 / 2) with hle | hgt
  · unfold deltaQ
    rw [Q_weir_one_of_mem_Ioo hr.1 hr.2, Q_orif_one_of_le_half hle]
    have hr32_pos : 0 < r ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr.1 _
    have hr32_lt : r ^ (3 / 2 : ℝ) < 1 := Real.rpow_lt_one hr.1.le hr.2 (by norm_num)
    have hsub_pos : 0 < 1 - r ^ (3 / 2 : ℝ) := by linarith
    have hsub_lt : 1 - r ^ (3 / 2 : ℝ) < 1 := by linarith
    have hpow_lt : (1 - r ^ (3 / 2 : ℝ)) ^ villemonteExp < 1 :=
      Real.rpow_lt_one hsub_pos.le hsub_lt (by unfold villemonteExp; norm_num)
    have hsqrt2 : 0 < 1 / Real.sqrt 2 := by positivity
    have hmul : (1 / Real.sqrt 2) * (1 - r ^ (3 / 2 : ℝ)) ^ villemonteExp < 1 / Real.sqrt 2 := by
      nlinarith
    linarith
  · unfold deltaQ
    rw [Q_weir_one_of_mem_Ioo hr.1 hr.2, Q_orif_one_of_mem_Icc_half hgt.le hr.2.le]
    set u : ℝ := 1 - r
    have hu_pos : 0 < u := by dsimp [u]; linarith [hr.2]
    have hr32_lt : r ^ (3 / 2 : ℝ) < 1 := Real.rpow_lt_one hr.1.le hr.2 (by norm_num)
    have hbase_pos : 0 < 1 - r ^ (3 / 2 : ℝ) := by linarith
    have hbase_le : 1 - r ^ (3 / 2 : ℝ) ≤ (3 / 2) * u :=
      one_sub_rpow_three_halves_le hgt.le
    have hbase_lt1 : 1 - r ^ (3 / 2 : ℝ) ≤ 1 := by linarith [Real.rpow_nonneg hr.1.le (3 / 2 : ℝ)]
    have hstep1 : (1 - r ^ (3 / 2 : ℝ)) ^ villemonteExp ≤ (1 - r ^ (3 / 2 : ℝ)) ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt1 (by unfold villemonteExp; norm_num)
    have hstep2 : (1 - r ^ (3 / 2 : ℝ)) ^ (3 / 8 : ℝ) ≤ ((3 / 2) * u) ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow hbase_pos.le hbase_le (by norm_num)
    have hstep3 : ((3 / 2) * u) ^ (3 / 8 : ℝ) = (3 / 2 : ℝ) ^ (3 / 8 : ℝ) * u ^ (3 / 8 : ℝ) :=
      Real.mul_rpow (by norm_num) hu_pos.le
    set c : ℝ := (1 / Real.sqrt 2) * (3 / 2 : ℝ) ^ (3 / 8 : ℝ)
    set s : ℝ := u ^ (1 / 8 : ℝ)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs3 : u ^ (3 / 8 : ℝ) = s ^ 3 := by
      dsimp [s]
      rw [← Real.rpow_natCast (u ^ (1 / 8 : ℝ)) 3, ← Real.rpow_mul hu_pos.le]
      norm_num
    have hs4 : Real.sqrt u = s ^ 4 := by
      dsimp [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (u ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hu_pos.le]
      norm_num
    have hsos : c * s ^ 3 - s ^ 4 ≤ (27 / 256) * c ^ 4 := by
      have hid : (27 / 256) * c ^ 4 - (c * s ^ 3 - s ^ 4) =
          (s - (3 / 4) * c) ^ 2 * (s ^ 2 + (1 / 2) * c * s + (3 / 16) * c ^ 2) := by ring
      have hpos_fac : 0 ≤ s ^ 2 + (1 / 2) * c * s + (3 / 16) * c ^ 2 := by positivity
      have hnonneg : 0 ≤ (s - (3 / 4) * c) ^ 2 * (s ^ 2 + (1 / 2) * c * s + (3 / 16) * c ^ 2) :=
        mul_nonneg (sq_nonneg _) hpos_fac
      linarith
    have hc4_lt : c ^ 4 < 15 / 32 := by
      have hc4_eq : c ^ 4 = (1 / 4) * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) := by
        dsimp [c]
        rw [mul_pow, one_div_pow]
        have hsq2 : Real.sqrt 2 ^ 4 = 4 := by
          have : Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [hsq2, ← Real.rpow_natCast ((3 / 2 : ℝ) ^ (3 / 8 : ℝ)) 4,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        norm_num
      have h32_lt : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) < 15 / 8 := by
        have hsq_lt : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (15 / 8 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          norm_num
        have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
        rwa [Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _), Real.sqrt_sq (by norm_num)] at h1
      linarith
    have hweir_le : (1 / Real.sqrt 2) * (1 - r ^ (3 / 2 : ℝ)) ^ villemonteExp ≤ c * s ^ 3 := by
      have h1 : (1 - r ^ (3 / 2 : ℝ)) ^ villemonteExp ≤ (3 / 2 : ℝ) ^ (3 / 8 : ℝ) * s ^ 3 := by
        rw [← hs3, ← hstep3]
        exact le_trans hstep1 hstep2
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)
      simpa [c, mul_assoc] using h2
    have hmain : (1 / Real.sqrt 2) * (1 - r ^ (3 / 2 : ℝ)) ^ villemonteExp - Real.sqrt u ≤
        (27 / 256) * c ^ 4 := by
      rw [hs4]
      linarith
    linarith

/-- Lower bound `1 / (2 * sqrt (x - max r (1 / 2))) > 1 / 2` for `r ∈ (0, 1)` and `x ∈ (1, 5 / 4)`. -/
private lemma half_inv_sqrt_gt_half {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ioo (1 : ℝ) (5 / 4)) :
    (1 / 2 : ℝ) < 1 / (2 * Real.sqrt (x - max r (1 / 2))) := by
  have hm_ge : (1 / 2 : ℝ) ≤ max r (1 / 2) := le_max_right _ _
  have hm_lt : max r (1 / 2) < 1 := max_lt hr.2 (by norm_num)
  have hpos : 0 < x - max r (1 / 2) := by linarith [hx.1]
  have hlt1 : x - max r (1 / 2) < 1 := by linarith [hx.2]
  have hsqrt_pos : 0 < Real.sqrt (x - max r (1 / 2)) := Real.sqrt_pos.mpr hpos
  have hsqrt_lt1 : Real.sqrt (x - max r (1 / 2)) < 1 := by
    calc Real.sqrt (x - max r (1 / 2)) < Real.sqrt 1 := Real.sqrt_lt_sqrt hpos.le hlt1
    _ = 1 := Real.sqrt_one
  rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (x - max r (1 / 2)))]
  linarith

/-- Exact `x`-derivative of `Q_orif x r` whenever `max r (1 / 2) < x`. -/
private lemma hasDerivAt_Q_orif_x {x r : ℝ} (h : max r (1 / 2) < x) :
    HasDerivAt (fun t => Q_orif t r) (1 / (2 * Real.sqrt (x - max r (1 / 2)))) x := by
  have hpos : 0 < x - max r (1 / 2) := sub_pos.mpr h
  have hbase : HasDerivAt (fun t => Real.sqrt (t - max r (1 / 2)))
      (1 / (2 * Real.sqrt (x - max r (1 / 2)))) x := by
    have hsub : HasDerivAt (fun t => t - max r (1 / 2)) 1 x := (hasDerivAt_id x).sub_const _
    have hsq := (hasDerivAt_real_sqrt hpos).comp x hsub
    rw [mul_one] at hsq
    exact hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [IsOpen.mem_nhds isOpen_Ioi h] with t ht
  unfold Q_orif
  rw [max_eq_right (sub_nonneg.mpr (le_of_lt ht))]

/-- Exact `r`-derivative of `Q_weir 1 r` on `(0, 1)`. -/
private lemma hasDerivAt_Q_weir_one_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun s => Q_weir 1 s) (dQ_weir_dr_at_one r) r := by
  have hr32_lt : r ^ (3 / 2 : ℝ) < 1 := Real.rpow_lt_one hr0.le hr1 (by norm_num)
  have h1sub_pos : 0 < 1 - r ^ (3 / 2 : ℝ) := by linarith
  have hd_rpow : HasDerivAt (fun s : ℝ => s ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr0.ne')
  have hd_inner : HasDerivAt (fun s : ℝ => 1 - s ^ (3 / 2 : ℝ))
      (-((3 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - 1))) r := hd_rpow.const_sub 1
  have hd_outer : HasDerivAt (fun y : ℝ => y ^ villemonteExp)
      (villemonteExp * (1 - r ^ (3 / 2 : ℝ)) ^ (villemonteExp - 1)) (1 - r ^ (3 / 2 : ℝ)) :=
    Real.hasDerivAt_rpow_const (Or.inl h1sub_pos.ne')
  have hd_comp := hd_outer.comp r hd_inner
  have hd_scaled := hd_comp.const_mul (1 / Real.sqrt 2)
  have hderiv_eq : (1 / Real.sqrt 2) *
      (villemonteExp * (1 - r ^ (3 / 2 : ℝ)) ^ (villemonteExp - 1) *
        -((3 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - 1))) = dQ_weir_dr_at_one r := by
    have hhalf : r ^ ((3 / 2 : ℝ) - 1) = Real.sqrt r := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      norm_num
    rw [hhalf]
    unfold dQ_weir_dr_at_one
    ring
  rw [hderiv_eq] at hd_scaled
  refine hd_scaled.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr0 hr1] with s hs
  exact Q_weir_one_of_mem_Ioo hs.1 hs.2

/-- Exact `r`-derivative bound on `(1/2, 1)`: `1/(2*sqrt(1-r)) + dQ_weir_dr_at_one r < 1/sqrt 3`. -/
private lemma r_deriv_crown_mismatch_lt {r : ℝ} (hr0 : 1 / 2 < r) (hr1 : r < 1) :
    1 / (2 * Real.sqrt (1 - r)) + dQ_weir_dr_at_one r < 1 / Real.sqrt 3 := by
  set u : ℝ := 1 - r
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_lt_half : u < 1 / 2 := by dsimp [u]; linarith
  have hr_pos : 0 < r := by linarith
  have h1sub_pos : 0 < 1 - r ^ (3 / 2 : ℝ) := by
    linarith [Real.rpow_lt_one hr_pos.le hr1 (by norm_num : (0 : ℝ) < 3 / 2)]
  have h1sub_le : 1 - r ^ (3 / 2 : ℝ) ≤ (3 / 2) * u :=
    one_sub_rpow_three_halves_le hr0.le
  have hexp_neg : villemonteExp - 1 ≤ 0 := by unfold villemonteExp; norm_num
  have hpow_ge : ((3 / 2) * u) ^ (villemonteExp - 1) ≤ (1 - r ^ (3 / 2 : ℝ)) ^ (villemonteExp - 1) :=
    Real.rpow_le_rpow_of_nonpos h1sub_pos h1sub_le hexp_neg
  have hmul_rpow : ((3 / 2) * u) ^ (villemonteExp - 1) =
      (3 / 2 : ℝ) ^ (villemonteExp - 1) * u ^ (villemonteExp - 1) :=
    Real.mul_rpow (by norm_num) hu_pos.le
  set c0 : ℝ := 2 * ((1 / Real.sqrt 2) * villemonteExp * (3 / 2) * (3 / 2 : ℝ) ^ (villemonteExp - 1))
  have hc0_ge : (63 / 100 : ℝ) ≤ c0 := by
    have h23_ge : (2 / 3 : ℝ) ^ (5 / 8 : ℝ) ≤ (3 / 2 : ℝ) ^ (villemonteExp - 1) := by
      have hinv : (3 / 2 : ℝ) ^ (villemonteExp - 1) = (2 / 3 : ℝ) ^ (1 - villemonteExp) := by
        have h1 : (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
        rw [h1, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1
        ring
      rw [hinv]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by unfold villemonteExp; norm_num)
    set lb : ℝ := (231 / (200 * Real.sqrt 2)) * (2 / 3 : ℝ) ^ (5 / 8 : ℝ)
    have hlb_le_c0 : lb ≤ c0 := by
      have hcoeff : 2 * ((1 / Real.sqrt 2) * villemonteExp * (3 / 2)) = 231 / (200 * Real.sqrt 2) := by
        unfold villemonteExp
        ring
      dsimp [c0, lb]
      rw [← hcoeff]
      have hpos_c : 0 ≤ 2 * ((1 / Real.sqrt 2) * villemonteExp * (3 / 2)) := by
        unfold villemonteExp; positivity
      have hmul := mul_le_mul_of_nonneg_left h23_ge hpos_c
      linarith
    have hlb_pos : 0 ≤ lb := by dsimp [lb]; positivity
    have hpow8 : (63 / 100 : ℝ) ^ 8 ≤ lb ^ 8 := by
      have hlb8 : lb ^ 8 = (231 / 200 : ℝ) ^ 8 / 16 * (2 / 3 : ℝ) ^ 5 := by
        dsimp [lb]
        rw [mul_pow, div_pow, mul_pow]
        have hsq2 : Real.sqrt 2 ^ 8 = 16 := by
          have : Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 := by ring
          rw [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [hsq2, ← Real.rpow_natCast ((2 / 3 : ℝ) ^ (5 / 8 : ℝ)) 8,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        norm_num
      rw [hlb8]
      norm_num
    have h63_le_lb : (63 / 100 : ℝ) ≤ lb := by
      by_contra hlt
      push Not at hlt
      have hstrict : lb ^ 8 < (63 / 100 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ hlt hlb_pos (by norm_num)
      linarith
    linarith
  have hsqrt_r : 1 - (3 / 5) * u ≤ Real.sqrt r := by
    have hl_nonneg : 0 ≤ 1 - (3 / 5) * u := by linarith
    have hsq : (1 - (3 / 5) * u) ^ 2 ≤ r := by
      have hr_eq : r = 1 - u := by dsimp [u]; ring
      rw [hr_eq]
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hl_nonneg] at h1
  have hu_pow : u ^ (-1 / 10 : ℝ) ≤ u ^ (villemonteExp - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hu_pos (by linarith) (by unfold villemonteExp; norm_num)
  have h2sqrt3 : (23 / 20 : ℝ) ≤ 2 / Real.sqrt 3 := by
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
    have hsq : ((23 / 20 : ℝ) * Real.sqrt 3) ^ 2 ≤ 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at h1
  set t : ℝ := u ^ (1 / 10 : ℝ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht10 : t ^ 10 = u := by
    dsimp [t]
    rw [← Real.rpow_natCast (u ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul hu_pos.le]
    norm_num
  have ht5 : t ^ 5 = Real.sqrt u := by
    dsimp [t]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (u ^ (1 / 10 : ℝ)) 5, ← Real.rpow_mul hu_pos.le]
    norm_num
  have htinv : u ^ (-1 / 10 : ℝ) = t⁻¹ := by
    dsimp [t]
    rw [← Real.rpow_neg hu_pos.le]
    congr 1
    norm_num
  have ht4_le : t ^ 4 ≤ 19 / 25 := by
    have h5 : (t ^ 4) ^ 5 ≤ (19 / 25 : ℝ) ^ 5 := by
      have heq : (t ^ 4) ^ 5 = (t ^ 10) ^ 2 := by ring
      rw [heq, ht10]
      nlinarith
    by_contra hlt
    push Not at hlt
    have hstrict : (19 / 25 : ℝ) ^ 5 < (t ^ 4) ^ 5 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hpoly : t < (63 / 100) * (1 - (3 / 5) * t ^ 10) + (23 / 20) * t ^ 6 := by
    have ht10_le : t ^ 10 ≤ (19 / 25) * t ^ 6 := by
      have : t ^ 10 = t ^ 4 * t ^ 6 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right ht4_le (by positivity)
    set c : ℝ := 18 / 25
    have hc_ne : c ≠ 0 := by dsimp [c]; norm_num
    have hamgm : 6 * c ^ 5 * t ≤ t ^ 6 + 5 * c ^ 6 := by
      have hid : t ^ 6 + 5 * c ^ 6 - 6 * c ^ 5 * t =
          (t - c) ^ 2 * (t ^ 4 + 2 * c * t ^ 3 + 3 * c ^ 2 * t ^ 2 + 4 * c ^ 3 * t + 5 * c ^ 4) := by
        ring
      have hfac : 0 ≤ t ^ 4 + 2 * c * t ^ 3 + 3 * c ^ 2 * t ^ 2 + 4 * c ^ 3 * t + 5 * c ^ 4 := by
        dsimp [c]; positivity
      have hnn := mul_nonneg (sq_nonneg (t - c)) hfac
      linarith
    have hcoeff : (1 / (6 * c ^ 5)) * t ^ 6 + (5 / 6) * c ≥ t := by
      have hc5_pos : 0 < 6 * c ^ 5 := by dsimp [c]; positivity
      have hdiv := div_le_div_of_nonneg_right hamgm hc5_pos.le
      have h1 : 6 * c ^ 5 * t / (6 * c ^ 5) = t := by field_simp [hc_ne]
      have h2 : (t ^ 6 + 5 * c ^ 6) / (6 * c ^ 5) = (1 / (6 * c ^ 5)) * t ^ 6 + (5 / 6) * c := by
        field_simp [hc_ne]
      linarith
    have hnum_t6 : 1 / (6 * c ^ 5) ≤ 2696 / 3125 := by dsimp [c]; norm_num
    have hnum_c : (5 / 6) * c < 63 / 100 := by dsimp [c]; norm_num
    have ht6_nonneg : 0 ≤ t ^ 6 := by positivity
    nlinarith
  have hdiv_t : 1 < (63 / 100) * (1 - (3 / 5) * u) * u ^ (-1 / 10 : ℝ) + (23 / 20) * Real.sqrt u := by
    have h1 := (div_lt_div_iff_of_pos_right ht_pos).mpr hpoly
    rw [div_self ht_pos.ne'] at h1
    have h2 : ((63 / 100) * (1 - (3 / 5) * t ^ 10) + (23 / 20) * t ^ 6) / t =
        (63 / 100) * (1 - (3 / 5) * u) * u ^ (-1 / 10 : ℝ) + (23 / 20) * Real.sqrt u := by
      rw [htinv, ← ht5, ← ht10]
      field_simp [ht_pos.ne']
    linarith
  have hlift1 : (63 / 100) * (1 - (3 / 5) * u) * u ^ (-1 / 10 : ℝ) ≤
      c0 * Real.sqrt r * u ^ (villemonteExp - 1 / 2) := by
    have h1 : (63 / 100) * (1 - (3 / 5) * u) ≤ c0 * Real.sqrt r :=
      mul_le_mul hc0_ge hsqrt_r (by linarith) (by linarith)
    exact mul_le_mul h1 hu_pow (Real.rpow_nonneg hu_pos.le _) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hlift2 : (23 / 20) * Real.sqrt u ≤ (2 / Real.sqrt 3) * Real.sqrt u :=
    mul_le_mul_of_nonneg_right h2sqrt3 (Real.sqrt_nonneg _)
  have hcombined : 1 < c0 * Real.sqrt r * u ^ (villemonteExp - 1 / 2) + (2 / Real.sqrt 3) * Real.sqrt u := by
    linarith
  have h2su_pos : 0 < 2 * Real.sqrt u := by positivity
  have hfinal := (div_lt_div_iff_of_pos_right h2su_pos).mpr hcombined
  have hrhs_eq : (c0 * Real.sqrt r * u ^ (villemonteExp - 1 / 2) + (2 / Real.sqrt 3) * Real.sqrt u) /
      (2 * Real.sqrt u) =
      (1 / Real.sqrt 2) * villemonteExp * (3 / 2) * Real.sqrt r *
        ((3 / 2 : ℝ) ^ (villemonteExp - 1) * u ^ (villemonteExp - 1)) + 1 / Real.sqrt 3 := by
    have hsu_pow : u ^ (villemonteExp - 1 / 2) / Real.sqrt u = u ^ (villemonteExp - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hu_pos]
      congr 1
      ring
    have hsu_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    dsimp [c0]
    rw [add_div]
    have hterm1 : 2 * ((1 / Real.sqrt 2) * villemonteExp * (3 / 2) * (3 / 2 : ℝ) ^ (villemonteExp - 1)) *
        Real.sqrt r * u ^ (villemonteExp - 1 / 2) / (2 * Real.sqrt u) =
        (1 / Real.sqrt 2) * villemonteExp * (3 / 2) * Real.sqrt r *
          ((3 / 2 : ℝ) ^ (villemonteExp - 1) * u ^ (villemonteExp - 1)) := by
      rw [← hsu_pow]
      field_simp [hsu_ne]
    have hterm2 : (2 / Real.sqrt 3) * Real.sqrt u / (2 * Real.sqrt u) = 1 / Real.sqrt 3 := by
      field_simp [hsu_ne]
    rw [hterm1, hterm2]
  rw [hrhs_eq] at hfinal
  have hweir_bound : (1 / Real.sqrt 2) * villemonteExp * (3 / 2) * Real.sqrt r *
      ((3 / 2 : ℝ) ^ (villemonteExp - 1) * u ^ (villemonteExp - 1)) ≤ -dQ_weir_dr_at_one r := by
    unfold dQ_weir_dr_at_one
    rw [← hmul_rpow]
    have hcoeff_nn : 0 ≤ (1 / Real.sqrt 2) * villemonteExp * (3 / 2) * Real.sqrt r := by
      unfold villemonteExp; positivity
    have h := mul_le_mul_of_nonneg_left hpow_ge hcoeff_nn
    linarith
  linarith

-- ---- frozen statements (copied verbatim from Challenge/T12_SwmmSideOrifice.lean)

/-- T12.1 [H] At `r = 97 / 100` (the #248 reproducer), unpatched SWMM strictly drops across the crown. -/
theorem unpatched_crown_drop :
    Q_weir 1 (97 / 100) > Q_orif 1 (97 / 100) := by
  rw [gt_iff_lt, Q_weir_one_of_mem_Ioo (by norm_num) (by norm_num),
    Q_orif_one_of_mem_Icc_half (by norm_num) (by norm_num)]
  have hr32_lt : (97 / 100 : ℝ) ^ (3 / 2 : ℝ) < 24 / 25 := by
    have hsq : ((97 / 100 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (24 / 25 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((97 / 100 : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 97 / 100)]
      norm_num
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _), Real.sqrt_sq (by norm_num)] at h1
  have hbase_gt : (1 / 25 : ℝ) < 1 - (97 / 100 : ℝ) ^ (3 / 2 : ℝ) := by linarith
  have hstep1 : (1 / 25 : ℝ) ^ (2 / 5 : ℝ) ≤ (1 / 25 : ℝ) ^ villemonteExp :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by unfold villemonteExp; norm_num)
  have hstep2 : (1 / 25 : ℝ) ^ villemonteExp < (1 - (97 / 100 : ℝ) ^ (3 / 2 : ℝ)) ^ villemonteExp :=
    Real.rpow_lt_rpow (by norm_num) hbase_gt (by unfold villemonteExp; norm_num)
  have hstep0 : Real.sqrt (3 / 50) < (1 / 25 : ℝ) ^ (2 / 5 : ℝ) := by
    have hpow10 : (Real.sqrt (3 / 50)) ^ 10 < ((1 / 25 : ℝ) ^ (2 / 5 : ℝ)) ^ 10 := by
      have hl : (Real.sqrt (3 / 50)) ^ 10 = (3 / 50 : ℝ) ^ 5 := by
        have : (Real.sqrt (3 / 50)) ^ 10 = (Real.sqrt (3 / 50) ^ 2) ^ 5 := by ring
        rw [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 50)]
      have hr : ((1 / 25 : ℝ) ^ (2 / 5 : ℝ)) ^ 10 = (1 / 25 : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast ((1 / 25 : ℝ) ^ (2 / 5 : ℝ)) 10,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 25)]
        norm_num
      rw [hl, hr]
      norm_num
    by_contra hge
    push Not at hge
    have hbad : ((1 / 25 : ℝ) ^ (2 / 5 : ℝ)) ^ 10 ≤ (Real.sqrt (3 / 50)) ^ 10 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hge 10
    linarith
  have hcomb : Real.sqrt (3 / 50) < (1 - (97 / 100 : ℝ) ^ (3 / 2 : ℝ)) ^ villemonteExp :=
    lt_of_lt_of_le (lt_of_lt_of_le hstep0 hstep1) hstep2.le
  have hmul := mul_lt_mul_of_pos_left hcomb (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)
  have hl_eq : (1 / Real.sqrt 2) * Real.sqrt (3 / 50) = Real.sqrt (1 - 97 / 100) := by
    rw [one_div_mul_eq_div, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3 / 50)]
    congr 1
    norm_num
  linarith

/-- T12.2 [H] At `r = 1 / 2` (moderate tailwater), unpatched SWMM jumps upward across the crown. -/
theorem unpatched_crown_jump_up :
    Q_weir 1 (1 / 2) < Q_orif 1 (1 / 2) := by
  rw [Q_weir_one_of_mem_Ioo (by norm_num) (by norm_num),
    Q_orif_one_of_le_half (by norm_num)]
  have hpos : 0 < (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt1 : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hsub_lt : (1 - (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ villemonteExp < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) (by unfold villemonteExp; norm_num)
  have h := mul_lt_mul_of_pos_left hsub_lt (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)
  simpa using h

/-- T12.3 [H] Under free-flow tailwater (`r ≤ 0`), the crown mismatch vanishes identically and the
blend agrees identically with pure orifice flow for all `x ≥ 1`. -/
theorem blend_free_flow_exact {r : ℝ} (hr : r ≤ 0) :
    deltaQ r = 0 ∧ ∀ x, 1 ≤ x → Q_blend x r = Q_orif x r := by
  have hd : deltaQ r = 0 := by
    unfold deltaQ
    rw [Q_weir_one_of_nonpos hr, Q_orif_one_of_le_half (by linarith)]
    ring
  refine ⟨hd, fun x hx => ?_⟩
  unfold Q_blend
  have hnotlt : ¬ x < 1 := not_lt.mpr hx
  simp only [hnotlt, ↓reduceIte]
  split_ifs <;> simp [hd]

/-- T12.4 [H] Under crown-submerged tailwater (`r ≥ 1`), the crown mismatch vanishes identically,
the blend agrees with orifice flow for all `x ≥ 1`, and zero head difference yields zero flow. -/
theorem blend_submerged_exact {r : ℝ} (hr : 1 ≤ r) :
    deltaQ r = 0 ∧ (∀ x, 1 ≤ x → Q_blend x r = Q_orif x r) ∧
      (∀ x, 0 ≤ x → Q_blend x x = 0) := by
  have hd : deltaQ r = 0 := by
    unfold deltaQ Q_weir Q_orif sub
    have hnot0 : ¬ r ≤ 0 := by linarith
    simp only [hnot0, hr, ↓reduceIte]
    rw [max_eq_left (by linarith : (1 / 2 : ℝ) ≤ r),
      max_eq_left (by linarith : 1 - r ≤ 0)]
    simp
  refine ⟨hd, fun x hx => ?_, fun x hx => ?_⟩
  · unfold Q_blend
    have hnotlt : ¬ x < 1 := not_lt.mpr hx
    simp only [hnotlt, ↓reduceIte]
    split_ifs <;> simp [hd]
  · by_cases hx1 : x < 1
    · unfold Q_blend
      simp only [hx1, ↓reduceIte]
      by_cases hx0 : x = 0
      · subst hx0
        unfold Q_weir
        rw [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        ring
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hnotle : ¬ x ≤ 0 := not_le.mpr hxpos
        unfold Q_weir sub
        simp only [hnotle, le_rfl, ↓reduceIte]
        ring
    · have hge1 : 1 ≤ x := not_lt.mp hx1
      have hdx : deltaQ x = 0 := by
        unfold deltaQ Q_weir Q_orif sub
        have hnot0 : ¬ x ≤ 0 := by linarith
        simp only [hnot0, hge1, ↓reduceIte]
        rw [max_eq_left (by linarith : (1 / 2 : ℝ) ≤ x),
          max_eq_left (by linarith : 1 - x ≤ 0)]
        simp
      have hox : Q_orif x x = 0 := by
        unfold Q_orif
        rw [max_eq_left (by linarith : (1 / 2 : ℝ) ≤ x)]
        simp
      unfold Q_blend
      simp only [hx1, ↓reduceIte]
      split_ifs <;> simp [hdx, hox]

/-- T12.5 [H] For every `r ∈ ℝ`, `x ↦ Q_blend x r` is continuous on `[0, ∞)` and matches
`Q_weir` at `x = 1` and `Q_orif` at `x = 5 / 4`. -/
theorem blend_continuous_in_x (r : ℝ) :
    ContinuousOn (fun x => Q_blend x r) (Set.Ici 0) ∧
    Q_blend 1 r = Q_weir 1 r ∧
    Q_blend (5 / 4) r = Q_orif (5 / 4) r := by
  have hat1 : Q_blend 1 r = Q_weir 1 r := by
    unfold Q_blend deltaQ
    norm_num
  have hat54 : Q_blend (5 / 4) r = Q_orif (5 / 4) r := by
    unfold Q_blend
    norm_num
  refine ⟨?_, hat1, hat54⟩
  have hQ_orif_cont : Continuous (fun x => Q_orif x r) := by
    unfold Q_orif
    exact Real.continuous_sqrt.comp (continuous_const.max (continuous_id.sub continuous_const))
  have hmid_cont : Continuous (fun x => Q_orif x r + deltaQ r * (1 - 4 * (x - 1))) :=
    hQ_orif_cont.add (continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))))
  have h3 : ContinuousOn (fun x => Q_blend x r) (Set.Ici (5 / 4)) := by
    refine hQ_orif_cont.continuousOn.congr fun x hx => ?_
    unfold Q_blend
    have h1 : ¬ x < 1 := by linarith [Set.mem_Ici.mp hx]
    have h2 : ¬ x < 5 / 4 := not_lt.mpr hx
    simp only [h1, h2, ↓reduceIte]
  have h2 : ContinuousOn (fun x => Q_blend x r) (Set.Icc 1 (5 / 4)) := by
    refine hmid_cont.continuousOn.congr fun x hx => ?_
    unfold Q_blend
    have hnot1 : ¬ x < 1 := not_lt.mpr hx.1
    simp only [hnot1, ↓reduceIte]
    by_cases hlt : x < 5 / 4
    · simp only [hlt, ↓reduceIte]
    · have heq : x = 5 / 4 := le_antisymm hx.2 (not_lt.mp hlt)
      subst heq
      norm_num
  have hweir_cont : ContinuousOn (fun x => Q_weir x r) (Set.Icc 0 1) := by
    by_cases hr0 : r ≤ 0
    · have h1 : ContinuousOn (fun x : ℝ => (1 / Real.sqrt 2) * x ^ (3 / 2 : ℝ)) (Set.Icc 0 1) :=
        continuousOn_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousOn)
      refine h1.congr fun x _ => ?_
      unfold Q_weir sub
      simp [hr0]
    · push Not at hr0
      by_cases hr1 : 1 ≤ r
      · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx => ?_
        unfold Q_weir sub
        have hnot0 : ¬ r ≤ 0 := not_le.mpr hr0
        have hxr : x ≤ r := le_trans hx.2 hr1
        simp only [hnot0, hxr, ↓reduceIte]
        ring
      · push Not at hr1
        have h1a : ContinuousOn (fun x => Q_weir x r) (Set.Icc 0 r) := by
          refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx => ?_
          unfold Q_weir sub
          have hnot0 : ¬ r ≤ 0 := not_le.mpr hr0
          simp only [hnot0, hx.2, ↓reduceIte]
          ring
        have h1b : ContinuousOn (fun x => Q_weir x r) (Set.Icc r 1) := by
          have hformula : ContinuousOn
              (fun x : ℝ => (1 / Real.sqrt 2) * x ^ (3 / 2 : ℝ) *
                (1 - (r / x) ^ (3 / 2 : ℝ)) ^ villemonteExp) (Set.Icc r 1) := by
            have hx_ne : ∀ x ∈ Set.Icc r 1, x ≠ 0 := fun x hx => by linarith [hx.1]
            have hdiv : ContinuousOn (fun x : ℝ => r / x) (Set.Icc r 1) :=
              continuousOn_const.div continuousOn_id hx_ne
            have hrp1 : ContinuousOn (fun x : ℝ => (r / x) ^ (3 / 2 : ℝ)) (Set.Icc r 1) :=
              (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_continuousOn hdiv
            have hrp2 : ContinuousOn (fun x : ℝ => (1 - (r / x) ^ (3 / 2 : ℝ)) ^ villemonteExp) (Set.Icc r 1) :=
              (Real.continuous_rpow_const (by unfold villemonteExp; norm_num)).comp_continuousOn
                (continuousOn_const.sub hrp1)
            exact (continuousOn_const.mul
              ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousOn)).mul hrp2
          refine hformula.congr fun x hx => ?_
          dsimp only
          unfold Q_weir sub
          have hnot0 : ¬ r ≤ 0 := not_le.mpr hr0
          simp only [hnot0, ↓reduceIte]
          by_cases hxr : x ≤ r
          · have hxeq : x = r := le_antisymm hxr hx.1
            subst hxeq
            simp only [le_rfl, ↓reduceIte]
            rw [div_self hr0.ne', Real.one_rpow, sub_self,
              Real.zero_rpow (by unfold villemonteExp; norm_num)]
          · simp only [hxr, ↓reduceIte]
        have hunion : Set.Icc 0 r ∪ Set.Icc r 1 = Set.Icc 0 1 := Set.Icc_union_Icc_eq_Icc hr0.le hr1.le
        rw [← hunion]
        exact continuousOn_union_closed isClosed_Icc isClosed_Icc h1a h1b
  have h1 : ContinuousOn (fun x => Q_blend x r) (Set.Icc 0 1) := by
    refine hweir_cont.congr fun x hx => ?_
    by_cases hlt : x < 1
    · unfold Q_blend; simp only [hlt, ↓reduceIte]
    · have heq : x = 1 := le_antisymm hx.2 (not_lt.mp hlt)
      subst heq
      exact hat1
  have h12 : ContinuousOn (fun x => Q_blend x r) (Set.Icc 0 (5 / 4)) := by
    have hunion : Set.Icc (0 : ℝ) 1 ∪ Set.Icc 1 (5 / 4) = Set.Icc 0 (5 / 4) :=
      Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    rw [← hunion]
    exact continuousOn_union_closed isClosed_Icc isClosed_Icc h1 h2
  have hunion_all : Set.Icc (0 : ℝ) (5 / 4) ∪ Set.Ici (5 / 4) = Set.Ici 0 :=
    Set.Icc_union_Ici_eq_Ici (by norm_num)
  rw [← hunion_all]
  exact continuousOn_union_closed isClosed_Icc isClosed_Ici h12 h3

/-- T12.6a [H] Inside the blend band `x ∈ (1, 5 / 4)` for `r ∈ (0, 1)`, `Q_blend` has exact
positive `x`-derivative matching SWMM's stored `Link[j].dqdh` (summed into `Xnode[i].sumdqdh`
in `dynwave.c`). -/
theorem blend_deriv_x_pos {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Ioo (1 : ℝ) (5 / 4)) :
    HasDerivAt (fun t => Q_blend t r)
      (1 / (2 * Real.sqrt (x - max r (1 / 2))) - 4 * deltaQ r) x ∧
    0 < 1 / (2 * Real.sqrt (x - max r (1 / 2))) - 4 * deltaQ r := by
  have hm_lt : max r (1 / 2) < x := lt_trans (max_lt hr.2 (by norm_num)) hx.1
  have hd_orif := hasDerivAt_Q_orif_x hm_lt
  have hd_lin : HasDerivAt (fun t : ℝ => deltaQ r * (1 - 4 * (t - 1))) (-(4 * deltaQ r)) x := by
    have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => 4 * (t - 1)) 4 x := by
      simpa using h1.const_mul (4 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ => 1 - 4 * (t - 1)) (-4) x := h2.const_sub 1
    have h4 := h3.const_mul (deltaQ r)
    convert h4 using 1
    ring
  have hd_sum : HasDerivAt (fun t => Q_orif t r + deltaQ r * (1 - 4 * (t - 1)))
      (1 / (2 * Real.sqrt (x - max r (1 / 2))) - 4 * deltaQ r) x := by
    have h := hasDerivAt_fun_add hd_orif hd_lin
    rwa [← sub_eq_add_neg] at h
  have hd_blend : HasDerivAt (fun t => Q_blend t r)
      (1 / (2 * Real.sqrt (x - max r (1 / 2))) - 4 * deltaQ r) x := by
    refine hd_sum.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    unfold Q_blend
    have hnot1 : ¬ t < 1 := not_lt.mpr ht.1.le
    simp only [hnot1, ht.2, ↓reduceIte]
  refine ⟨hd_blend, ?_⟩
  have h1 := half_inv_sqrt_gt_half hr hx
  have h2 := deltaQ_lt_one_twentieth hr
  linarith

/-- T12.6b [H] For every `r ∈ ℝ`, `x ↦ Q_blend x r` is strictly increasing on `[max 0 r, ∞)`. -/
theorem blend_strictMonoOn_x (r : ℝ) :
    StrictMonoOn (fun x => Q_blend x r) (Set.Ici (max 0 r)) := by
  by_cases hr0 : r ≤ 0
  · rw [max_eq_left hr0]
    have h1 : StrictMonoOn (fun x => Q_blend x r) (Set.Icc 0 1) := by
      intro x hx y hy hxy
      dsimp only
      have hval : ∀ z ∈ Set.Icc (0 : ℝ) 1, Q_blend z r = (1 / Real.sqrt 2) * z ^ (3 / 2 : ℝ) := by
        intro z hz
        by_cases hlt : z < 1
        · unfold Q_blend Q_weir sub; simp [hlt, hr0]
        · have heq : z = 1 := le_antisymm hz.2 (not_lt.mp hlt)
          subst heq
          rw [(blend_continuous_in_x r).2.1, Q_weir_one_of_nonpos hr0]
          simp
      rw [hval x hx, hval y hy]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.1 hxy (by norm_num)) (by positivity)
    have h2 : StrictMonoOn (fun x => Q_blend x r) (Set.Ici 1) := by
      intro x hx y hy hxy
      dsimp only
      rw [(blend_free_flow_exact hr0).2 x hx, (blend_free_flow_exact hr0).2 y hy]
      unfold Q_orif
      rw [max_eq_right (by linarith : r ≤ 1 / 2),
        max_eq_right (by linarith [Set.mem_Ici.mp hx] : (0 : ℝ) ≤ x - 1 / 2),
        max_eq_right (by linarith [Set.mem_Ici.mp hy] : (0 : ℝ) ≤ y - 1 / 2)]
      exact Real.sqrt_lt_sqrt (by linarith [Set.mem_Ici.mp hx]) (by linarith)
    exact strictMonoOn_union_split (by norm_num) h1 h2
  · push Not at hr0
    by_cases hr1 : 1 ≤ r
    · rw [max_eq_right hr0.le]
      intro x hx y hy hxy
      dsimp only
      have hx1 : 1 ≤ x := le_trans hr1 hx
      have hy1 : 1 ≤ y := le_trans hr1 hy
      rw [(blend_submerged_exact hr1).2.1 x hx1, (blend_submerged_exact hr1).2.1 y hy1]
      unfold Q_orif
      rw [max_eq_left (by linarith : (1 / 2 : ℝ) ≤ r),
        max_eq_right (sub_nonneg.mpr hx), max_eq_right (sub_nonneg.mpr hy)]
      exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hx) (by linarith)
    · push Not at hr1
      rw [max_eq_right hr0.le]
      have h1 : StrictMonoOn (fun x => Q_blend x r) (Set.Icc r 1) := by
        have hval : ∀ z ∈ Set.Icc r 1, Q_blend z r = Q_weir z r := by
          intro z hz
          by_cases hlt : z < 1
          · unfold Q_blend; simp only [hlt, ↓reduceIte]
          · have heq : z = 1 := le_antisymm hz.2 (not_lt.mp hlt)
            subst heq
            exact (blend_continuous_in_x r).2.1
        intro x hx y hy hxy
        dsimp only
        rw [hval x hx, hval y hy]
        have hyr : r < y := lt_of_le_of_lt hx.1 hxy
        have hy_pos : 0 < y := lt_trans hr0 hyr
        by_cases hxr : x = r
        · subst hxr
          have hnot0 : ¬ x ≤ 0 := not_le.mpr hr0
          have hzero : Q_weir x x = 0 := by
            unfold Q_weir sub
            simp only [hnot0, le_rfl, ↓reduceIte]
            ring
          rw [hzero]
          unfold Q_weir sub
          have hnotyr : ¬ y ≤ x := not_le.mpr hyr
          simp only [hnot0, hnotyr, ↓reduceIte]
          have hrat : x / y < 1 := (div_lt_one hy_pos).mpr hyr
          have hpow_lt : (x / y) ^ (3 / 2 : ℝ) < 1 :=
            Real.rpow_lt_one (div_nonneg hr0.le hy_pos.le) hrat (by norm_num)
          have hsub_pos : 0 < 1 - (x / y) ^ (3 / 2 : ℝ) := by linarith
          positivity
        · have hxr' : r < x := lt_of_le_of_ne hx.1 (Ne.symm hxr)
          have hx_pos : 0 < x := lt_trans hr0 hxr'
          have hnot0 : ¬ r ≤ 0 := not_le.mpr hr0
          have hnotxr : ¬ x ≤ r := not_le.mpr hxr'
          have hnotyr : ¬ y ≤ r := not_le.mpr hyr
          unfold Q_weir sub
          simp only [hnot0, hnotxr, hnotyr, ↓reduceIte]
          have hterm1 : (1 / Real.sqrt 2) * x ^ (3 / 2 : ℝ) < (1 / Real.sqrt 2) * y ^ (3 / 2 : ℝ) :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx_pos.le hxy (by norm_num)) (by positivity)
          have hrat_lt : r / y < r / x := div_lt_div_of_pos_left hr0 hx_pos hxy
          have hrp_lt : (r / y) ^ (3 / 2 : ℝ) < (r / x) ^ (3 / 2 : ℝ) :=
            Real.rpow_lt_rpow (div_nonneg hr0.le hy_pos.le) hrat_lt (by norm_num)
          have h1x_pos : 0 < 1 - (r / x) ^ (3 / 2 : ℝ) := by
            have hlt1 : (r / x) ^ (3 / 2 : ℝ) < 1 :=
              Real.rpow_lt_one (div_nonneg hr0.le hx_pos.le) ((div_lt_one hx_pos).mpr hxr') (by norm_num)
            linarith
          have hterm2 : (1 - (r / x) ^ (3 / 2 : ℝ)) ^ villemonteExp <
              (1 - (r / y) ^ (3 / 2 : ℝ)) ^ villemonteExp :=
            Real.rpow_lt_rpow h1x_pos.le (by linarith) (by unfold villemonteExp; norm_num)
          exact mul_lt_mul'' hterm1 hterm2 (by positivity) (by positivity)
      have h2 : StrictMonoOn (fun x => Q_blend x r) (Set.Icc 1 (5 / 4)) :=
        strictMonoOn_Icc_of_hasDerivAt_pos
          ((blend_continuous_in_x r).1.mono (fun x hx => le_trans (by norm_num) hx.1))
          (fun x hx => blend_deriv_x_pos ⟨hr0, hr1⟩ hx)
      have h3 : StrictMonoOn (fun x => Q_blend x r) (Set.Ici (5 / 4)) := by
        intro x hx y hy hxy
        dsimp only
        have hval : ∀ z ∈ Set.Ici (5 / 4 : ℝ), Q_blend z r = Q_orif z r := by
          intro z hz
          unfold Q_blend
          have h1' : ¬ z < 1 := by linarith [Set.mem_Ici.mp hz]
          have h2' : ¬ z < 5 / 4 := not_lt.mpr hz
          simp only [h1', h2', ↓reduceIte]
        rw [hval x hx, hval y hy]
        unfold Q_orif
        have hm_lt : max r (1 / 2) < 1 := max_lt hr1 (by norm_num)
        rw [max_eq_right (by linarith [Set.mem_Ici.mp hx] : (0 : ℝ) ≤ x - max r (1 / 2)),
          max_eq_right (by linarith [Set.mem_Ici.mp hy] : (0 : ℝ) ≤ y - max r (1 / 2))]
        exact Real.sqrt_lt_sqrt (by linarith [Set.mem_Ici.mp hx]) (by linarith)
      have h12 := strictMonoOn_Icc_union hr1.le (by norm_num) h1 h2
      exact strictMonoOn_union_split (by linarith) h12 h3

/-- T12.7a [H] For `x ∈ [1, 5 / 4]`, `r ↦ Q_blend x r` has exact `r`-derivative `≤ 0` on
`(0, 1 / 2)` and strictly `< 0` on `(1 / 2, 1)`. -/
theorem blend_deriv_r_nonpos {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) (5 / 4)) :
    (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s => Q_blend x s) (dQ_blend_dr_low x r) r ∧ dQ_blend_dr_low x r ≤ 0) ∧
    (∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1,
      HasDerivAt (fun s => Q_blend x s) (dQ_blend_dr_high x r) r ∧ dQ_blend_dr_high x r < 0) := by
  have hw_nonneg : 0 ≤ 1 - 4 * (x - 1) := by linarith [hx.2]
  have hw_le_one : 1 - 4 * (x - 1) ≤ 1 := by linarith [hx.1]
  have hQ_blend_eq : ∀ s, Q_blend x s = Q_orif x s + deltaQ s * (1 - 4 * (x - 1)) := by
    intro s
    unfold Q_blend
    have hnot1 : ¬ x < 1 := not_lt.mpr hx.1
    simp only [hnot1, ↓reduceIte]
    by_cases hlt : x < 5 / 4
    · simp only [hlt, ↓reduceIte]
    · have heq : x = 5 / 4 := le_antisymm hx.2 (not_lt.mp hlt)
      subst heq
      norm_num
  constructor
  · intro r hr
    have hd_weir := hasDerivAt_Q_weir_one_r hr.1 (by linarith [hr.2])
    have hd_const : HasDerivAt (fun s : ℝ => Q_orif x s) 0 r := by
      refine (hasDerivAt_const r (Real.sqrt (x - 1 / 2))).congr_of_eventuallyEq ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hr.2] with s hs
      unfold Q_orif
      rw [max_eq_right hs.le, max_eq_right (by linarith [hx.1] : (0 : ℝ) ≤ x - 1 / 2)]
    have hd_orif1 : HasDerivAt (fun s : ℝ => Q_orif 1 s) 0 r := by
      refine (hasDerivAt_const r (1 / Real.sqrt 2)).congr_of_eventuallyEq ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hr.2] with s hs
      exact Q_orif_one_of_le_half hs.le
    have hd_dq : HasDerivAt deltaQ (dQ_weir_dr_at_one r) r := by
      have h := hasDerivAt_fun_sub hd_weir hd_orif1
      rw [sub_zero] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hd_all : HasDerivAt (fun s => Q_blend x s) (dQ_blend_dr_low x r) r := by
      have h := hasDerivAt_fun_add hd_const (hd_dq.mul_const (1 - 4 * (x - 1)))
      have hderiv : 0 + dQ_weir_dr_at_one r * (1 - 4 * (x - 1)) = dQ_blend_dr_low x r := by
        unfold dQ_blend_dr_low; ring
      rw [hderiv] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hQ_blend_eq s)
    refine ⟨hd_all, ?_⟩
    unfold dQ_blend_dr_low dQ_weir_dr_at_one
    have h1sub_pos : 0 < 1 - r ^ (3 / 2 : ℝ) := by
      linarith [Real.rpow_lt_one hr.1.le (by linarith [hr.2] : r < 1) (by norm_num : (0 : ℝ) < 3 / 2)]
    have hpos_fac : 0 ≤ (1 / Real.sqrt 2) * villemonteExp * (3 / 2) * Real.sqrt r *
        (1 - r ^ (3 / 2 : ℝ)) ^ (villemonteExp - 1) := by
      unfold villemonteExp; positivity
    have hneg : -(1 / Real.sqrt 2) * villemonteExp * (3 / 2) * Real.sqrt r *
        (1 - r ^ (3 / 2 : ℝ)) ^ (villemonteExp - 1) ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hw_nonneg hneg
  · intro r hr
    have hd_weir := hasDerivAt_Q_weir_one_r (by linarith [hr.1]) hr.2
    have hxr_pos : 0 < x - r := by linarith [hx.1, hr.2]
    have h1r_pos : 0 < 1 - r := by linarith [hr.2]
    have hd_orifx : HasDerivAt (fun s : ℝ => Q_orif x s) (-1 / (2 * Real.sqrt (x - r))) r := by
      have hsub : HasDerivAt (fun s : ℝ => x - s) (-1) r := (hasDerivAt_id r).const_sub x
      have hsq := (hasDerivAt_real_sqrt hxr_pos).comp r hsub
      have hderiv : 1 / (2 * Real.sqrt (x - r)) * (-1) = -1 / (2 * Real.sqrt (x - r)) := by ring
      rw [hderiv] at hsq
      refine hsq.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      unfold Q_orif
      rw [max_eq_left hs.1.le, max_eq_right (by linarith [hx.1, hs.2] : (0 : ℝ) ≤ x - s)]
      rfl
    have hd_orif1 : HasDerivAt (fun s : ℝ => Q_orif 1 s) (-1 / (2 * Real.sqrt (1 - r))) r := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) r := (hasDerivAt_id r).const_sub 1
      have hsq := (hasDerivAt_real_sqrt h1r_pos).comp r hsub
      have hderiv : 1 / (2 * Real.sqrt (1 - r)) * (-1) = -1 / (2 * Real.sqrt (1 - r)) := by ring
      rw [hderiv] at hsq
      refine hsq.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact Q_orif_one_of_mem_Icc_half hs.1.le hs.2.le
    have hd_dq : HasDerivAt deltaQ (dQ_weir_dr_at_one r - (-1 / (2 * Real.sqrt (1 - r)))) r :=
      (hasDerivAt_fun_sub hd_weir hd_orif1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hd_all : HasDerivAt (fun s => Q_blend x s) (dQ_blend_dr_high x r) r := by
      have h := hasDerivAt_fun_add hd_orifx (hd_dq.mul_const (1 - 4 * (x - 1)))
      have hderiv : -1 / (2 * Real.sqrt (x - r)) +
          (dQ_weir_dr_at_one r - -1 / (2 * Real.sqrt (1 - r))) * (1 - 4 * (x - 1)) =
          dQ_blend_dr_high x r := by
        unfold dQ_blend_dr_high; ring
      rw [hderiv] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hQ_blend_eq s)
    refine ⟨hd_all, ?_⟩
    unfold dQ_blend_dr_high
    have hbound_C := r_deriv_crown_mismatch_lt hr.1 hr.2
    have hxr_lt : x - r < 3 / 4 := by linarith [hx.2, hr.1]
    have hsqrt_lt : Real.sqrt (x - r) < Real.sqrt 3 / 2 := by
      calc Real.sqrt (x - r) < Real.sqrt (3 / 4) := Real.sqrt_lt_sqrt hxr_pos.le hxr_lt
      _ = Real.sqrt 3 / Real.sqrt 4 := Real.sqrt_div (by norm_num) 4
      _ = Real.sqrt 3 / 2 := by
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h4]
    have h1_gt : 1 / Real.sqrt 3 < 1 / (2 * Real.sqrt (x - r)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hwC : (1 - 4 * (x - 1)) * (1 / (2 * Real.sqrt (1 - r)) + dQ_weir_dr_at_one r) ≤
        1 / Real.sqrt 3 := by
      by_cases hC : 0 ≤ 1 / (2 * Real.sqrt (1 - r)) + dQ_weir_dr_at_one r
      · calc (1 - 4 * (x - 1)) * (1 / (2 * Real.sqrt (1 - r)) + dQ_weir_dr_at_one r)
            ≤ 1 * (1 / (2 * Real.sqrt (1 - r)) + dQ_weir_dr_at_one r) :=
              mul_le_mul_of_nonneg_right hw_le_one hC
        _ ≤ 1 / Real.sqrt 3 := by linarith
      · push Not at hC
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos hw_nonneg hC.le
        have hpos3 : 0 ≤ 1 / Real.sqrt 3 := by positivity
        linarith
    have hneg_lt : -1 / (2 * Real.sqrt (x - r)) < -(1 / Real.sqrt 3) := by
      have : -1 / (2 * Real.sqrt (x - r)) = -(1 / (2 * Real.sqrt (x - r))) := by ring
      linarith
    linarith

/-- T12.7c [H] For `x ∈ [1, 5 / 4]`, `r ↦ Q_blend x r` is continuous on `[0, 1]`. -/
theorem blend_continuous_in_r {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) (5 / 4)) :
    ContinuousOn (fun r => Q_blend x r) (Set.Icc (0 : ℝ) 1) := by
  have hQ_blend_eq : ∀ r, Q_blend x r = Q_orif x r + deltaQ r * (1 - 4 * (x - 1)) := by
    intro r
    unfold Q_blend
    have hnot1 : ¬ x < 1 := not_lt.mpr hx.1
    simp only [hnot1, ↓reduceIte]
    by_cases hlt : x < 5 / 4
    · simp only [hlt, ↓reduceIte]
    · have heq : x = 5 / 4 := le_antisymm hx.2 (not_lt.mp hlt)
      subst heq
      norm_num
  have hQ_orif_cont : ∀ z : ℝ, Continuous (fun r => Q_orif z r) := fun z => by
    unfold Q_orif
    exact Real.continuous_sqrt.comp
      (continuous_const.max (continuous_const.sub (continuous_id.max continuous_const)))
  have hQ_weir1_cont : ContinuousOn (fun r => Q_weir 1 r) (Set.Icc 0 1) := by
    have hform : ContinuousOn
        (fun r : ℝ => (1 / Real.sqrt 2) * (1 - r ^ (3 / 2 : ℝ)) ^ villemonteExp) (Set.Icc 0 1) :=
      continuousOn_const.mul
        ((Real.continuous_rpow_const (by unfold villemonteExp; norm_num)).comp_continuousOn
          (continuousOn_const.sub
            (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousOn))
    refine hform.congr fun r hr => ?_
    dsimp only
    by_cases hr0 : r = 0
    · subst hr0
      rw [Q_weir_one_of_nonpos le_rfl, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), sub_zero,
        Real.one_rpow, mul_one]
    · by_cases hr1 : r = 1
      · subst hr1
        unfold Q_weir sub
        have hnot0 : ¬ (1 : ℝ) ≤ 0 := by norm_num
        simp only [hnot0, le_rfl, ↓reduceIte]
        rw [Real.one_rpow, sub_self, Real.zero_rpow (by unfold villemonteExp; norm_num)]
        ring
      · exact Q_weir_one_of_mem_Ioo (lt_of_le_of_ne hr.1 (Ne.symm hr0)) (lt_of_le_of_ne hr.2 hr1)
  have h1 : ContinuousOn (fun r => Q_orif x r + (Q_weir 1 r - Q_orif 1 r) * (1 - 4 * (x - 1)))
      (Set.Icc 0 1) :=
    (hQ_orif_cont x).continuousOn.add
      ((hQ_weir1_cont.sub (hQ_orif_cont 1).continuousOn).mul continuousOn_const)
  exact h1.congr fun r _ => hQ_blend_eq r

/-- T12.7b [H] For `x ∈ [1, 5 / 4]`, `r ↦ Q_blend x r` is antitone on `[0, 1]`. -/
theorem blend_antitoneOn_r {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) (5 / 4)) :
    AntitoneOn (fun r => Q_blend x r) (Set.Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun r => Q_blend x r) (Set.Icc 0 1) := blend_continuous_in_r hx
  have hderivs := blend_deriv_r_nonpos hx
  have hlow : AntitoneOn (fun r => Q_blend x r) (Set.Icc 0 (1 / 2)) :=
    antitoneOn_Icc_of_hasDerivAt_nonpos
      (hcont.mono (Set.Icc_subset_Icc_right (by norm_num)))
      (fun r hr => hderivs.1 r hr)
  have hhigh : AntitoneOn (fun r => Q_blend x r) (Set.Icc (1 / 2) 1) :=
    antitoneOn_Icc_of_hasDerivAt_nonpos
      (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
      (fun r hr => ⟨(hderivs.2 r hr).1, (hderivs.2 r hr).2.le⟩)
  exact antitoneOn_Icc_union (by norm_num) (by norm_num) hlow hhigh

/-- T12.8 [H] Dimensional scale invariance: for any valid side orifice (no flap gate) and any
gate setting `s ∈ (0, 1]`, scaling by `C_d, A_eff, g, D_full` preserves exact scaling, crown
continuity, free-flow/submerged agreement, strict `h1`-monotonicity, `h2`-antitonicity, and
strictly positive SWMM stored `Link[j].dqdh` (`Xnode[i].sumdqdh` denominator in `dynwave.c`). -/
theorem blend_dimensional_scale_invariance (p : SideOrificeParams) (hp : p.Valid) :
    (∀ h1 h2, Q_blend_dim p h1 h2 =
        p.cOrif * Real.sqrt p.D_eff *
          Q_blend ((h1 - p.hcrest) / p.D_eff) ((h2 - p.hcrest) / p.D_eff)) ∧
    (∀ h2, ContinuousOn (fun h1 => Q_blend_dim p h1 h2) (Set.Ici p.hcrest) ∧
        Q_blend_dim p p.hcrown h2 = Q_weir_dim p p.hcrown h2 ∧
        Q_blend_dim p (p.hcrown + p.blendSpan) h2 = Q_orif_dim p (p.hcrown + p.blendSpan) h2) ∧
    (∀ h2, h2 ≤ p.hcrest ∨ p.hcrown ≤ h2 →
        deltaQ_dim p h2 = 0 ∧ ∀ h1, p.hcrown ≤ h1 → Q_blend_dim p h1 h2 = Q_orif_dim p h1 h2) ∧
    (∀ h2, StrictMonoOn (fun h1 => Q_blend_dim p h1 h2) (Set.Ici (max p.hcrest h2))) ∧
    (∀ h1 ∈ Set.Icc p.hcrown (p.hcrown + p.blendSpan),
        AntitoneOn (fun h2 => Q_blend_dim p h1 h2) (Set.Icc p.hcrest p.hcrown)) ∧
    (∀ h2 ∈ Set.Ioo p.hcrest p.hcrown, ∀ h1 ∈ Set.Ioo p.hcrown (p.hcrown + p.blendSpan),
        HasDerivAt (fun h => Q_blend_dim p h h2) (dqdh_blend_dim p h1 h2) h1 ∧
        0 < dqdh_blend_dim p h1 h2) := by
  have hDeff_pos : 0 < p.D_eff := mul_pos hp.hs_pos hp.hD
  have hcOrif_pos : 0 < p.cOrif := by
    unfold SideOrificeParams.cOrif
    have := hp.hCd; have := hp.hA; have := hp.hg
    positivity
  have hscale_pos : 0 < p.cOrif * Real.sqrt p.D_eff :=
    mul_pos hcOrif_pos (Real.sqrt_pos.mpr hDeff_pos)
  have hQ_weir_scale : ∀ h1 h2, Q_weir_dim p h1 h2 =
      p.cOrif * Real.sqrt p.D_eff *
        Q_weir ((h1 - p.hcrest) / p.D_eff) ((h2 - p.hcrest) / p.D_eff) := by
    intro h1 h2
    unfold Q_weir_dim Q_weir SideOrificeParams.cWeir
    rw [Real.sqrt_div hDeff_pos.le 2]
    ring
  have hQ_orif_scale : ∀ h1 h2, Q_orif_dim p h1 h2 =
      p.cOrif * Real.sqrt p.D_eff *
        Q_orif ((h1 - p.hcrest) / p.D_eff) ((h2 - p.hcrest) / p.D_eff) := by
    intro h1 h2
    unfold Q_orif_dim Q_orif
    have hmid_eq : p.hmidpt = p.hcrest + p.D_eff / 2 := by
      unfold SideOrificeParams.hmidpt SideOrificeParams.hcrown
      ring
    have hdiff : h1 - max h2 p.hmidpt =
        p.D_eff * ((h1 - p.hcrest) / p.D_eff - max ((h2 - p.hcrest) / p.D_eff) (1 / 2)) := by
      have hmax : max h2 p.hmidpt = p.hcrest + p.D_eff * max ((h2 - p.hcrest) / p.D_eff) (1 / 2) := by
        rw [mul_max_of_nonneg _ _ hDeff_pos.le, add_max, hmid_eq]
        have h1' : p.hcrest + p.D_eff * ((h2 - p.hcrest) / p.D_eff) = h2 := by
          field_simp [hDeff_pos.ne']; ring
        have h2' : p.hcrest + p.D_eff * (1 / 2) = p.hcrest + p.D_eff / 2 := by ring
        rw [h1', h2']
      rw [hmax]
      field_simp [hDeff_pos.ne']
      ring
    have hmax_mul : max (0 : ℝ)
        (p.D_eff * ((h1 - p.hcrest) / p.D_eff - max ((h2 - p.hcrest) / p.D_eff) (1 / 2))) =
        p.D_eff * max (0 : ℝ)
          ((h1 - p.hcrest) / p.D_eff - max ((h2 - p.hcrest) / p.D_eff) (1 / 2)) := by
      rw [mul_max_of_nonneg _ _ hDeff_pos.le, mul_zero]
    rw [hdiff, hmax_mul, Real.sqrt_mul hDeff_pos.le]
    ring
  have hdelta_scale : ∀ h2, deltaQ_dim p h2 =
      p.cOrif * Real.sqrt p.D_eff * deltaQ ((h2 - p.hcrest) / p.D_eff) := by
    intro h2
    unfold deltaQ_dim deltaQ
    rw [hQ_weir_scale, hQ_orif_scale]
    have h1 : (p.hcrown - p.hcrest) / p.D_eff = 1 := by
      unfold SideOrificeParams.hcrown
      field_simp [hDeff_pos.ne']
      ring
    rw [h1]
    ring
  have hblend_scale : ∀ h1 h2, Q_blend_dim p h1 h2 =
      p.cOrif * Real.sqrt p.D_eff *
        Q_blend ((h1 - p.hcrest) / p.D_eff) ((h2 - p.hcrest) / p.D_eff) := by
    intro h1 h2
    unfold Q_blend_dim Q_blend
    have hiff1 : h1 < p.hcrown ↔ (h1 - p.hcrest) / p.D_eff < 1 := by
      unfold SideOrificeParams.hcrown
      rw [div_lt_one hDeff_pos]
      constructor <;> intro h <;> linarith
    have hiff2 : h1 < p.hcrown + p.blendSpan ↔ (h1 - p.hcrest) / p.D_eff < 5 / 4 := by
      unfold SideOrificeParams.hcrown SideOrificeParams.blendSpan
      rw [div_lt_iff₀ hDeff_pos]
      constructor <;> intro h <;> linarith
    by_cases hc1 : h1 < p.hcrown
    · have hc1' : (h1 - p.hcrest) / p.D_eff < 1 := hiff1.mp hc1
      simp only [hc1, hc1', ↓reduceIte]
      exact hQ_weir_scale h1 h2
    · have hc1' : ¬ (h1 - p.hcrest) / p.D_eff < 1 := mt hiff1.mpr hc1
      simp only [hc1, hc1', ↓reduceIte]
      by_cases hc2 : h1 < p.hcrown + p.blendSpan
      · have hc2' : (h1 - p.hcrest) / p.D_eff < 5 / 4 := hiff2.mp hc2
        simp only [hc2, hc2', ↓reduceIte]
        rw [hQ_orif_scale, hdelta_scale]
        have hlin : (h1 - p.hcrown) / p.blendSpan = 4 * ((h1 - p.hcrest) / p.D_eff - 1) := by
          unfold SideOrificeParams.hcrown SideOrificeParams.blendSpan
          field_simp [hDeff_pos.ne']
          ring
        rw [hlin]
        ring
      · have hc2' : ¬ (h1 - p.hcrest) / p.D_eff < 5 / 4 := mt hiff2.mpr hc2
        simp only [hc2, hc2', ↓reduceIte]
        exact hQ_orif_scale h1 h2
  refine ⟨hblend_scale, ?_, ?_, ?_, ?_, ?_⟩
  · intro h2
    set r : ℝ := (h2 - p.hcrest) / p.D_eff
    have hcont : ContinuousOn (fun h1 => Q_blend_dim p h1 h2) (Set.Ici p.hcrest) := by
      have hmap : ContinuousOn (fun h1 : ℝ => (h1 - p.hcrest) / p.D_eff) (Set.Ici p.hcrest) :=
        (continuousOn_id.sub continuousOn_const).div_const p.D_eff
      have hmaps : Set.MapsTo (fun h1 : ℝ => (h1 - p.hcrest) / p.D_eff) (Set.Ici p.hcrest) (Set.Ici 0) :=
        fun h1 hh1 => div_nonneg (sub_nonneg.mpr hh1) hDeff_pos.le
      have hcomp := ((blend_continuous_in_x r).1.comp hmap hmaps).const_mul (p.cOrif * Real.sqrt p.D_eff)
      exact hcomp.congr fun h1 _ => hblend_scale h1 h2
    refine ⟨hcont, ?_, ?_⟩
    · rw [hblend_scale, hQ_weir_scale]
      have h1 : (p.hcrown - p.hcrest) / p.D_eff = 1 := by
        unfold SideOrificeParams.hcrown; field_simp [hDeff_pos.ne']; ring
      rw [h1, (blend_continuous_in_x _).2.1]
    · rw [hblend_scale, hQ_orif_scale]
      have h54 : (p.hcrown + p.blendSpan - p.hcrest) / p.D_eff = 5 / 4 := by
        unfold SideOrificeParams.hcrown SideOrificeParams.blendSpan; field_simp [hDeff_pos.ne']; ring
      rw [h54, (blend_continuous_in_x _).2.2]
  · intro h2 hh2
    rcases hh2 with hle | hge
    · have hr : (h2 - p.hcrest) / p.D_eff ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hDeff_pos.le
      have hff := blend_free_flow_exact hr
      refine ⟨by rw [hdelta_scale, hff.1, mul_zero], fun h1 hh1 => ?_⟩
      have hx : 1 ≤ (h1 - p.hcrest) / p.D_eff := by
        unfold SideOrificeParams.hcrown at hh1
        rw [one_le_div hDeff_pos]
        linarith
      rw [hblend_scale, hQ_orif_scale, hff.2 _ hx]
    · have hr : 1 ≤ (h2 - p.hcrest) / p.D_eff := by
        unfold SideOrificeParams.hcrown at hge
        rw [one_le_div hDeff_pos]
        linarith
      have hsub := blend_submerged_exact hr
      refine ⟨by rw [hdelta_scale, hsub.1, mul_zero], fun h1 hh1 => ?_⟩
      have hx : 1 ≤ (h1 - p.hcrest) / p.D_eff := by
        unfold SideOrificeParams.hcrown at hh1
        rw [one_le_div hDeff_pos]
        linarith
      rw [hblend_scale, hQ_orif_scale, hsub.2.1 _ hx]
  · intro h2 a ha b hb hab
    dsimp only
    rw [hblend_scale a h2, hblend_scale b h2]
    have ha' : max 0 ((h2 - p.hcrest) / p.D_eff) ≤ (a - p.hcrest) / p.D_eff := by
      rw [max_le_iff]
      have ha1 : p.hcrest ≤ a := le_trans (le_max_left _ _) ha
      have ha2 : h2 ≤ a := le_trans (le_max_right _ _) ha
      exact ⟨div_nonneg (by linarith) hDeff_pos.le,
        div_le_div_of_nonneg_right (by linarith) hDeff_pos.le⟩
    have hb' : max 0 ((h2 - p.hcrest) / p.D_eff) ≤ (b - p.hcrest) / p.D_eff := by
      rw [max_le_iff]
      have hb1 : p.hcrest ≤ b := le_trans (le_max_left _ _) hb
      have hb2 : h2 ≤ b := le_trans (le_max_right _ _) hb
      exact ⟨div_nonneg (by linarith) hDeff_pos.le,
        div_le_div_of_nonneg_right (by linarith) hDeff_pos.le⟩
    have hlt : (a - p.hcrest) / p.D_eff < (b - p.hcrest) / p.D_eff :=
      div_lt_div_of_pos_right (by linarith) hDeff_pos
    exact mul_lt_mul_of_pos_left (blend_strictMonoOn_x _ ha' hb' hlt) hscale_pos
  · intro h1 hh1 a ha b hb hab
    dsimp only
    rw [hblend_scale h1 a, hblend_scale h1 b]
    have hx : (h1 - p.hcrest) / p.D_eff ∈ Set.Icc (1 : ℝ) (5 / 4) := by
      unfold SideOrificeParams.hcrown SideOrificeParams.blendSpan at hh1
      constructor
      · rw [one_le_div hDeff_pos]; linarith [hh1.1]
      · rw [div_le_iff₀ hDeff_pos]; linarith [hh1.2]
    have ha' : (a - p.hcrest) / p.D_eff ∈ Set.Icc (0 : ℝ) 1 := by
      unfold SideOrificeParams.hcrown at ha
      exact ⟨div_nonneg (by linarith [ha.1]) hDeff_pos.le, (div_le_one hDeff_pos).mpr (by linarith [ha.2])⟩
    have hb' : (b - p.hcrest) / p.D_eff ∈ Set.Icc (0 : ℝ) 1 := by
      unfold SideOrificeParams.hcrown at hb
      exact ⟨div_nonneg (by linarith [hb.1]) hDeff_pos.le, (div_le_one hDeff_pos).mpr (by linarith [hb.2])⟩
    have hle : (a - p.hcrest) / p.D_eff ≤ (b - p.hcrest) / p.D_eff :=
      div_le_div_of_nonneg_right (by linarith) hDeff_pos.le
    exact mul_le_mul_of_nonneg_left (blend_antitoneOn_r hx ha' hb' hle) hscale_pos.le
  · intro h2 hh2 h1 hh1
    set r : ℝ := (h2 - p.hcrest) / p.D_eff
    set x : ℝ := (h1 - p.hcrest) / p.D_eff
    have hr : r ∈ Set.Ioo (0 : ℝ) 1 := by
      unfold SideOrificeParams.hcrown at hh2
      exact ⟨div_pos (by linarith [hh2.1]) hDeff_pos, (div_lt_one hDeff_pos).mpr (by linarith [hh2.2])⟩
    have hx : x ∈ Set.Ioo (1 : ℝ) (5 / 4) := by
      unfold SideOrificeParams.hcrown SideOrificeParams.blendSpan at hh1
      exact ⟨(one_lt_div hDeff_pos).mpr (by linarith [hh1.1]), (div_lt_iff₀ hDeff_pos).mpr (by linarith [hh1.2])⟩
    have hd_norm := blend_deriv_x_pos hr hx
    have hd_aff : HasDerivAt (fun h : ℝ => (h - p.hcrest) / p.D_eff) (1 / p.D_eff) h1 := by
      simpa using ((hasDerivAt_id h1).sub_const p.hcrest).div_const p.D_eff
    have hd_comp : HasDerivAt (fun h => Q_blend_dim p h h2)
        (p.cOrif * Real.sqrt p.D_eff *
          ((1 / (2 * Real.sqrt (x - max r (1 / 2))) - 4 * deltaQ r) * (1 / p.D_eff))) h1 := by
      exact ((hd_norm.1.comp h1 hd_aff).const_mul (p.cOrif * Real.sqrt p.D_eff)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun h => hblend_scale h h2)
    have hderiv_eq : p.cOrif * Real.sqrt p.D_eff *
        ((1 / (2 * Real.sqrt (x - max r (1 / 2))) - 4 * deltaQ r) * (1 / p.D_eff)) =
        dqdh_blend_dim p h1 h2 := by
      have hmid_eq : p.hmidpt = p.hcrest + p.D_eff / 2 := by
        unfold SideOrificeParams.hmidpt SideOrificeParams.hcrown; ring
      have hdiff : h1 - max h2 p.hmidpt = p.D_eff * (x - max r (1 / 2)) := by
        have hmax : max h2 p.hmidpt = p.hcrest + p.D_eff * max r (1 / 2) := by
          rw [mul_max_of_nonneg _ _ hDeff_pos.le, add_max, hmid_eq]
          have h1' : p.hcrest + p.D_eff * r = h2 := by dsimp [r]; field_simp [hDeff_pos.ne']; ring
          have h2' : p.hcrest + p.D_eff * (1 / 2) = p.hcrest + p.D_eff / 2 := by ring
          rw [h1', h2']
        rw [hmax]
        dsimp [x]
        field_simp [hDeff_pos.ne']
        ring
      have hxm_pos : 0 < x - max r (1 / 2) := by
        have := max_lt hr.2 (by norm_num : (1 / 2 : ℝ) < 1)
        linarith [hx.1]
      unfold dqdh_blend_dim SideOrificeParams.blendSpan
      rw [hdiff, Real.sqrt_mul hDeff_pos.le, hdelta_scale h2]
      have hsqD_ne : Real.sqrt p.D_eff ≠ 0 := (Real.sqrt_pos.mpr hDeff_pos).ne'
      have hsqxm_ne : Real.sqrt (x - max r (1 / 2)) ≠ 0 := (Real.sqrt_pos.mpr hxm_pos).ne'
      have hD_sq : Real.sqrt p.D_eff * Real.sqrt p.D_eff = p.D_eff := Real.mul_self_sqrt hDeff_pos.le
      field_simp [hDeff_pos.ne', hsqD_ne, hsqxm_ne]
      nlinarith [hD_sq]
    rw [hderiv_eq] at hd_comp
    refine ⟨hd_comp, ?_⟩
    rw [← hderiv_eq]
    exact mul_pos hscale_pos (mul_pos hd_norm.2 (one_div_pos.mpr hDeff_pos))

/-- T12.9a [H] The cubic smoothstep blend variant (not in the C patch; `C^1` at `x = 5 / 4`
only) also has strictly positive `x`-derivative across `(1, 5 / 4)` for all `r ∈ (0, 1)`. -/
theorem smoothstep_deriv_x_pos {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ioo (1 : ℝ) (5 / 4)) :
    HasDerivAt (fun t => Q_smooth t r) (dQ_smooth_dx x r) x ∧ 0 < dQ_smooth_dx x r := by
  have hm_lt : max r (1 / 2) < x := lt_trans (max_lt hr.2 (by norm_num)) hx.1
  have hd_orif := hasDerivAt_Q_orif_x hm_lt
  have hd_w : ∀ t : ℝ, HasDerivAt w_smooth (-6 * t * (1 - t)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) ((-1) * (1 - t) + (1 - t) * (-1)) t :=
      (hasDerivAt_fun_mul h1 h1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => by ring)
    have h3 : HasDerivAt (fun u : ℝ => 1 + 2 * u) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1 : ℝ)
    have hprod := hasDerivAt_fun_mul h2 h3
    have hderiv : ((-1) * (1 - t) + (1 - t) * (-1)) * (1 + 2 * t) + (1 - t) ^ 2 * 2 =
        -6 * t * (1 - t) := by ring
    rw [hderiv] at hprod
    exact hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hd_aff : HasDerivAt (fun u : ℝ => 4 * (u - 1)) 4 x := by
    simpa using ((hasDerivAt_id x).sub_const 1).const_mul (4 : ℝ)
  have hd_comp : HasDerivAt (fun u : ℝ => deltaQ r * w_smooth (4 * (u - 1)))
      (deltaQ r * (-6 * (4 * (x - 1)) * (1 - 4 * (x - 1)) * 4)) x :=
    (((hd_w (4 * (x - 1))).comp x hd_aff).const_mul (deltaQ r)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hd_sum : HasDerivAt (fun u => Q_orif u r + deltaQ r * w_smooth (4 * (u - 1)))
      (dQ_smooth_dx x r) x := by
    have h := hasDerivAt_fun_add hd_orif hd_comp
    have hderiv : 1 / (2 * Real.sqrt (x - max r (1 / 2))) +
        deltaQ r * (-6 * (4 * (x - 1)) * (1 - 4 * (x - 1)) * 4) = dQ_smooth_dx x r := by
      unfold dQ_smooth_dx; ring
    rwa [hderiv] at h
  have hd_smooth : HasDerivAt (fun u => Q_smooth u r) (dQ_smooth_dx x r) x := by
    refine hd_sum.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    unfold Q_smooth
    have hnot1 : ¬ u < 1 := not_lt.mpr hu.1.le
    simp only [hnot1, hu.2, ↓reduceIte]
  refine ⟨hd_smooth, ?_⟩
  unfold dQ_smooth_dx
  set t : ℝ := 4 * (x - 1)
  have ht0 : 0 < t := by dsimp [t]; linarith [hx.1]
  have ht1 : t < 1 := by dsimp [t]; linarith [hx.2]
  have hprod_le : 24 * t * (1 - t) ≤ 6 := by nlinarith [sq_nonneg (2 * t - 1)]
  have hprod_pos : 0 < 24 * t * (1 - t) := by nlinarith
  have h1 := half_inv_sqrt_gt_half hr hx
  have h2 := deltaQ_lt_one_twentieth hr
  by_cases hdq : 0 ≤ deltaQ r
  · have hbound : 24 * t * (1 - t) * deltaQ r ≤ 6 * (1 / 20) := by nlinarith
    linarith
  · push Not at hdq
    have hneg : 24 * t * (1 - t) * deltaQ r < 0 := mul_neg_of_pos_of_neg hprod_pos hdq
    linarith

/-- T12.9b [H] At the top of the blend band `x = 5 / 4`, the cubic smoothstep blend matches both
the value and the first derivative of `Q_orif`. -/
theorem smoothstep_c1_at_top {r : ℝ} (hr : r < 5 / 4) :
    Q_smooth (5 / 4) r = Q_orif (5 / 4) r ∧
    HasDerivAt (fun t => Q_smooth t r) (1 / (2 * Real.sqrt (5 / 4 - max r (1 / 2)))) (5 / 4) ∧
    HasDerivAt (fun t => Q_orif t r) (1 / (2 * Real.sqrt (5 / 4 - max r (1 / 2)))) (5 / 4) := by
  have hat54 : Q_smooth (5 / 4) r = Q_orif (5 / 4) r := by
    unfold Q_smooth
    norm_num
  have hm_lt : max r (1 / 2) < 5 / 4 := max_lt hr (by norm_num)
  have hd_orif := hasDerivAt_Q_orif_x hm_lt
  refine ⟨hat54, ?_, hd_orif⟩
  have hright : HasDerivWithinAt (fun t => Q_smooth t r)
      (1 / (2 * Real.sqrt (5 / 4 - max r (1 / 2)))) (Set.Ici (5 / 4)) (5 / 4) := by
    refine hd_orif.hasDerivWithinAt.congr (fun t ht => ?_) hat54
    unfold Q_smooth
    have h1 : ¬ t < 1 := by linarith [Set.mem_Ici.mp ht]
    have h2 : ¬ t < 5 / 4 := not_lt.mpr ht
    simp only [h1, h2, ↓reduceIte]
  have hleft : HasDerivWithinAt (fun t => Q_smooth t r)
      (1 / (2 * Real.sqrt (5 / 4 - max r (1 / 2)))) (Set.Iic (5 / 4)) (5 / 4) := by
    have hd_w : HasDerivAt w_smooth 0 1 := by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) 1 := (hasDerivAt_id 1).const_sub 1
      have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) ((-1) * (1 - 1) + (1 - 1) * (-1)) 1 :=
        (hasDerivAt_fun_mul h1 h1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => by ring)
      have h3 : HasDerivAt (fun u : ℝ => 1 + 2 * u) 2 1 := by
        simpa using ((hasDerivAt_id 1).const_mul (2 : ℝ)).const_add (1 : ℝ)
      have hprod := hasDerivAt_fun_mul h2 h3
      have hderiv : ((-1) * (1 - 1) + (1 - 1) * (-1)) * (1 + 2 * 1) + (1 - 1) ^ 2 * 2 = (0 : ℝ) := by
        norm_num
      rw [hderiv] at hprod
      exact hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hd_aff : HasDerivAt (fun u : ℝ => 4 * (u - 1)) 4 (5 / 4) := by
      simpa using ((hasDerivAt_id (5 / 4 : ℝ)).sub_const 1).const_mul (4 : ℝ)
    have h4eq : (4 : ℝ) * (5 / 4 - 1) = 1 := by norm_num
    have hd_comp : HasDerivAt (fun u => deltaQ r * w_smooth (4 * (u - 1))) 0 (5 / 4) := by
      have h := ((h4eq ▸ hd_w).comp (5 / 4) hd_aff).const_mul (deltaQ r)
      have h0 : deltaQ r * ((0 : ℝ) * 4) = 0 := by ring
      rw [h0] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hd_sum : HasDerivAt (fun u => Q_orif u r + deltaQ r * w_smooth (4 * (u - 1)))
        (1 / (2 * Real.sqrt (5 / 4 - max r (1 / 2)))) (5 / 4) := by
      have h := hasDerivAt_fun_add hd_orif hd_comp
      rwa [add_zero] at h
    have hsum_val : Q_orif (5 / 4) r + deltaQ r * w_smooth (4 * (5 / 4 - 1)) = Q_smooth (5 / 4) r := by
      rw [hat54]
      unfold w_smooth
      norm_num
    refine hd_sum.hasDerivWithinAt.congr_of_eventuallyEq ?_ hsum_val.symm
    have hmem : Set.Ioc (1 : ℝ) (5 / 4) ∈ nhdsWithin (5 / 4 : ℝ) (Set.Iic (5 / 4)) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Ioi 1, IsOpen.mem_nhds isOpen_Ioi (by norm_num), ?_⟩
      intro u hu
      exact ⟨hu.1, hu.2⟩
    filter_upwards [hmem] with u hu
    unfold Q_smooth
    have hnot1 : ¬ u < 1 := not_lt.mpr hu.1.le
    simp only [hnot1, ↓reduceIte]
    by_cases hlt : u < 5 / 4
    · simp only [hlt, ↓reduceIte]
    · have heq : u = 5 / 4 := le_antisymm hu.2 (not_lt.mp hlt)
      subst heq
      unfold w_smooth
      norm_num
  have huniv := hleft.union hright
  rw [Set.Iic_union_Ici] at huniv
  exact hasDerivWithinAt_univ.mp huniv

end FloodLeanSwmm.SwmmSideOrifice
