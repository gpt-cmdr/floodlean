module

public import FloodLeanBenchmark1d2d.Spec.A1F04x_Swashes
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A1F-040..043 prover file for `Swashes`. Leaf lemmas first, then the frozen statements
under their frozen names. With `q^2 = g hc^3`:
`E(h) - 3 hc/2 = (h - hc)^2 (2 h + hc) / (2 h^2)` and
`E(a) - E(b) = (b - a) (hc^3 (a + b) - 2 a^2 b^2) / (2 a^2 b^2)`. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Swashes

-- ---- leaf lemmas

private lemma qsq_eq (p : FlowParams) (hp : p.Valid) {hc : ℝ} (hc' : p.IsCritical hc) :
    p.q ^ 2 = p.g * hc ^ 3 := by
  rw [hc'.2]; field_simp [hp.hg.ne']

private lemma head_sub_min (p : FlowParams) (hp : p.Valid) {hc : ℝ} (hc' : p.IsCritical hc)
    {h : ℝ} (hh : 0 < h) :
    headFn p.g p.q h - 3 * hc / 2 = (h - hc) ^ 2 * (2 * h + hc) / (2 * h ^ 2) := by
  have hg := hp.hg
  unfold headFn
  rw [qsq_eq p hp hc']
  field_simp
  ring

private lemma head_diff (p : FlowParams) (hp : p.Valid) {hc : ℝ} (hc' : p.IsCritical hc)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    headFn p.g p.q a - headFn p.g p.q b =
      (b - a) * (hc ^ 3 * (a + b) - 2 * a ^ 2 * b ^ 2) / (2 * a ^ 2 * b ^ 2) := by
  have hg := hp.hg
  unfold headFn
  rw [qsq_eq p hp hc']
  field_simp
  ring

private lemma head_continuousOn (p : FlowParams) (hp : p.Valid) (s : Set ℝ)
    (hs : ∀ x ∈ s, 0 < x) : ContinuousOn (headFn p.g p.q) s := by
  have hg := hp.hg
  unfold headFn
  apply ContinuousOn.add _ continuousOn_id
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro x hx
  have := hs x hx
  positivity

private lemma bump_le (x : ℝ) : bump x ≤ 1 / 5 := by
  unfold bump
  split_ifs
  · nlinarith [sq_nonneg (x - 10)]
  · norm_num

private lemma crit_unique (p : FlowParams) {a b : ℝ} (ha : p.IsCritical a) (hb : p.IsCritical b) :
    a = b := by
  have h3 : a ^ 3 = b ^ 3 := by rw [ha.2, hb.2]
  exact (pow_left_inj₀ ha.1.le hb.1.le (by norm_num)).mp h3

-- ---- frozen statements

theorem critical_exists_unique (p : FlowParams) (hp : p.Valid) : ∃! hc, p.IsCritical hc := by
  have hpos : 0 < p.q ^ 2 / p.g := by have := hp.hg; have := hp.hq; positivity
  refine ⟨(p.q ^ 2 / p.g) ^ ((3 : ℕ)⁻¹ : ℝ), ⟨Real.rpow_pos_of_pos hpos _, ?_⟩,
    fun y hy => crit_unique p hy ⟨Real.rpow_pos_of_pos hpos _, ?_⟩⟩
  · exact Real.rpow_inv_natCast_pow hpos.le (by norm_num)
  · exact Real.rpow_inv_natCast_pow hpos.le (by norm_num)

theorem head_min (p : FlowParams) (hp : p.Valid) {hc : ℝ} (hc' : p.IsCritical hc)
    {h : ℝ} (hh : 0 < h) :
    3 * hc / 2 ≤ headFn p.g p.q h ∧ (headFn p.g p.q h = 3 * hc / 2 ↔ h = hc) := by
  have e := head_sub_min p hp hc' hh
  have hc0 := hc'.1
  have hnn : 0 ≤ (h - hc) ^ 2 * (2 * h + hc) / (2 * h ^ 2) := by positivity
  refine ⟨by linarith, ⟨fun heq => ?_, fun heq => ?_⟩⟩
  · have hz : (h - hc) ^ 2 * (2 * h + hc) / (2 * h ^ 2) = 0 := by linarith
    rw [div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · rcases mul_eq_zero.mp hz with hz | hz
      · nlinarith [pow_eq_zero_iff (n := 2) (a := h - hc) (by norm_num) |>.mp hz]
      · linarith
    · have : 0 < 2 * h ^ 2 := by positivity
      linarith
  · subst heq
    have : (h - h) ^ 2 * (2 * h + h) / (2 * h ^ 2) = 0 := by simp
    linarith

theorem head_strictAntiOn_super (p : FlowParams) (hp : p.Valid) {hc : ℝ}
    (hc' : p.IsCritical hc) : StrictAntiOn (headFn p.g p.q) (Set.Ioc 0 hc) := by
  intro a ha b hb hab
  have a0 := ha.1
  have b0 := hb.1
  have hbc := hb.2
  have hc0 := hc'.1
  have e := head_diff p hp hc' a0 b0
  have key : 2 * a ^ 2 * b ^ 2 < hc ^ 3 * (a + b) := by
    have h1 : 2 * a * b ≤ b * (a + b) := by nlinarith
    have h2 : a * b < hc ^ 2 := by nlinarith
    have h3 : b * (a + b) ≤ hc * (a + b) := by nlinarith
    have hab0 : 0 < a * b := by positivity
    have h4 : 2 * a ^ 2 * b ^ 2 ≤ a * b * (hc * (a + b)) := by nlinarith
    have h5 : a * b * (hc * (a + b)) < hc ^ 2 * (hc * (a + b)) := by
      apply mul_lt_mul_of_pos_right h2; positivity
    nlinarith
  have : 0 < (b - a) * (hc ^ 3 * (a + b) - 2 * a ^ 2 * b ^ 2) / (2 * a ^ 2 * b ^ 2) := by
    apply div_pos (mul_pos (by linarith) (by linarith)); positivity
  linarith

theorem head_strictMonoOn_sub (p : FlowParams) (hp : p.Valid) {hc : ℝ}
    (hc' : p.IsCritical hc) : StrictMonoOn (headFn p.g p.q) (Set.Ici hc) := by
  intro a ha b hb hab
  have hc0 := hc'.1
  have hca : hc ≤ a := ha
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have e := head_diff p hp hc' a0 b0
  have key : hc ^ 3 * (a + b) < 2 * a ^ 2 * b ^ 2 := by
    have h1 : a * (a + b) ≤ 2 * a * b := by nlinarith
    have h2 : hc ^ 2 < a * b := by nlinarith
    have h3 : hc * (a + b) ≤ a * (a + b) := by nlinarith
    have h5 : hc ^ 2 * (hc * (a + b)) < a * b * (hc * (a + b)) := by
      apply mul_lt_mul_of_pos_right h2; positivity
    have h6 : a * b * (hc * (a + b)) ≤ a * b * (2 * a * b) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have : (b - a) * (hc ^ 3 * (a + b) - 2 * a ^ 2 * b ^ 2) / (2 * a ^ 2 * b ^ 2) < 0 := by
    apply div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    positivity
  linarith

theorem two_branches (p : FlowParams) (hp : p.Valid) {hc : ℝ} (hc' : p.IsCritical hc)
    {H : ℝ} (hH : 3 * hc / 2 < H) :
    (∃! h, hc < h ∧ headFn p.g p.q h = H) ∧ (∃! h, 0 < h ∧ h < hc ∧ headFn p.g p.q h = H) :=
  by
  have hg := hp.hg
  have hq := hp.hq
  have hc0 := hc'.1
  have H0 : 0 < H := by linarith
  have Ehc : headFn p.g p.q hc = 3 * hc / 2 := by
    have := head_sub_min p hp hc' hc0; simp at this; linarith
  constructor
  · -- subcritical: IVT on [hc, H]
    have hcH : hc ≤ H := by linarith
    have EH : H < headFn p.g p.q H := by
      unfold headFn
      have : 0 < p.q ^ 2 / (2 * p.g * H ^ 2) := by positivity
      linarith
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hcH
      (head_continuousOn p hp _ (fun x hx => lt_of_lt_of_le hc0 hx.1))
      (show H ∈ Set.Icc (headFn p.g p.q hc) (headFn p.g p.q H) from ⟨by linarith, EH.le⟩)
    have cne : c ≠ hc := by rintro rfl; linarith
    refine ⟨c, ⟨lt_of_le_of_ne hc1.1 (Ne.symm cne), hc2⟩, ?_⟩
    rintro y ⟨hy, hy2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := head_strictMonoOn_sub p hp hc' (show hc ≤ y from hy.le) (show hc ≤ c from hc1.1) hlt
      linarith
    · have := head_strictMonoOn_sub p hp hc' (show hc ≤ c from hc1.1) (show hc ≤ y from hy.le) hgt
      linarith
  · -- supercritical: IVT on [s, hc] with s = sqrt(q^2/(2 g H))
    set s := Real.sqrt (p.q ^ 2 / (2 * p.g * H)) with hs
    have s0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have ssq : s ^ 2 = p.q ^ 2 / (2 * p.g * H) := Real.sq_sqrt (by positivity)
    have shc : s < hc := by
      have : s ^ 2 < hc ^ 2 := by
        rw [ssq, qsq_eq p hp hc', div_lt_iff₀ (by positivity)]
        nlinarith [pow_pos hc0 2, mul_pos hg (pow_pos hc0 2)]
      nlinarith
    have Es : H < headFn p.g p.q s := by
      unfold headFn
      have : p.q ^ 2 / (2 * p.g * s ^ 2) = H := by
        rw [ssq]; field_simp
      linarith
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' shc.le
      (head_continuousOn p hp _ (fun x hx => lt_of_lt_of_le s0 hx.1))
      (show H ∈ Set.Icc (headFn p.g p.q hc) (headFn p.g p.q s) from ⟨by linarith, Es.le⟩)
    have cne : c ≠ hc := by rintro rfl; linarith
    have c0 : 0 < c := lt_of_lt_of_le s0 hc1.1
    refine ⟨c, ⟨c0, lt_of_le_of_ne hc1.2 cne, hc2⟩, ?_⟩
    rintro y ⟨y0, hy, hy2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := head_strictAntiOn_super p hp hc' ⟨y0, hy.le⟩ ⟨c0, hc1.2⟩ hlt
      linarith
    · have := head_strictAntiOn_super p hp hc' ⟨c0, hc1.2⟩ ⟨y0, hy.le⟩ hgt
      linarith

theorem no_depth_below_min (p : FlowParams) (hp : p.Valid) {hc : ℝ} (hc' : p.IsCritical hc)
    {H : ℝ} (hH : H < 3 * hc / 2) {h : ℝ} (hh : 0 < h) : headFn p.g p.q h ≠ H := by
  have := (head_min p hp hc' hh).1
  intro heq; linarith

private lemma a1f040_valid : a1f040.Valid := ⟨by norm_num [a1f040], by norm_num [a1f040]⟩

private lemma a1f040_hc_lt {hc : ℝ} (hc' : a1f040.IsCritical hc) : hc < 12582 / 10000 := by
  by_contra hle
  have hle := not_lt.mp hle
  have h3 : ((12582 : ℝ) / 10000) ^ 3 ≤ hc ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
  rw [hc'.2] at h3
  norm_num [a1f040] at h3

private lemma a1f040_H : headFn a1f040.g a1f040.q 2 = 2 + (221 / 50) ^ 2 / (2 * (981 / 100) * 2 ^ 2) := by
  unfold headFn a1f040; ring

theorem a1f040_subcritical_throughout :
    a1f040.Valid ∧ ∀ hc, a1f040.IsCritical hc → ∀ x : ℝ,
      3 * hc / 2 < headFn a1f040.g a1f040.q 2 - bump x := by
  refine ⟨a1f040_valid, fun hc hc' x => ?_⟩
  have h1 := a1f040_hc_lt hc'
  have h2 := bump_le x
  rw [a1f040_H]
  norm_num at h1 ⊢
  linarith

theorem a1f040_crest_depth :
    ∀ hc, a1f040.IsCritical hc → ∀ h, hc < h →
      headFn a1f040.g a1f040.q h + bump 10 = headFn a1f040.g a1f040.q 2 →
        1707 / 1000 < h ∧ h < 1708 / 1000 := by
  intro hc hc' h hh heq
  have hv := a1f040_valid
  have h1 := a1f040_hc_lt hc'
  have b10 : bump 10 = 1 / 5 := by unfold bump; norm_num
  rw [b10, a1f040_H] at heq
  have E1 : headFn a1f040.g a1f040.q (1707 / 1000) <
      2 + (221 / 50) ^ 2 / (2 * (981 / 100) * 2 ^ 2) - 1 / 5 := by
    unfold headFn a1f040; norm_num
  have E2 : 2 + (221 / 50) ^ 2 / (2 * (981 / 100) * 2 ^ 2) - 1 / 5 <
      headFn a1f040.g a1f040.q (1708 / 1000) := by
    unfold headFn a1f040; norm_num
  have mono := head_strictMonoOn_sub a1f040 hv hc'
  have hcl : hc ≤ 1707 / 1000 := by linarith
  have hch : hc ≤ 1708 / 1000 := by linarith
  have hhc : hc ≤ h := hh.le
  constructor
  · by_contra hle
    have hle := not_lt.mp hle
    rcases hle.lt_or_eq with hlt | heq'
    · have := mono hhc hcl hlt; linarith
    · rw [heq'] at heq; linarith
  · by_contra hle
    have hle := not_lt.mp hle
    rcases hle.lt_or_eq with hlt | heq'
    · have := mono hch hhc hlt; linarith
    · rw [← heq'] at heq; linarith

theorem a1f041_critical_at_crest :
    a1f041.Valid ∧ ∀ hc, a1f041.IsCritical hc → ∀ h, 0 < h →
      (headFn a1f041.g a1f041.q h + bump 10 = 3 * hc / 2 + 1 / 5 ↔ h = hc) := by
  have hv : a1f041.Valid := ⟨by norm_num [a1f041], by norm_num [a1f041]⟩
  refine ⟨hv, fun hc hc' h hh => ?_⟩
  have b10 : bump 10 = 1 / 5 := by unfold bump; norm_num
  rw [b10]
  have := (head_min a1f041 hv hc' hh).2
  constructor
  · intro e; exact this.mp (by linarith)
  · intro e; have := this.mpr e; linarith

theorem lake_shoreline (x : ℝ) :
    1 / 10 < bump x ↔ 10 - Real.sqrt 2 < x ∧ x < 10 + Real.sqrt 2 := by
  have s2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s0 : 0 < Real.sqrt 2 := by positivity
  have sq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold bump
  constructor
  · intro h
    split_ifs at h with hx
    · have hsq : (x - 10) ^ 2 < 2 := by linarith
      have habs : |x - 10| < Real.sqrt 2 := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      constructor <;> [linarith [neg_abs_le (x - 10)]; linarith [le_abs_self (x - 10)]]
    · norm_num at h
  · rintro ⟨h1, h2⟩
    have hx : 8 < x ∧ x < 12 := ⟨by linarith, by linarith⟩
    rw [ite_eq_left hx]
    have : (x - 10) ^ 2 < 2 := by
      have hl : -Real.sqrt 2 < x - 10 := by linarith
      have hr : x - 10 < Real.sqrt 2 := by linarith
      nlinarith
    linarith

end FloodLeanBenchmark1d2d.Swashes
