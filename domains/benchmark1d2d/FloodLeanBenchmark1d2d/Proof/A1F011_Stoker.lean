module

public import FloodLeanBenchmark1d2d.Spec.A1F011_Stoker
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A1F-011 prover file for `Stoker`. Leaf lemmas first, then the frozen statements under
their frozen names. The shock velocity is `(h - hr) k` with `k^2 = g (h + hr)/(2 h hr)`;
monotonicity compares squares. -/

@[expose] public section

noncomputable section

namespace FloodLeanBenchmark1d2d.Stoker

-- ---- leaf lemmas

private def kSq (g hr h : ℝ) : ℝ := g * (h + hr) / (2 * h * hr)

private lemma kSq_pos {g hr h : ℝ} (hg : 0 < g) (hhr : 0 < hr) (hh : 0 < h) : 0 < kSq g hr h := by
  unfold kSq; positivity

private lemma k_sq {g hr h : ℝ} (hg : 0 < g) (hhr : 0 < hr) (hh : 0 < h) :
    Real.sqrt (kSq g hr h) ^ 2 = kSq g hr h := Real.sq_sqrt (kSq_pos hg hhr hh).le

private lemma shockVelocity_eq (g hr h : ℝ) :
    shockVelocity g hr h = (h - hr) * Real.sqrt (kSq g hr h) := rfl

private lemma shockSpeed_eq {g hr h : ℝ} (hh : hr < h) :
    shockSpeed hr h (shockVelocity g hr h) = h * Real.sqrt (kSq g hr h) := by
  unfold shockSpeed
  rw [shockVelocity_eq]
  have : h - hr ≠ 0 := by linarith
  field_simp

/-- For `x ≥ hr > 0`, the shock velocity is `sqrt(g (x - hr)^2 (x + hr) / (2 x hr))`. -/
private lemma shockVelocity_sqrt {g hr x : ℝ} (hg : 0 < g) (hhr : 0 < hr) (hx : hr ≤ x) :
    shockVelocity g hr x = Real.sqrt (g * (x - hr) ^ 2 * (x + hr) / (2 * x * hr)) := by
  have hx0 : 0 < x := by linarith
  rw [shockVelocity_eq]
  have h1 : g * (x - hr) ^ 2 * (x + hr) / (2 * x * hr) = (x - hr) ^ 2 * kSq g hr x := by
    unfold kSq; field_simp
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

private lemma shockVelocity_strictMonoOn {g hr : ℝ} (hg : 0 < g) (hhr : 0 < hr) :
    StrictMonoOn (shockVelocity g hr) (Set.Ici hr) := by
  intro a ha b hb hab
  have ha' : hr ≤ a := ha
  have hb' : hr ≤ b := hb
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  rw [shockVelocity_sqrt hg hhr ha', shockVelocity_sqrt hg hhr hb']
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : (b - hr) ^ 2 * (b + hr) * a - (a - hr) ^ 2 * (a + hr) * b =
      (b - a) * (a * b * (a + b - hr) - hr ^ 3) := by ring
  have hab' : 0 < b - a := by linarith
  have big : hr ^ 3 < a * b * (a + b - hr) := by
    have h1 : hr * hr ≤ a * hr := by nlinarith
    have h2 : a * hr < a * b := by nlinarith
    have h3 : hr < a + b - hr := by linarith
    have h4 : 0 < a * b := by positivity
    nlinarith
  have : 0 < (b - hr) ^ 2 * (b + hr) * a - (a - hr) ^ 2 * (a + hr) * b := by
    rw [key]; exact mul_pos hab' (by linarith)
  have ineq : (a - hr) ^ 2 * (a + hr) * b < (b - hr) ^ 2 * (b + hr) * a := by linarith
  have hpos : 0 < 2 * g * hr := by positivity
  have := mul_lt_mul_of_pos_left ineq hpos
  linarith

private lemma rarefactionVelocity_strictAntiOn {g hl : ℝ} (hg : 0 < g) :
    StrictAntiOn (rarefactionVelocity g hl) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0:ℝ) ≤ a := ha
  unfold rarefactionVelocity
  have : Real.sqrt (g * a) < Real.sqrt (g * b) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

private lemma shockVelocity_at_hr (g hr : ℝ) : shockVelocity g hr hr = 0 := by
  unfold shockVelocity; simp

private lemma starResidual_continuousOn (p : RiemannParams) (hp : p.Valid) :
    ContinuousOn (starResidual p) (Set.Icc p.hr p.hl) := by
  have hr := hp.hr_pos
  unfold starResidual rarefactionVelocity shockVelocity
  apply ContinuousOn.sub
  · fun_prop
  · apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.sqrt
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have : 0 < x := lt_of_lt_of_le hr hx.1
    positivity

-- ---- frozen statements

theorem shock_rankine_hugoniot (p : RiemannParams) (hp : p.Valid) {h : ℝ} (hh : p.hr < h) :
    shockSpeed p.hr h (shockVelocity p.g p.hr h) * (h - p.hr) = h * shockVelocity p.g p.hr h ∧
      shockSpeed p.hr h (shockVelocity p.g p.hr h) * (h * shockVelocity p.g p.hr h) =
        (h * shockVelocity p.g p.hr h ^ 2 + p.g * h ^ 2 / 2) - p.g * p.hr ^ 2 / 2 := by
  have hg := hp.hg
  have hr := hp.hr_pos
  have h0 : 0 < h := by linarith
  rw [shockSpeed_eq hh, shockVelocity_eq]
  have kk := k_sq hg hr h0
  constructor
  · ring
  · have e : Real.sqrt (kSq p.g p.hr h) ^ 2 * (2 * h * p.hr) = p.g * (h + p.hr) := by
      rw [kk]; unfold kSq; field_simp
    nlinarith [e]

theorem shock_lax (p : RiemannParams) (hp : p.Valid) {h : ℝ} (hh : p.hr < h) :
    Real.sqrt (p.g * p.hr) < shockSpeed p.hr h (shockVelocity p.g p.hr h) ∧
      shockSpeed p.hr h (shockVelocity p.g p.hr h) <
        shockVelocity p.g p.hr h + Real.sqrt (p.g * h) := by
  have hg := hp.hg
  have hr := hp.hr_pos
  have h0 : 0 < h := by linarith
  rw [shockSpeed_eq hh, shockVelocity_eq]
  have kpos := kSq_pos hg hr h0
  constructor
  · rw [show h * Real.sqrt (kSq p.g p.hr h) = Real.sqrt (h ^ 2 * kSq p.g p.hr h) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le]]
    apply Real.sqrt_lt_sqrt (by positivity)
    unfold kSq
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    have key : h ^ 2 * (p.g * (h + p.hr)) - p.g * p.hr * (2 * h * p.hr) =
        p.g * h * ((h - p.hr) * (h + 2 * p.hr)) := by ring
    have : 0 < p.g * h * ((h - p.hr) * (h + 2 * p.hr)) :=
      mul_pos (mul_pos hg h0) (mul_pos (by linarith) (by linarith))
    linarith
  · have : p.hr * Real.sqrt (kSq p.g p.hr h) < Real.sqrt (p.g * h) := by
      rw [show p.hr * Real.sqrt (kSq p.g p.hr h) = Real.sqrt (p.hr ^ 2 * kSq p.g p.hr h) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]]
      apply Real.sqrt_lt_sqrt (by positivity)
      unfold kSq
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      have key : p.g * h * (2 * h * p.hr) - p.hr ^ 2 * (p.g * (h + p.hr)) =
          p.g * p.hr * ((h - p.hr) * (2 * h + p.hr)) := by ring
      have : 0 < p.g * p.hr * ((h - p.hr) * (2 * h + p.hr)) :=
        mul_pos (mul_pos hg hr) (mul_pos (by linarith) (by linarith))
      linarith
    nlinarith

theorem starResidual_strictAntiOn (p : RiemannParams) (hp : p.Valid) :
    StrictAntiOn (starResidual p) (Set.Icc p.hr p.hl) := by
  intro a ha b hb hab
  have h1 := rarefactionVelocity_strictAntiOn (hl := p.hl) hp.hg
    (show (0:ℝ) ≤ a from (hp.hr_pos.le.trans ha.1)) (show (0:ℝ) ≤ b from (hp.hr_pos.le.trans hb.1)) hab
  have h2 := shockVelocity_strictMonoOn hp.hg hp.hr_pos (show p.hr ≤ a from ha.1)
    (show p.hr ≤ b from hb.1) hab
  unfold starResidual
  linarith

theorem star_exists_unique (p : RiemannParams) (hp : p.Valid) :
    ∃! h, h ∈ Set.Ioo p.hr p.hl ∧ starResidual p h = 0 := by
  have hg := hp.hg
  have hr := hp.hr_pos
  have hlr := hp.hr_lt
  have r_lo : 0 < starResidual p p.hr := by
    unfold starResidual
    rw [shockVelocity_at_hr]
    unfold rarefactionVelocity
    have : Real.sqrt (p.g * p.hr) < Real.sqrt (p.g * p.hl) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    linarith
  have r_hi : starResidual p p.hl < 0 := by
    unfold starResidual
    have : 0 < shockVelocity p.g p.hr p.hl := by
      rw [← shockVelocity_at_hr p.g p.hr]
      exact shockVelocity_strictMonoOn hg hr (Set.mem_Ici.mpr le_rfl) (show p.hr ≤ p.hl from hlr.le) hlr
    unfold rarefactionVelocity
    simp only [sub_self, mul_zero, zero_sub]
    linarith
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hlr.le (starResidual_continuousOn p hp)
    (show (0:ℝ) ∈ Set.Icc (starResidual p p.hl) (starResidual p p.hr) from ⟨r_hi.le, r_lo.le⟩)
  have hc1 : c ≠ p.hr := by rintro rfl; linarith
  have hc2 : c ≠ p.hl := by rintro rfl; linarith
  refine ⟨c, ⟨⟨lt_of_le_of_ne hc.1 (Ne.symm hc1), lt_of_le_of_ne hc.2 hc2⟩, hc0⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := starResidual_strictAntiOn p hp ⟨hy.1.le, hy.2.le⟩ hc hlt; linarith
  · have := starResidual_strictAntiOn p hp hc ⟨hy.1.le, hy.2.le⟩ hgt; linarith

theorem rarefaction_meets_star (p : RiemannParams) (hp : p.Valid) {h : ℝ} (hh : 0 < h) :
    (2 * Real.sqrt (p.g * p.hl) -
        (rarefactionVelocity p.g p.hl h - Real.sqrt (p.g * h))) ^ 2 / (9 * p.g) = h ∧
      2 * ((rarefactionVelocity p.g p.hl h - Real.sqrt (p.g * h)) + Real.sqrt (p.g * p.hl)) / 3 =
        rarefactionVelocity p.g p.hl h := by
  have hg := hp.hg
  unfold rarefactionVelocity
  have hs : Real.sqrt (p.g * h) ^ 2 = p.g * h := Real.sq_sqrt (by positivity)
  constructor
  · rw [div_eq_iff (by positivity)]
    nlinarith [hs]
  · ring

theorem a1f011_star_depth :
    a1f011.Valid ∧ ∀ h, h ∈ Set.Ioo a1f011.hr a1f011.hl → starResidual a1f011 h = 0 →
      3961 / 10000 < h ∧ h < 3962 / 10000 := by
  have hv : a1f011.Valid := ⟨by norm_num [a1f011], by norm_num [a1f011], by norm_num [a1f011]⟩
  refine ⟨hv, ?_⟩
  intro h hh h0
  -- sqrt bounds
  have cl_lo : (31320919 : ℝ) / 10000000 < Real.sqrt (981 / 100 * 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have cl_hi : Real.sqrt (981 / 100 * 1) < 31320920 / 10000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  -- at h = 0.3961: c = sqrt(3.885741), k = sqrt(9.81 * 0.4961 / 0.07922)
  have c1_hi : Real.sqrt (981 / 100 * (3961 / 10000)) < 19712283 / 10000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have k1_hi : Real.sqrt (981 / 100 * (3961 / 10000 + 1 / 10) / (2 * (3961 / 10000) * (1 / 10)))
      < 78379358 / 10000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  -- at h = 0.3962: c = sqrt(3.886722), k = sqrt(9.81 * 0.4962 / 0.07924); k falls as h rises
  have c2_lo : (19714771 : ℝ) / 10000000 < Real.sqrt (981 / 100 * (3962 / 10000)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have k2_lo : (78377363 : ℝ) / 10000000 <
      Real.sqrt (981 / 100 * (3962 / 10000 + 1 / 10) / (2 * (3962 / 10000) * (1 / 10))) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have R1 : 0 < starResidual a1f011 (3961 / 10000) := by
    have e : starResidual a1f011 (3961 / 10000) =
        2 * (Real.sqrt (981 / 100 * 1) - Real.sqrt (981 / 100 * (3961 / 10000))) -
          (3961 / 10000 - 1 / 10) *
            Real.sqrt (981 / 100 * (3961 / 10000 + 1 / 10) / (2 * (3961 / 10000) * (1 / 10))) :=
      rfl
    rw [e]; linarith
  have R2 : starResidual a1f011 (3962 / 10000) < 0 := by
    have e : starResidual a1f011 (3962 / 10000) =
        2 * (Real.sqrt (981 / 100 * 1) - Real.sqrt (981 / 100 * (3962 / 10000))) -
          (3962 / 10000 - 1 / 10) *
            Real.sqrt (981 / 100 * (3962 / 10000 + 1 / 10) / (2 * (3962 / 10000) * (1 / 10))) :=
      rfl
    rw [e]; linarith
  have hr' : a1f011.hr = 1 / 10 := rfl
  have hl' : a1f011.hl = 1 := rfl
  have mem : ∀ x : ℝ, 1 / 10 ≤ x → x ≤ 1 → x ∈ Set.Icc a1f011.hr a1f011.hl := fun x h1 h2 =>
    ⟨by rw [hr']; exact h1, by rw [hl']; exact h2⟩
  have hmem : h ∈ Set.Icc a1f011.hr a1f011.hl := ⟨hh.1.le, hh.2.le⟩
  have hb1 : (1 / 10 : ℝ) ≤ h := by rw [← hr']; exact hh.1.le
  have hb2 : h ≤ 1 := by rw [← hl']; exact hh.2.le
  constructor
  · by_contra hle
    have hle := not_lt.mp hle
    rcases hle.lt_or_eq with hlt | heq
    · have := starResidual_strictAntiOn a1f011 hv hmem (mem _ (by norm_num) (by norm_num)) hlt
      linarith
    · rw [heq] at h0; linarith
  · by_contra hle
    have hle := not_lt.mp hle
    rcases hle.lt_or_eq with hlt | heq
    · have := starResidual_strictAntiOn a1f011 hv (mem _ (by norm_num) (by norm_num)) hmem hlt
      linarith
    · rw [← heq] at h0; linarith

end FloodLeanBenchmark1d2d.Stoker
