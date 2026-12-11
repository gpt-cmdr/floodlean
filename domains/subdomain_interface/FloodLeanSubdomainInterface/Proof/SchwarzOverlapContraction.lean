module

public import FloodLeanSubdomainInterface.Spec.SchwarzOverlapContraction

/-!
Proof plan — `SchwarzOverlapContraction` (`SC.1`–`SC.12`, `C5.1`–`C5.5`)
Strategy: One alternating sweep is the scalar map `g ↦ ρ g` with
`ρ = a (1 - b) / (b (1 - a))` (`field_simp`); `0 < ρ < 1` reduces to `a < b` by cross-
multiplication; induction gives `g_k = ρ^k g₀`; the harmonic subdomain errors are bounded by
their interface trace on `[0, b]` and `[a, 1]`; overlap monotonicity is cross-multiplication;
`C5` is exact linear algebra on the steady linear stage profile, and `SC.8` closes `C5.5`.
Lemmas: `schwarzRho_pos` (proved) · `schwarzRho_lt_one` (proved) · `schwarzSweep_eq` (proved) ·
  `schwarzIter_eq` (proved) · `schwarz_geometric_decay` (proved) ·
  `schwarz_strict_decrease` (proved) · `schwarz_field_error_bound` (proved) ·
  `schwarz_error_eventually_below` (proved) · `schwarzRho_strictAnti_right` (proved) ·
  `schwarzRho_strictMono_left` (proved) · `schwarzRho_overlap_monotone` (proved) ·
  `schwarzRho_no_overlap` (proved) · `flow_reversal_flux_sign` (proved) ·
  `one_way_stage_error_exact` (proved) · `one_way_stage_error_lower_bound` (proved) ·
  `one_way_breakout_fails_explicit` (proved) · `schwarz_beats_one_way_breakout` (proved)
Paired sign/magnitude probes (standalone L1 model probes; compiled-engine L2 pending):
  `probe_sc_discrete_schwarz_rate_exact`, `probe_sc_overlap_width_sweep`,
  `probe_sc_nonlinear_diffusive_wave_rate`, `probe_c5_flow_reversal_backwater_counterexample`
first_unjustified_step: The contraction factor is derived for the 1D linear (Laplace) error equation with exact subdomain solves; transfer to 2D geometry, nonlinear diffusive-wave conductance `K(h)`, and inexact inner solves is not kernel-checked and is only probed numerically.
-/

@[expose] public section

noncomputable section

namespace FloodLeanSubdomainInterface.SchwarzOverlapContraction

/-- SC.1 The alternating Schwarz factor is strictly positive. -/
theorem schwarzRho_pos (a b : ℝ) (h : OverlapValid a b) : 0 < schwarzRho a b := by
  have ha := h.hA
  have hb := h.hB
  have hab := h.hAB
  unfold schwarzRho
  apply div_pos
  · exact mul_pos ha (by linarith)
  · exact mul_pos (by linarith) (by linarith)

/-- SC.2 Genuine overlap (`a < b`) gives strict contraction `ρ < 1`. -/
theorem schwarzRho_lt_one (a b : ℝ) (h : OverlapValid a b) : schwarzRho a b < 1 := by
  have ha := h.hA
  have hb := h.hB
  have hab := h.hAB
  unfold schwarzRho
  have hden : 0 < b * (1 - a) := mul_pos (by linarith) (by linarith)
  rw [div_lt_one hden]
  nlinarith

/-- SC.3 One alternating sweep multiplies the interface trace by `ρ`. -/
theorem schwarzSweep_eq (a b : ℝ) (h : OverlapValid a b) (g : ℝ) :
    schwarzSweep a b g = schwarzRho a b * g := by
  have ha := h.hA
  have hb := h.hB
  have hab := h.hAB
  have hb0 : b ≠ 0 := by intro hz; linarith
  have ha1 : 1 - a ≠ 0 := by intro hz; linarith
  unfold schwarzSweep harmonicRight harmonicLeft schwarzRho
  field_simp

/-- SC.4 Closed form of the Schwarz interface trace: `g_k = ρ^k g₀`. -/
theorem schwarzIter_eq (a b : ℝ) (h : OverlapValid a b) (g₀ : ℝ) :
    ∀ k : ℕ, schwarzIter a b g₀ k = schwarzRho a b ^ k * g₀ := by
  intro k
  induction k with
  | zero => simp [schwarzIter]
  | succ k ih =>
    rw [schwarzIter, schwarzSweep_eq a b h, ih, pow_succ]
    ring

/-- SC.5 Geometric error decay `|g_k| ≤ ρ^k |g₀|`. -/
theorem schwarz_geometric_decay (a b : ℝ) (h : OverlapValid a b) (g₀ : ℝ) :
    ∀ k : ℕ, |schwarzIter a b g₀ k| ≤ schwarzRho a b ^ k * |g₀| := by
  intro k
  rw [schwarzIter_eq a b h, abs_mul, abs_pow, abs_of_pos (schwarzRho_pos a b h)]

/-- SC.6 Strict monotone error decrease for a nonzero initial interface error. -/
theorem schwarz_strict_decrease (a b : ℝ) (h : OverlapValid a b) (g₀ : ℝ) (hg : g₀ ≠ 0) :
    ∀ k : ℕ, |schwarzIter a b g₀ (k + 1)| < |schwarzIter a b g₀ k| := by
  intro k
  have hρ := schwarzRho_pos a b h
  have hρ1 := schwarzRho_lt_one a b h
  rw [schwarzIter_eq a b h, schwarzIter_eq a b h, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_pos hρ, pow_succ]
  have hpk : 0 < schwarzRho a b ^ k := pow_pos hρ k
  have hg' : 0 < |g₀| := abs_pos.mpr hg
  have hprod : 0 < schwarzRho a b ^ k * |g₀| := mul_pos hpk hg'
  nlinarith

private lemma abs_harmonicLeft_le (b g x : ℝ) (hb : 0 < b) (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    |harmonicLeft b g x| ≤ |g| := by
  unfold harmonicLeft
  have h0 : 0 ≤ x / b := div_nonneg hx0 hb.le
  have h1 : x / b ≤ 1 := (div_le_one hb).mpr hxb
  rw [abs_mul, abs_of_nonneg h0]
  calc |g| * (x / b) ≤ |g| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg g)
    _ = |g| := mul_one _

private lemma abs_harmonicRight_le (a g x : ℝ) (ha1 : a < 1) (hax : a ≤ x) (hx1 : x ≤ 1) :
    |harmonicRight a g x| ≤ |g| := by
  unfold harmonicRight
  have hd : 0 < 1 - a := by linarith
  have h0 : 0 ≤ (1 - x) / (1 - a) := div_nonneg (by linarith) hd.le
  have h1 : (1 - x) / (1 - a) ≤ 1 := (div_le_one hd).mpr (by linarith)
  rw [abs_mul, abs_of_nonneg h0]
  calc |g| * ((1 - x) / (1 - a)) ≤ |g| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg g)
    _ = |g| := mul_one _

/-- SC.7 Field error bound: in sweep `k + 1`, the error on all of `Ω₁ = [0, b]` and on all of
`Ω₂ = [a, 1]` is bounded by `ρ^k |g₀|`. -/
theorem schwarz_field_error_bound (a b : ℝ) (h : OverlapValid a b) (g₀ : ℝ) (k : ℕ) :
    (∀ x, 0 ≤ x → x ≤ b → |harmonicLeft b (schwarzIter a b g₀ k) x| ≤
        schwarzRho a b ^ k * |g₀|) ∧
    (∀ x, a ≤ x → x ≤ 1 →
        |harmonicRight a (harmonicLeft b (schwarzIter a b g₀ k) a) x| ≤
          schwarzRho a b ^ k * |g₀|) := by
  have ha := h.hA
  have hb := h.hB
  have hab := h.hAB
  have hdec := schwarz_geometric_decay a b h g₀ k
  have hbpos : 0 < b := by linarith
  refine ⟨fun x hx0 hxb => le_trans (abs_harmonicLeft_le b _ x hbpos hx0 hxb) hdec, ?_⟩
  intro x hax hx1
  have hl := abs_harmonicLeft_le b (schwarzIter a b g₀ k) a hbpos ha.le hab.le
  exact le_trans (abs_harmonicRight_le a _ x (by linarith) hax hx1) (le_trans hl hdec)

/-- SC.8 The Schwarz interface error falls below any positive tolerance after finitely many
sweeps. -/
theorem schwarz_error_eventually_below (a b : ℝ) (h : OverlapValid a b) (g₀ ε : ℝ)
    (hε : 0 < ε) : ∃ k : ℕ, |schwarzIter a b g₀ k| < ε := by
  have hρ := schwarzRho_pos a b h
  have hρ1 := schwarzRho_lt_one a b h
  have hpos : 0 < ε / (|g₀| + 1) := div_pos hε (by positivity)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hρ1
  refine ⟨k, ?_⟩
  have hdec := schwarz_geometric_decay a b h g₀ k
  have hpk : 0 ≤ schwarzRho a b ^ k := pow_nonneg hρ.le k
  have hg1 : 0 < |g₀| + 1 := by positivity
  have hk' : schwarzRho a b ^ k * (|g₀| + 1) < ε := by
    rwa [lt_div_iff₀ hg1] at hk
  nlinarith [abs_nonneg g₀]

/-- SC.9 Widening the overlap by moving the right endpoint `b` outward strictly reduces `ρ`. -/
theorem schwarzRho_strictAnti_right (a b₁ b₂ : ℝ) (h₁ : OverlapValid a b₁)
    (h₂ : OverlapValid a b₂) (hb : b₁ < b₂) : schwarzRho a b₂ < schwarzRho a b₁ := by
  have ha := h₁.hA
  have hb1 := h₁.hB
  have hab := h₁.hAB
  have hb2 := h₂.hB
  unfold schwarzRho
  rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))]
  have hk : 0 < a * (1 - a) := mul_pos ha (by linarith)
  have : 0 < a * (1 - a) * (b₂ - b₁) := mul_pos hk (by linarith)
  nlinarith

/-- SC.10 Widening the overlap by moving the left endpoint `a` outward strictly reduces `ρ`. -/
theorem schwarzRho_strictMono_left (a₁ a₂ b : ℝ) (h₁ : OverlapValid a₁ b)
    (h₂ : OverlapValid a₂ b) (ha : a₁ < a₂) : schwarzRho a₁ b < schwarzRho a₂ b := by
  have ha1 := h₁.hA
  have hb := h₁.hB
  have hab2 := h₂.hAB
  unfold schwarzRho
  rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))]
  have hk : 0 < b * (1 - b) := mul_pos (by linarith) (by linarith)
  have : 0 < b * (1 - b) * (a₂ - a₁) := mul_pos hk (by linarith)
  nlinarith

/-- SC.11 Strict monotonicity in overlap width: a nested, strictly wider overlap
`[a₂, b₂] ⊇ [a₁, b₁]` with `b₂ - a₂ > b₁ - a₁` has a strictly smaller factor. -/
theorem schwarzRho_overlap_monotone (a₁ b₁ a₂ b₂ : ℝ) (h₁ : OverlapValid a₁ b₁)
    (h₂ : OverlapValid a₂ b₂) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hw : b₁ - a₁ < b₂ - a₂) :
    schwarzRho a₂ b₂ < schwarzRho a₁ b₁ := by
  rcases lt_or_eq_of_le ha with ha' | ha'
  · have hmid : OverlapValid a₁ b₂ :=
      ⟨h₁.hA, lt_of_lt_of_le h₁.hAB hb, h₂.hB⟩
    have s1 := schwarzRho_strictMono_left a₂ a₁ b₂ h₂ hmid ha'
    rcases lt_or_eq_of_le hb with hb' | hb'
    · exact lt_trans s1 (schwarzRho_strictAnti_right a₁ b₁ b₂ h₁ hmid hb')
    · rw [hb'] ; exact s1
  · rcases lt_or_eq_of_le hb with hb' | hb'
    · rw [ha']
      have h₂' : OverlapValid a₁ b₂ := by rw [← ha']; exact h₂
      exact schwarzRho_strictAnti_right a₁ b₁ b₂ h₁ h₂' hb'
    · exfalso
      rw [ha', hb'] at hw
      exact lt_irrefl _ hw

/-- SC.12 Zero overlap (`a = b`) gives `ρ = 1`: no contraction without overlap. -/
theorem schwarzRho_no_overlap (a : ℝ) (ha : 0 < a) (ha1 : a < 1) : schwarzRho a a = 1 := by
  unfold schwarzRho
  have hne : a * (1 - a) ≠ 0 := (mul_pos ha (by linarith)).ne'
  exact div_self hne

/-- C5.1 Flow reversal: the actual interface flux is upstream-directed (`< 0`) while the
one-way breakout's design flux is downstream-directed (`> 0`). -/
theorem flow_reversal_flux_sign (K hU hT₀ hT xΓ : ℝ) (h : FlowReversalScenario K hU hT₀ hT xΓ) :
    reachFlux K hU hT < 0 ∧ 0 < reachFlux K hU hT₀ := by
  have hK := h.hK
  have hd := h.hDesign
  have hr := h.hReversal
  unfold reachFlux
  exact ⟨mul_neg_of_pos_of_neg hK (by linarith), mul_pos hK (by linarith)⟩

/-- C5.2 Exact one-way interface stage error: `xΓ * (hT - hT₀)`. -/
theorem one_way_stage_error_exact (K hU hT₀ hT xΓ : ℝ)
    (h : FlowReversalScenario K hU hT₀ hT xΓ) :
    coupledInterfaceStage hU hT xΓ - oneWayInterfaceStage hU hT₀ xΓ = xΓ * (hT - hT₀) := by
  have _hK := h.hK
  unfold oneWayInterfaceStage coupledInterfaceStage
  ring

/-- C5.3 Explicit positive lower bound on the one-way breakout stage error under flow reversal:
`0 < xΓ * (hT - hU) < |coupled - oneWay|`. -/
theorem one_way_stage_error_lower_bound (K hU hT₀ hT xΓ : ℝ)
    (h : FlowReversalScenario K hU hT₀ hT xΓ) :
    0 < xΓ * (hT - hU) ∧
      xΓ * (hT - hU) < |coupledInterfaceStage hU hT xΓ - oneWayInterfaceStage hU hT₀ xΓ| := by
  have hx := h.hXPos
  have hd := h.hDesign
  have hr := h.hReversal
  rw [one_way_stage_error_exact K hU hT₀ hT xΓ h]
  have hpos : 0 < xΓ * (hT - hT₀) := mul_pos hx (by linarith)
  rw [abs_of_pos hpos]
  exact ⟨mul_pos hx (by linarith), by nlinarith⟩

/-- C5.4 Explicit counterexample: `K = 1`, `hU = 1`, design tailwater `hT₀ = 0`, actual
tailwater `hT = 2`, interface `xΓ = 1/2`. The interface flux reverses (`-1` vs design `+1`)
and the one-way breakout interface stage is wrong by `1` (`1/2` vs exact `3/2`). -/
theorem one_way_breakout_fails_explicit :
    ∃ K hU hT₀ hT xΓ : ℝ, FlowReversalScenario K hU hT₀ hT xΓ ∧
      reachFlux K hU hT = -1 ∧ reachFlux K hU hT₀ = 1 ∧
      coupledInterfaceStage hU hT xΓ = 3 / 2 ∧ oneWayInterfaceStage hU hT₀ xΓ = 1 / 2 ∧
      1 ≤ |coupledInterfaceStage hU hT xΓ - oneWayInterfaceStage hU hT₀ xΓ| := by
  refine ⟨1, 1, 0, 2, 1 / 2, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold reachFlux; norm_num
  · unfold reachFlux; norm_num
  · unfold coupledInterfaceStage; norm_num
  · unfold oneWayInterfaceStage coupledInterfaceStage; norm_num
  · unfold oneWayInterfaceStage coupledInterfaceStage; norm_num

/-- C5.5 Iterated (overlapping Schwarz) coupling recovers what one-way breakout cannot: for any
overlap and any initial trace error `g₀`, finitely many Schwarz sweeps drive the Schwarz
interface trace error at `x = b` (`|schwarzIter a b g₀ k|`, and hence the reconstructed
two-subdomain field error everywhere via `SC.7`) below the one-way breakout's irreducible
flow-reversal stage error at physical cut `xΓ`. -/
theorem schwarz_beats_one_way_breakout (a b : ℝ) (hS : OverlapValid a b)
    (K hU hT₀ hT xΓ : ℝ) (hC : FlowReversalScenario K hU hT₀ hT xΓ) (g₀ : ℝ) :
    ∃ k : ℕ, |schwarzIter a b g₀ k| <
      |coupledInterfaceStage hU hT xΓ - oneWayInterfaceStage hU hT₀ xΓ| := by
  have hlb := one_way_stage_error_lower_bound K hU hT₀ hT xΓ hC
  obtain ⟨k, hk⟩ := schwarz_error_eventually_below a b hS g₀ (xΓ * (hT - hU)) hlb.1
  exact ⟨k, lt_trans hk hlb.2⟩

end FloodLeanSubdomainInterface.SchwarzOverlapContraction
