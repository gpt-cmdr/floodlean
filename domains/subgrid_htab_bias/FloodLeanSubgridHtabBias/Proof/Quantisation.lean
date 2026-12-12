module

public import FloodLeanSubgridHtabBias.Proof.TabV

/-!
Proof plan — D05-T6 `f32_perturbation_bound`
Strategy: locate `x` in a segment `(z̃_k, z̃_{k+1}]` of the perturbed table with parameter `t`, map it
to `x' = (1 - t) z_k + t z_{k+1}` of the original table; then `|V̂_T̃(x) - V̂_T(x')| ≤ δV` (convex
combination of knot errors), `|x - x'| ≤ δz`, and `V̂_T` is `M`-Lipschitz up to its last knot
(continuity at `z_first` uses `V_0 = 0`), so `|V̂_T(x') - V̂_T(x)| ≤ M δz`. Induction on both lists
against the fixed function `g = V̂_T`.
Lemmas: `tabV_abs_lip` (proved) · `perturb_aux` (proved) · `f32_perturbation_bound` (proved)
Paired model-level (L1) probes: `probe_f32_perturbation`, `probe_f32_knot_collapse`
first_unjustified_step: `δz` and `δV` are free parameters, **not** derived from IEEE-754
semantics; no theorem here says stored `float32` tables stay within them or keep strictly
increasing `z` (both are hypotheses). `Ṽ_0 = 0` is part of the bundle but is not used by the
proof: at and below the perturbed first knot the lookup returns `0` regardless of `Ṽ_0`.
-/

@[expose] public section

noncomputable section

open Set

namespace FloodLeanSubgridHtabBias

theorem abs_convex_combo_le {u w t δ : ℝ} (hu : |u| ≤ δ) (hw : |w| ≤ δ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : |(1 - t) * u + t * w| ≤ δ := by
  have hu' := abs_le.1 hu
  have hw' := abs_le.1 hw
  have h1t : 0 ≤ 1 - t := by linarith
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hu'.1 h1t, mul_le_mul_of_nonneg_left hw'.1 ht0]
  · nlinarith [mul_le_mul_of_nonneg_left hu'.2 h1t, mul_le_mul_of_nonneg_left hw'.2 ht0]

/-- Segment-matching induction: the perturbed lookup stays within `δV + M δz` of any function `g`
that agrees with the original lookup above its first knot and is `M`-Lipschitz below `L`. -/
theorem perturb_aux (g : ℝ → ℝ) (sa M δz δV L : ℝ) (hM : 0 ≤ M)
    (hg : ∀ u v, u ≤ L → v ≤ L → |g v - g u| ≤ M * |v - u|) :
    ∀ (rest rest' : List (ℝ × ℝ)) (a Va a' Va' : ℝ),
      List.Forall₂ (fun p q => |q.1 - p.1| ≤ δz ∧ |q.2 - p.2| ≤ δV)
        ((a, Va) :: rest) ((a', Va') :: rest') →
      List.Pairwise (fun p q : ℝ × ℝ => p.1 < q.1) ((a, Va) :: rest) →
      List.Pairwise (fun p q : ℝ × ℝ => p.1 < q.1) ((a', Va') :: rest') →
      ∀ x : ℝ, a' < x → (∃ q ∈ (a', Va') :: rest', x ≤ q.1) → x ≤ L →
        (∀ q ∈ (a, Va) :: rest, q.1 ≤ L) →
        (∀ u, a < u → g u = tabV ((a, Va) :: rest) sa u) →
        |tabV ((a', Va') :: rest') sa x - g x| ≤ δV + M * δz := by
  intro rest
  induction rest with
  | nil =>
    intro rest' a Va a' Va' hclose _ _ x hax ⟨q, hq, hxq⟩ _ _ _
    have : rest' = [] := by
      cases hclose with
      | cons _ h => cases h; rfl
    subst this
    simp at hq
    subst hq
    exact absurd hxq (by simp; linarith)
  | cons p rest ih =>
    obtain ⟨b, Vb⟩ := p
    intro rest' a Va a' Va' hclose hinc hinc' x hax hex hxL hL hgag
    cases hclose with
    | cons hhead htail =>
      cases rest' with
      | nil => cases htail
      | cons p' rest'' =>
        obtain ⟨b', Vb'⟩ := p'
        have htail' := htail
        cases htail with
        | cons hnext _ =>
          have hp := List.pairwise_cons.1 hinc
          have hp' := List.pairwise_cons.1 hinc'
          have hab : a < b := hp.1 (b, Vb) (by simp)
          have hab' : a' < b' := hp'.1 (b', Vb') (by simp)
          have hba : 0 < b - a := sub_pos.2 hab
          have hd : 0 < b' - a' := sub_pos.2 hab'
          have hda : b' - a' ≠ 0 := hd.ne'
          by_cases hxb : x ≤ b'
          · set t := (x - a') / (b' - a') with ht
            have ht0 : 0 < t := div_pos (sub_pos.2 hax) hd
            have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
            have htd : t * (b' - a') = x - a' := by rw [ht]; field_simp
            set x' := a + t * (b - a) with hx'
            have hax' : a < x' := by
              have := mul_pos ht0 hba
              linarith
            have hx'b : x' ≤ b := by
              have := mul_le_mul_of_nonneg_right ht1 hba.le
              linarith
            have h1 : tabV ((a', Va') :: (b', Vb') :: rest'') sa x = Va' + (Vb' - Va') * t := by
              rw [tabV_cons_cons_mid hax hxb]
              unfold chord
              rw [ht]; ring
            have h2 : g x' = Va + (Vb - Va) * t := by
              rw [hgag x' hax', tabV_cons_cons_mid hax' hx'b]
              have hbne : b - a ≠ 0 := hba.ne'
              unfold chord
              rw [hx']; field_simp; ring
            have h3 : |tabV ((a', Va') :: (b', Vb') :: rest'') sa x - g x'| ≤ δV := by
              rw [h1, h2]
              have : Va' + (Vb' - Va') * t - (Va + (Vb - Va) * t)
                  = (1 - t) * (Va' - Va) + t * (Vb' - Vb) := by ring
              rw [this]
              exact abs_convex_combo_le hhead.2 hnext.2 ht0.le ht1
            have h4 : |x - x'| ≤ δz := by
              have : x - x' = (1 - t) * (a' - a) + t * (b' - b) := by
                rw [hx']; linear_combination -htd
              rw [this]
              exact abs_convex_combo_le hhead.1 hnext.1 ht0.le ht1
            have h5 : |g x' - g x| ≤ M * δz := by
              have hbL : b ≤ L := hL (b, Vb) (by simp)
              refine (hg x x' hxL (hx'b.trans hbL)).trans ?_
              rw [abs_sub_comm]
              exact mul_le_mul_of_nonneg_left h4 hM
            calc |tabV ((a', Va') :: (b', Vb') :: rest'') sa x - g x|
                = |(tabV ((a', Va') :: (b', Vb') :: rest'') sa x - g x') + (g x' - g x)| := by
                  ring_nf
              _ ≤ _ := abs_add_le _ _
              _ ≤ δV + M * δz := add_le_add h3 h5
          · rw [not_le] at hxb
            rw [tabV_cons_cons_gt hax hxb]
            refine ih rest'' b Vb b' Vb' htail' hp.2 hp'.2 x hxb
              (exists_mem_tail_of_gt hab' hxb hex) hxL (fun q hq => hL q (List.mem_cons_of_mem _ hq))
              (fun u hu => ?_)
            rw [hgag u (hab.trans hu), tabV_cons_cons_gt (hab.trans hu) hu]

theorem le_getLast_of_pairwise {T : List (ℝ × ℝ)}
    (h : List.Pairwise (fun p q : ℝ × ℝ => p.1 < q.1) T) (hne : T ≠ []) :
    ∀ q ∈ T, q.1 ≤ (T.getLast hne).1 := by
  induction T with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    have hp := List.pairwise_cons.1 h
    intro q hq
    cases rest with
    | nil =>
      simp at hq
      subst hq
      simp
    | cons r s =>
      have hne' : r :: s ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hne']
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact (hp.1 _ (List.getLast_mem hne')).le
      · exact ih hp.2 hne' q hq'

/-- T6 Knot perturbation bound: equal-length strictly increasing tables with knot errors
`|z̃ - z| ≤ δz`, `|Ṽ - V| ≤ δV`, first values `0`, and `|chord slope| ≤ M` for `T` (`M ≥ 0`) give
`|V̂_T̃(x) - V̂_T(x)| ≤ δV + M δz` on the common range. No `2 δz < min spacing` hypothesis. -/
theorem f32_perturbation_bound {T T' : List (ℝ × ℝ)} {δz δV M : ℝ}
    (h : PerturbationValid T T' δz δV M) (sa : ℝ) {x : ℝ}
    (hx : x ∈ Icc (max (T.head h.nonempty).1 (T'.head h.nonempty').1)
      (min (T.getLast h.nonempty).1 (T'.getLast h.nonempty').1)) :
    |tabV T' sa x - tabV T sa x| ≤ δV + M * δz := by
  obtain ⟨hne, hne', hclose, hinc, hinc', h0, _h0', hM, hsl⟩ := h
  cases T with
  | nil => exact absurd rfl hne
  | cons p rest =>
  cases T' with
  | nil => exact absurd rfl hne'
  | cons p' rest' =>
    obtain ⟨a, Va⟩ := p
    obtain ⟨a', Va'⟩ := p'
    have hVa : Va = 0 := h0
    have hxa : a ≤ x := le_trans (le_max_left _ _) hx.1
    have hxa' : a' ≤ x := le_trans (le_max_right _ _) hx.1
    have hxL := le_trans hx.2 (min_le_left _ _)
    have hxL' := le_trans hx.2 (min_le_right _ _)
    set L := (((a, Va) :: rest).getLast hne).1 with hLdef
    have hmemL : ∀ q ∈ (a, Va) :: rest, q.1 ≤ L := le_getLast_of_pairwise hinc hne
    have hex : ∀ u, u ≤ L → ∃ q ∈ (a, Va) :: rest, u ≤ q.1 :=
      fun u hu => ⟨_, List.getLast_mem hne, hu⟩
    have hg : ∀ u v, u ≤ L → v ≤ L →
        |tabV ((a, Va) :: rest) sa v - tabV ((a, Va) :: rest) sa u| ≤ M * |v - u| := by
      intro u v hu hv
      rcases le_total u v with huv | huv
      · rw [abs_of_nonneg (sub_nonneg.2 huv)]
        exact tabV_abs_lip hinc hsl hVa hM huv (hex v hv)
      · rw [abs_sub_comm, abs_sub_comm v u, abs_of_nonneg (sub_nonneg.2 huv)]
        exact tabV_abs_lip hinc hsl hVa hM huv (hex u hu)
    have hhead : |a' - a| ≤ δz ∧ |Va' - Va| ≤ δV := by
      cases hclose with
      | cons h _ => exact h
    have hδV : 0 ≤ δV := le_trans (abs_nonneg _) hhead.2
    have hz : ∀ (l : List (ℝ × ℝ)) (c Vc u : ℝ), u ≤ c → tabV ((c, Vc) :: l) sa u = 0 := by
      intro l c Vc u hu
      cases l with
      | nil => exact tabV_single_le hu
      | cons q r => obtain ⟨d, Vd⟩ := q; exact tabV_cons_cons_le hu
    rcases eq_or_lt_of_le hxa' with hxeq | hax'
    · rw [hz rest' a' Va' x hxeq.ge, zero_sub, abs_neg]
      have haL : a ≤ L := hmemL (a, Va) (by simp)
      have h1 := hg a x haL hxL
      rw [hz rest a Va a le_rfl, sub_zero, abs_of_nonneg (sub_nonneg.2 hxa)] at h1
      have h2 : x - a ≤ δz := by
        have := le_abs_self (a' - a)
        linarith [hhead.1]
      have h3 := mul_le_mul_of_nonneg_left h2 hM
      linarith
    · have hex' : ∃ q ∈ (a', Va') :: rest', x ≤ q.1 := ⟨_, List.getLast_mem hne', hxL'⟩
      exact perturb_aux (tabV ((a, Va) :: rest) sa) sa M δz δV L hM hg rest rest' a Va a' Va'
        hclose hinc hinc' x hax' hex' hxL hmemL (fun u _ => rfl)

end FloodLeanSubgridHtabBias
