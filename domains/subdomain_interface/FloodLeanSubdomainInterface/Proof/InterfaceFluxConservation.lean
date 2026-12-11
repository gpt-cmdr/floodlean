module

public import FloodLeanSubdomainInterface.Spec.InterfaceFluxConservation

/-!
Proof plan — `InterfaceFluxConservation` (`IF.1`–`IF.10`)
Strategy: Skew-symmetry turns the double face-flux sum into its own negative (`Finset.sum_comm`),
so it vanishes; the global balance then follows by linearity. Subdomain balances split each
cell's outflow fiberwise over destination subdomains (`Finset.sum_fiberwise`), swap the order of
summation, and isolate the (vanishing) self-interface term with `Finset.add_sum_erase`.
Lemmas: `flux_double_sum_zero` (proved) · `global_mass_conservation` (proved) ·
  `interfaceFlux_antisymm` (proved) · `interfaceFlux_self_zero` (proved) ·
  `subdomain_sum_volume` (proved) · `netOutflow_fiberwise` (proved) ·
  `subdomain_balance` (proved) · `interface_fluxes_cancel` (proved) ·
  `partition_global_conservation` (proved) · `nonskew_interface_creates_mass` (proved)
Paired sign/magnitude probes (standalone L1 model probes; compiled-engine L2 pending):
  `probe_if_skew_conservation_exact`, `probe_if_nonskew_interface_mass_creation`,
  `probe_if_async_dt_interface_defect`, `probe_if_dry_clamp_mass_defect`
first_unjustified_step: The update `V' = V + dt * (b - ∑ q)` assumes one shared `dt` and one shared face flux value per interface face across both subdomains, and no post-update dry-cell clamp; sub-cycled (asynchronous) interface exchange and positivity clamping are outside the model and only probed numerically.
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanSubdomainInterface.InterfaceFluxConservation

/-- IF.1 Skew-symmetric face fluxes cancel pairwise: `∑ i, ∑ j, q i j = 0`. -/
theorem flux_double_sum_zero {n : Type*} [Fintype n] (q : n → n → ℝ) (dt : ℝ)
    (h : SkewInterfaceExchange q dt) :
    ∑ i, ∑ j, q i j = 0 := by
  have h1 : ∑ i, ∑ j, q i j = -∑ i, ∑ j, q i j := by
    calc ∑ i, ∑ j, q i j = ∑ i, ∑ j, -q j i :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h.hSkew i j))
      _ = -∑ i, ∑ j, q j i := by simp only [Finset.sum_neg_distrib]
      _ = -∑ i, ∑ j, q i j := by rw [Finset.sum_comm]
  linarith

/-- IF.2 Exact discrete global mass conservation: total volume change equals `dt` times the
total external forcing (no mass is created or destroyed on any interior face or interface). -/
theorem global_mass_conservation {n : Type*} [Fintype n] (q : n → n → ℝ) (dt : ℝ)
    (h : SkewInterfaceExchange q dt) (V b : n → ℝ) :
    totalVolume (stepVolume V b q dt) - totalVolume V = dt * ∑ i, b i := by
  have hz := flux_double_sum_zero q dt h
  unfold totalVolume stepVolume netOutflow
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hz]
  ring

/-- IF.3 Interface flux antisymmetry: `Q(s → t) = -Q(t → s)`. -/
theorem interfaceFlux_antisymm {n σ : Type*} [Fintype n] [DecidableEq σ]
    (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ) (s t : σ) :
    interfaceFlux part q s t = -interfaceFlux part q t s := by
  unfold interfaceFlux
  calc ∑ i ∈ cellsOf part s, ∑ j ∈ cellsOf part t, q i j
        = ∑ i ∈ cellsOf part s, ∑ j ∈ cellsOf part t, -q j i :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h.hSkew i j))
    _ = -∑ i ∈ cellsOf part s, ∑ j ∈ cellsOf part t, q j i := by
          simp only [Finset.sum_neg_distrib]
    _ = -∑ j ∈ cellsOf part t, ∑ i ∈ cellsOf part s, q j i := by rw [Finset.sum_comm]

/-- IF.4 A subdomain exchanges zero net flux with itself. -/
theorem interfaceFlux_self_zero {n σ : Type*} [Fintype n] [DecidableEq σ]
    (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ) (s : σ) :
    interfaceFlux part q s s = 0 := by
  have := interfaceFlux_antisymm q dt h part s s
  linarith

/-- IF.5 Subdomain volumes of a partition add up to the total volume. -/
theorem subdomain_sum_volume {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
    (part : n → σ) (V : n → ℝ) :
    ∑ s, subdomainVolume part V s = totalVolume V := by
  unfold subdomainVolume cellsOf totalVolume
  exact Finset.sum_fiberwise Finset.univ part V

/-- IF.6 Cell outflow splits by destination subdomain. -/
theorem netOutflow_fiberwise {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
    (part : n → σ) (q : n → n → ℝ) (i : n) :
    netOutflow q i = ∑ t, ∑ j ∈ cellsOf part t, q i j := by
  unfold netOutflow cellsOf
  exact (Finset.sum_fiberwise Finset.univ part (q i)).symm

/-- IF.7 Subdomain balance: each subdomain's volume change equals `dt` times its own forcing
minus its net flux across interfaces to the other subdomains only. -/
theorem subdomain_balance {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
    (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ)
    (V b : n → ℝ) (s : σ) :
    subdomainVolume part (stepVolume V b q dt) s - subdomainVolume part V s =
      dt * (subdomainForcing part b s -
        ∑ t ∈ Finset.univ.erase s, interfaceFlux part q s t) := by
  have hsplit : ∑ i ∈ cellsOf part s, netOutflow q i = ∑ t, interfaceFlux part q s t := by
    unfold interfaceFlux
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => netOutflow_fiberwise part q i)
  have herase := Finset.add_sum_erase Finset.univ (fun t => interfaceFlux part q s t)
    (Finset.mem_univ s)
  have hself := interfaceFlux_self_zero q dt h part s
  unfold subdomainVolume subdomainForcing stepVolume
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsplit, ← herase, hself]
  ring

/-- IF.8 All subdomain-to-subdomain interface fluxes cancel in total. -/
theorem interface_fluxes_cancel {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
    (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ) :
    ∑ s, ∑ t, interfaceFlux part q s t = 0 := by
  have hinner : ∀ s, ∑ t, interfaceFlux part q s t = ∑ i ∈ cellsOf part s, netOutflow q i := by
    intro s
    unfold interfaceFlux
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl (fun i _ => netOutflow_fiberwise part q i)).symm
  rw [Finset.sum_congr rfl (fun s _ => hinner s)]
  have hfib : ∑ s, ∑ i ∈ cellsOf part s, netOutflow q i = ∑ i, netOutflow q i := by
    unfold cellsOf
    exact Finset.sum_fiberwise Finset.univ part (netOutflow q)
  rw [hfib]
  unfold netOutflow
  exact flux_double_sum_zero q dt h

/-- IF.9 Summing subdomain balances over the partition recovers exact global conservation. -/
theorem partition_global_conservation {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
    (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ) (V b : n → ℝ) :
    ∑ s, (subdomainVolume part (stepVolume V b q dt) s - subdomainVolume part V s) =
      dt * ∑ s, subdomainForcing part b s := by
  rw [Finset.sum_sub_distrib, subdomain_sum_volume, subdomain_sum_volume,
    global_mass_conservation q dt h]
  congr 1
  unfold subdomainForcing cellsOf
  exact (Finset.sum_fiberwise Finset.univ part b).symm

/-- IF.10 Counterexample showing loss of the conservation guarantee without skew-symmetry:
a one-sided (mismatched) interface hand-off, where cell `0` books an outflow of `1` towards
cell `1` but cell `1` books no matching inflow, destroys one unit of volume in one unit step
with zero storage and zero forcing. -/
theorem nonskew_interface_creates_mass :
    ∃ q : Fin 2 → Fin 2 → ℝ, ¬ SkewInterfaceExchange q 1 ∧
      totalVolume (stepVolume (fun _ => 0) (fun _ => 0) q 1) = -1 := by
  refine ⟨fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_, ?_⟩
  · intro hs
    have := hs.hSkew 0 1
    norm_num at this
  · unfold totalVolume stepVolume netOutflow
    simp only [Fin.sum_univ_two]
    norm_num

end FloodLeanSubdomainInterface.InterfaceFluxConservation
