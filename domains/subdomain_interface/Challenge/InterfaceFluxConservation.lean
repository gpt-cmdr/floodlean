module

public import FloodLeanSubdomainInterface.Spec.InterfaceFluxConservation

/-! Frozen challenge statements for `InterfaceFluxConservation`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanSubdomainInterface.InterfaceFluxConservation

/-- IF.1 Skew-symmetric face fluxes cancel pairwise: `∑ i, ∑ j, q i j = 0`. -/
theorem flux_double_sum_zero {n : Type*} [Fintype n] (q : n → n → ℝ) (dt : ℝ)
    (h : SkewInterfaceExchange q dt) :
    ∑ i, ∑ j, q i j = 0 := sorry

/-- IF.2 Exact discrete global mass conservation: total volume change equals `dt` times the
total external forcing (no mass is created or destroyed on any interior face or interface). -/
theorem global_mass_conservation {n : Type*} [Fintype n] (q : n → n → ℝ) (dt : ℝ)
    (h : SkewInterfaceExchange q dt) (V b : n → ℝ) :
    totalVolume (stepVolume V b q dt) - totalVolume V = dt * ∑ i, b i := sorry

/-- IF.3 Interface flux antisymmetry: `Q(s → t) = -Q(t → s)`. -/
theorem interfaceFlux_antisymm {n σ : Type*} [Fintype n] [DecidableEq σ]
    (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ) (s t : σ) :
    interfaceFlux part q s t = -interfaceFlux part q t s := sorry

/-- IF.4 A subdomain exchanges zero net flux with itself. -/
theorem interfaceFlux_self_zero {n σ : Type*} [Fintype n] [DecidableEq σ]
    (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ) (s : σ) :
    interfaceFlux part q s s = 0 := sorry

/-- IF.5 Subdomain volumes of a partition add up to the total volume. -/
theorem subdomain_sum_volume {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
    (part : n → σ) (V : n → ℝ) :
    ∑ s, subdomainVolume part V s = totalVolume V := sorry

/-- IF.6 Cell outflow splits by destination subdomain. -/
theorem netOutflow_fiberwise {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
    (part : n → σ) (q : n → n → ℝ) (i : n) :
    netOutflow q i = ∑ t, ∑ j ∈ cellsOf part t, q i j := sorry

/-- IF.7 Subdomain balance: each subdomain's volume change equals `dt` times its own forcing
minus its net flux across interfaces to the other subdomains only. -/
theorem subdomain_balance {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
    (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ)
    (V b : n → ℝ) (s : σ) :
    subdomainVolume part (stepVolume V b q dt) s - subdomainVolume part V s =
      dt * (subdomainForcing part b s -
        ∑ t ∈ Finset.univ.erase s, interfaceFlux part q s t) := sorry

/-- IF.8 All subdomain-to-subdomain interface fluxes cancel in total. -/
theorem interface_fluxes_cancel {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
    (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ) :
    ∑ s, ∑ t, interfaceFlux part q s t = 0 := sorry

/-- IF.9 Summing subdomain balances over the partition recovers exact global conservation. -/
theorem partition_global_conservation {n σ : Type*} [Fintype n] [Fintype σ] [DecidableEq σ]
    (q : n → n → ℝ) (dt : ℝ) (h : SkewInterfaceExchange q dt) (part : n → σ) (V b : n → ℝ) :
    ∑ s, (subdomainVolume part (stepVolume V b q dt) s - subdomainVolume part V s) =
      dt * ∑ s, subdomainForcing part b s := sorry

/-- IF.10 Counterexample showing loss of the conservation guarantee without skew-symmetry:
a one-sided (mismatched) interface hand-off, where cell `0` books an outflow of `1` towards
cell `1` but cell `1` books no matching inflow, destroys one unit of volume in one unit step
with zero storage and zero forcing. -/
theorem nonskew_interface_creates_mass :
    ∃ q : Fin 2 → Fin 2 → ℝ, ¬ SkewInterfaceExchange q 1 ∧
      totalVolume (stepVolume (fun _ => 0) (fun _ => 0) q 1) = -1 := sorry

end FloodLeanSubdomainInterface.InterfaceFluxConservation
