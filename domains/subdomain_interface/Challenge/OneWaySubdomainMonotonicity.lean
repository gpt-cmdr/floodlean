module

public import FloodLeanSubdomainInterface.Spec.OneWaySubdomainMonotonicity

/-! Frozen challenge statements for `OneWaySubdomainMonotonicity`.
Trusted statement surface; provers never edit this file. -/

@[expose] public section

namespace FloodLeanSubdomainInterface.OneWaySubdomainMonotonicity

/-- OW.1 Discrete maximum principle: a monotone subgrid operator is inverse-positive,
`A x ≥ 0 → x ≥ 0`. -/
theorem monotone_operator_nonneg {n : Type*} [Fintype n] (A : n → n → ℝ) (γ : ℝ)
    (h : MonotoneSubgridOperator A γ) (x : n → ℝ) (hx : ∀ i, 0 ≤ matVec A x i) :
    ∀ i, 0 ≤ x i := sorry

/-- OW.2 `l_inf` stability: `|(A x) i| ≤ M` for all `i` implies `|x i| ≤ M / γ`. -/
theorem monotone_operator_sup_bound {n : Type*} [Fintype n] (A : n → n → ℝ) (γ : ℝ)
    (h : MonotoneSubgridOperator A γ) (x : n → ℝ) (M : ℝ)
    (hx : ∀ i, |matVec A x i| ≤ M) :
    ∀ i, |x i| ≤ M / γ := sorry

/-- OW.3 Uniqueness: a monotone subgrid operator is injective. -/
theorem monotone_operator_injective {n : Type*} [Fintype n] (A : n → n → ℝ) (γ : ℝ)
    (h : MonotoneSubgridOperator A γ) (x y : n → ℝ)
    (hxy : ∀ i, matVec A x i = matVec A y i) : x = y := sorry

/-- OW.4 Comparison principle for one-way breakout: raising the interface stage
(`hΓ₁ ≤ hΓ₂`, i.e. `δhΓ ≥ 0`) can only raise every interior stage (`h₁ ≤ h₂`). -/
theorem breakout_comparison {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (B : n → m → ℝ) (γ β : ℝ) (h : OneWayBreakoutValid A B γ β)
    (r : n → ℝ) (hΓ₁ hΓ₂ : m → ℝ) (h₁ h₂ : n → ℝ)
    (hs₁ : IsSubdomainSolution A B r hΓ₁ h₁) (hs₂ : IsSubdomainSolution A B r hΓ₂ h₂)
    (hle : ∀ k, hΓ₁ k ≤ hΓ₂ k) :
    ∀ i, h₁ i ≤ h₂ i := sorry

/-- OW.5 Exact perturbation bound: an interface stage rise `0 ≤ δhΓ ≤ δ` produces an interior
rise `0 ≤ δh ≤ β δ / γ` (paired magnitude bound for the OW.4 sign result). -/
theorem breakout_perturbation_bound {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (B : n → m → ℝ) (γ β : ℝ) (h : OneWayBreakoutValid A B γ β)
    (r : n → ℝ) (hΓ₁ hΓ₂ : m → ℝ) (h₁ h₂ : n → ℝ)
    (hs₁ : IsSubdomainSolution A B r hΓ₁ h₁) (hs₂ : IsSubdomainSolution A B r hΓ₂ h₂)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ k, hΓ₁ k ≤ hΓ₂ k ∧ hΓ₂ k - hΓ₁ k ≤ δ) :
    ∀ i, 0 ≤ h₂ i - h₁ i ∧ h₂ i - h₁ i ≤ β * δ / γ := sorry

/-- OW.6 Determinism: for fixed data, the one-way breakout interior solve is unique. -/
theorem breakout_solution_unique {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (B : n → m → ℝ) (γ β : ℝ) (h : OneWayBreakoutValid A B γ β)
    (r : n → ℝ) (hΓ : m → ℝ) (h₁ h₂ : n → ℝ)
    (hs₁ : IsSubdomainSolution A B r hΓ h₁) (hs₂ : IsSubdomainSolution A B r hΓ h₂) :
    h₁ = h₂ := sorry

/-- OW.7 Exact one-way decoupling: if the downstream-to-upstream (backwater) coupling vanishes,
the upstream subdomain solution is independent of the downstream stage. -/
theorem zero_backwater_decoupling {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (γ : ℝ) (h : MonotoneSubgridOperator A γ) (B : n → m → ℝ) (hB0 : ∀ i k, B i k = 0)
    (r : n → ℝ) (hD₁ hD₂ : m → ℝ) (h₁ h₂ : n → ℝ)
    (hs₁ : IsSubdomainSolution A B r hD₁ h₁) (hs₂ : IsSubdomainSolution A B r hD₂ h₂) :
    h₁ = h₂ := sorry

/-- OW.8 Supercritical interface outflow (`c ≤ u`): both characteristic speeds point out of
the upstream subdomain (`u - c ≥ 0`, `u + c > 0`) and the backwater coupling vanishes. -/
theorem supercritical_backwater_zero (κ u c : ℝ) (h : SupercriticalOutflow κ u c) :
    backwaterCoupling κ u c = 0 ∧ 0 ≤ u - c ∧ 0 < u + c := sorry

/-- OW.9 Exact one-way breakout validity at supercritical interfaces: when every interface
face is supercritical, the upstream interior solve with backwater coupling
`κ * max 0 (c - u)` is independent of the downstream stage. -/
theorem supercritical_one_way_exact {n m : Type*} [Fintype n] [Fintype m] (A : n → n → ℝ)
    (γ : ℝ) (hA : MonotoneSubgridOperator A γ) (κ : n → m → ℝ) (u c : m → ℝ)
    (hsup : ∀ i k, SupercriticalOutflow (κ i k) (u k) (c k))
    (r : n → ℝ) (hD₁ hD₂ : m → ℝ) (h₁ h₂ : n → ℝ)
    (hs₁ : IsSubdomainSolution A (fun i k => backwaterCoupling (κ i k) (u k) (c k)) r hD₁ h₁)
    (hs₂ : IsSubdomainSolution A (fun i k => backwaterCoupling (κ i k) (u k) (c k)) r hD₂ h₂) :
    h₁ = h₂ := sorry

/-- OW.10 Subcritical interface (`u < c`) with `κ > 0`: the backwater coupling is strictly
positive, so the one-way decoupling hypothesis of OW.7 genuinely fails. -/
theorem subcritical_backwater_active (κ u c : ℝ) (hκ : 0 < κ) (hsub : u < c) :
    0 < backwaterCoupling κ u c := sorry

end FloodLeanSubdomainInterface.OneWaySubdomainMonotonicity
