module

public import FloodLeanSwmm.Spec.T13_SwmmSlotVarstep

/-! T13 challenge `SwmmSlotVarstep`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

open Finset Matrix FloodLeanSwmm.Core
namespace FloodLeanSwmm.SwmmSlotVarstep

/-- T13.1a [H] Elementary helper: for any valid Preissmann-slot pipe (`g, A_full, T_slot, L > 0`),
the slot gravity-wave celerity `c_slot = sqrt(g * A_full / T_slot)` is strictly positive and
squares to `g * A_full / T_slot`. -/
theorem slot_wave_speed_pos {p : SlotPipeParams} (hp : p.Valid) :
    0 < slotWaveSpeed p ∧ (slotWaveSpeed p) ^ 2 = p.g * p.A_full / p.T_slot := sorry

/-- T13.1b [H] Elementary helper: for any valid Preissmann-slot pipe, the Courant step
`dt_cfl = L / (|v| + c_slot)` is strictly positive, bounded above by `L / c_slot`, and
satisfies `dt_cfl * (|v| + c_slot) = L`. -/
theorem slot_courant_bound {p : SlotPipeParams} (hp : p.Valid) :
    0 < slotCourantStep p ∧
    slotCourantStep p ≤ p.L / slotWaveSpeed p ∧
    slotCourantStep p * (|p.v| + slotWaveSpeed p) = p.L := sorry

/-- T13.2a [H] Whenever all conduits satisfy the `getLinkStep` skip flag (`isSurcharged = true`)
and all nodes are outfalls or at/above crown, unpatched `getVariableStep` skips every element
and returns `maxStep` unchanged. -/
theorem unpatched_varstep_returns_maxStep_when_all_surcharged
    {maxStep : ℝ} {links : List LinkStepState} {nodes : List NodeStepState}
    (hlinks : ∀ lk ∈ links, lk.isSurcharged = true)
    (hnodes : ∀ nd ∈ nodes, nd.isOutfall = true ∨ nd.crownDepth ≤ nd.depth + nd.fudge) :
    unpatchedVariableStep maxStep links nodes = maxStep := sorry

/-- T13.2b [H] Unpatched `getVariableStep` bypass is unbounded on a coupled 1-pipe surcharged
network in the abstract `SlotPipeParams.Valid` parameter space: for any `maxStep > 0` and
target threshold `M > 0`, there exist valid pipe parameters `p`, a 1-link list `[lk]` with
`lk.freeStep = slotCourantStep p`, and a 1-node list `[nd]` with `nd.surfArea = p.T_slot * p.L / 2`
and `nd.conductanceRate = p.g * p.A_full / p.L` such that on THAT SAME network:
(i) unpatched `getVariableStep` returns `maxStep`,
(ii) the coupled 1-node mode stiffness `μ` at `dt = maxStep` equals
`2 * (slotWaveSpeed p * maxStep / p.L)²`,
(iii) both `μ` and `maxStep / slotCourantStep p` strictly exceed `M`, and
(iv) `picardModeMatrix (1 / 2) μ` has an explicit real unstable eigenvalue `r ≤ -1`.
(Note: in SWMM `getSlotWidth` enforces a Sjöberg floor `T_slot ≥ 0.01 * wMax` rather than
allowing `T_slot → 0`; concrete pipes such as #247 still exceed `μ = 18`.) -/
theorem unpatched_varstep_bypass_unbounded {maxStep M : ℝ}
    (hmax : 0 < maxStep) (hM : 0 < M) :
    ∃ (p : SlotPipeParams) (lk : LinkStepState) (nd : NodeStepState),
      p.Valid ∧
      lk.isSurcharged = true ∧
      lk.freeStep = slotCourantStep p ∧
      nd.IsSurcharged ∧
      nd.surfArea = p.T_slot * p.L / 2 ∧
      nd.conductanceRate = p.g * p.A_full / p.L ∧
      unpatchedVariableStep maxStep [lk] [nd] = maxStep ∧
      let κ_rate : Fin 1 → ℝ := fun _ => nd.conductanceRate
      let m : Fin 1 → ℝ := fun _ => nd.surfArea
      let μ : ℝ :=
        maxStep * edgeEnergy (fun _ _ => (0 : ℝ)) (fun i => maxStep * κ_rate i) (fun _ => 1) /
          ∑ i : Fin 1, m i * (1 : ℝ) ^ 2
      μ = 2 * (slotWaveSpeed p * maxStep / p.L) ^ 2 ∧
      M < μ ∧
      M < maxStep / slotCourantStep p ∧
      (∃ r : ℝ, IsModeEigenvalue (1 / 2) μ (r : ℂ) ∧ r ≤ -1) := sorry

/-- T13.3a0 [H] Explicit 2×2 Picard operator, characteristic polynomial, and spectrum:
the linearized link-then-node relaxed pass `picardPass ω μ` is represented by
`picardModeMatrix ω μ`, whose characteristic polynomial `det(z I - picardModeMatrix ω μ)`
is identically `passPoly ω μ z`; complex eigenvalues of `picardModeMatrix ω μ` are
precisely the roots of `passPoly ω μ`; for `0 < ω ≤ 1` and `μ ≥ 0`, every eigenvalue lies
strictly inside the unit disk iff `μ < picardThreshold ω`; and at `ω = 1 / 2`, every
eigenvalue has modulus exactly `1 / 2` for all `μ ∈ [0, 16]`. -/
theorem picard_operator_charpoly_and_spectrum :
    (∀ ω μ r y : ℝ,
      (picardModeMatrix ω μ *ᵥ ![r, y]) 0 = (picardPass ω μ (r, y)).1 ∧
      (picardModeMatrix ω μ *ᵥ ![r, y]) 1 = (picardPass ω μ (r, y)).2) ∧
    (∀ ω μ : ℝ, ∀ z : ℂ,
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (picardModeMatrix ω μ).map Complex.ofReal) = passPoly ω μ z) ∧
    (∀ ω μ : ℝ, ∀ z : ℂ, IsModeEigenvalue ω μ z ↔ passPoly ω μ z = 0) ∧
    (∀ ω μ : ℝ, 0 < ω → ω ≤ 1 → 0 ≤ μ →
      ((∀ z : ℂ, IsModeEigenvalue ω μ z → ‖z‖ < 1) ↔ μ < picardThreshold ω)) ∧
    (∀ μ : ℝ, 0 ≤ μ → μ ≤ 16 →
      ∀ z : ℂ, IsModeEigenvalue (1 / 2) μ z → ‖z‖ = 1 / 2) := sorry

/-- T13.3a1 [H] Coupled `n`-node frozen-coefficient Picard mode reduction: on any
generalized eigenvector `v ≠ 0` satisfying `assemble K κ *ᵥ v = lam • (fun i => m i * v i)`
(with `EdgeData K` and `m > 0`), the invariant 2D subspace `(a • v, b • v)` evolves under
`networkPicardPass ω dt K κ m` identically as `picardPass ω (dt * lam) (a, b)`, where
`dt * lam` equals the Rayleigh quotient `dt * edgeEnergy K κ v / ∑ i, m i * v i ^ 2`. -/
theorem network_picard_mode_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {K : n → n → ℝ} {κ m v : n → ℝ} {ω dt lam : ℝ}
    (hK : EdgeData K) (hm : ∀ i, 0 < m i) (hv : v ≠ 0)
    (heig : assemble K κ *ᵥ v = lam • (fun i => m i * v i)) :
    dt * lam = dt * edgeEnergy K κ v / ∑ i, m i * v i ^ 2 ∧
    ∀ a b : ℝ,
      networkPicardPass ω dt K κ m (a • v, b • v) =
        ((picardPass ω (dt * lam) (a, b)).1 • v,
         (picardPass ω (dt * lam) (a, b)).2 • v) := sorry

/-- T13.3a [H] Exact coupled Picard stability threshold: for under-relaxation `ω ∈ (0, 1]`
and mode parameter `μ = dt * λ_k ≥ 0`, every eigenvalue of `picardModeMatrix ω μ`
(equivalently every root of `passPoly ω μ`) lies strictly inside the unit disk iff
`μ < 2 * ((2 - ω) / ω)²`; whenever `μ ≥ 2 * ((2 - ω) / ω)²`, an explicit real root
`r ≤ -1` witnesses divergence. -/
theorem slot_picard_stability_threshold {ω μ : ℝ}
    (hω : 0 < ω) (hω1 : ω ≤ 1) (hμ : 0 ≤ μ) :
    ((∀ z : ℂ, passPoly ω μ z = 0 → ‖z‖ < 1) ↔ μ < picardThreshold ω) ∧
    (picardThreshold ω ≤ μ → ∃ r : ℝ, passPoly ω μ (r : ℂ) = 0 ∧ r ≤ -1) := sorry

/-- T13.3b [H] SWMM default under-relaxation `ω = 1 / 2`: the exact stability threshold is
`μ < 18`; for every `μ ∈ [0, 16]`, every root of `passPoly (1 / 2) μ` (every eigenvalue
of `picardModeMatrix (1 / 2) μ`) has modulus identically `1 / 2` (spectral radius `1 / 2`;
note that at `μ = 16` the mode matrix has a defective double eigenvalue `-1 / 2`, so this
is a spectral-radius bound rather than a single-pass operator norm contraction); and for
every `μ ≥ 18`, an explicit real root `r ≤ -1` witnesses divergence. -/
theorem slot_picard_omega_half_radius :
    picardThreshold (1 / 2) = 18 ∧
    (∀ μ : ℝ, 0 ≤ μ → μ ≤ 16 → ∀ z : ℂ, passPoly (1 / 2) μ z = 0 → ‖z‖ = 1 / 2) ∧
    (∀ μ : ℝ, 18 ≤ μ → ∃ r : ℝ, passPoly (1 / 2) μ (r : ℂ) = 0 ∧ r ≤ -1) := sorry

/-- T13.3c [H] Scalar comparison baseline (uncoupled 1-field damped nodal iteration,
distinct from the coupled 2-field Gauss-Seidel pass): for `ω ∈ (0, 1]`, `dt ≥ 0`, `lam ≥ 0`,
`|1 - ω * (1 + dt * lam)| < 1` holds iff `dt * lam < 2 / ω - 1` (`= 3` at `ω = 1 / 2`),
and whenever `2 / ω - 1 ≤ dt * lam`, the factor satisfies `≤ -1`. -/
theorem damped_scalar_contraction_iff {ω dt lam : ℝ}
    (hω : 0 < ω) (hω1 : ω ≤ 1) (hdt : 0 ≤ dt) (hlam : 0 ≤ lam) :
    (|dampedScalarFactor ω dt lam| < 1 ↔ dt * lam < 2 / ω - 1) ∧
    (2 / ω - 1 ≤ dt * lam → dampedScalarFactor ω dt lam ≤ -1) := sorry

/-- T13.4a [H] Gershgorin quadratic-form bound: for any symmetric non-negative edge weights `K`
and non-negative boundary conductances `κ`, `edgeEnergy K κ v ≤ 2 * ∑ i, (offSum K i + κ i) * v i ^ 2`. -/
theorem edgeEnergy_le_two_diag {n : Type*} [Fintype n] [DecidableEq n]
    {K : n → n → ℝ} {κ : n → ℝ} (hK : EdgeData K) (hκ : ∀ i, 0 ≤ κ i) (v : n → ℝ) :
    edgeEnergy K κ v ≤ 2 * ∑ i, (offSum K i + κ i) * v i ^ 2 := sorry

/-- T13.4b [H] Local sufficient step for `ω = 1 / 2`: if `dt * (offSum K i + κ i) ≤ 8 * m i`
at every node, then `dt * edgeEnergy K κ v ≤ 16 * ∑ i, m i * v i ^ 2` for every head vector `v`. -/
theorem local_step_sufficient {n : Type*} [Fintype n] [DecidableEq n]
    {K : n → n → ℝ} {κ m : n → ℝ} {dt : ℝ}
    (hK : EdgeData K) (hκ : ∀ i, 0 ≤ κ i) (hdt : 0 ≤ dt)
    (hloc : ∀ i, dt * (offSum K i + κ i) ≤ 8 * m i) (v : n → ℝ) :
    dt * edgeEnergy K κ v ≤ 16 * ∑ i, m i * v i ^ 2 := sorry

/-- T13.4c [H] Mixed-network frozen-conductance spectral-radius bound for the 1-pass SLOT
limiter: for the frozen-coefficient, frictionless linearization of SWMM's link-then-node
pass (`ω = 1 / 2`) on any network with surcharged subset `S : Finset n` and any positive
`CourantFactor` `α > 0` (capped internally to `αEff = min α (3 / 4)`), `dt = patchedVariableStep
.slot α maxStep links nodes` satisfies `0 ≤ dt ≤ maxStep`, enforces the per-node bound
`dt² * (offSum K_rate i + κ_rate i) ≤ 8 * αEff² * m i` on every `i ∈ S`, bounds the
Rayleigh quotient `μ(v)` of every nonzero head perturbation `v` supported on `S`
(unsurcharged nodes held fixed; recovers all-surcharged networks when `S = univ`) by
`16 * αEff² ≤ 9 < 16 < 18`, and places every eigenvalue of `picardModeMatrix (1 / 2) (μ(v))`
at modulus `1 / 2`. Moreover, whenever `minStep ≤ dt`, the `MinRouteStep`-floored step
`patchedVariableStepFloored .slot α minStep maxStep links nodes` equals `dt` (whereas
`dt < minStep` lets `MinRouteStep` override the limiter). -/
theorem one_pass_surcharged_clamp_restores_contraction {n : Type*} [Fintype n] [DecidableEq n]
    {S : Finset n} {K_rate : n → n → ℝ} {κ_rate m : n → ℝ} {α minStep maxStep : ℝ}
    {links : List LinkStepState} {nodes : List NodeStepState}
    (hnet : SurchargedNetworkValid S K_rate κ_rate m α maxStep links nodes) :
    let dt := patchedVariableStep .slot α maxStep links nodes
    let αEff := min α (3 / 4)
    0 ≤ dt ∧ dt ≤ maxStep ∧
    (minStep ≤ dt → patchedVariableStepFloored .slot α minStep maxStep links nodes = dt) ∧
    (∀ i ∈ S, dt * (dt * (offSum K_rate i + κ_rate i)) ≤ 8 * αEff ^ 2 * m i) ∧
    (∀ v : n → ℝ, (∀ i, i ∉ S → v i = 0) →
      dt * edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v ≤
        16 * αEff ^ 2 * ∑ i, m i * v i ^ 2) ∧
    (∀ v : n → ℝ, v ≠ 0 → (∀ i, i ∉ S → v i = 0) →
      let μ :=
        dt * edgeEnergy (fun i j => dt * K_rate i j) (fun i => dt * κ_rate i) v /
          ∑ i, m i * v i ^ 2
      0 ≤ μ ∧ μ ≤ 16 * αEff ^ 2 ∧ μ ≤ 9 ∧
      ∀ z : ℂ, IsModeEigenvalue (1 / 2) μ z → ‖z‖ = 1 / 2) := sorry

/-- T13.4e [H] Friction- and regulator-aware two-branch nodal step bound (remediated
`dynwave.c:getPressureStep` v3): for any node with `k` friction-damped conduits
(`dqdh_j(t) = c_j * t / (1 + f_j * t)`), `dt`-independent regulator/inlet-control
conductance `dReg ≥ 0`, positive `area`, positive `tLast`, and ANY `CourantFactor` `α > 0`
(including `α ∈ (3 / 4, 2]`), `t = twoBranchPressureStep α area tLast (conduitConductance c f tLast) dReg`
is strictly positive and satisfies the exact local Picard budget
`t * (conduitConductance c f t + dReg) ≤ 8 * (min α (3 / 4))² * area ≤ (9 / 2) * area`
unconditionally for both shrinking (`t ≤ tLast`) and growing (`t > tLast`) steps and all
friction levels `f_j ≥ 0`. -/
theorem two_branch_pressure_step_safe {k : ℕ}
    {c f : Fin k → ℝ} {α area tLast dReg : ℝ}
    (hv : TwoBranchNodeValid c f α area tLast dReg) :
    let t := twoBranchPressureStep α area tLast (conduitConductance c f tLast) dReg
    0 < t ∧
    t * (conduitConductance c f t + dReg) ≤ 8 * (min α (3 / 4)) ^ 2 * area ∧
    8 * (min α (3 / 4)) ^ 2 * area ≤ (9 / 2) * area := sorry

/-- T13.4f [H] Monotonicity of the nodal Picard budget and frictionless domination
: for any valid two-branch node:
(i) any global step `dt` with `0 ≤ dt ≤ twoBranchPressureStep ...` keeps the node within its
exact local Picard budget `dt * (conduitConductance c f dt + dReg) ≤ 8 * (min α (3 / 4))² * area ≤ (9 / 2) * area`;
(ii) in the frictionless, conduit-only case (`f = 0`, `dReg = 0`), the two-branch C step
never exceeds the square-root step `min α (3 / 4) * sqrt(8 * area / ∑ j, c j)`. -/
theorem two_branch_pressure_step_mono_and_le_sqrt {k : ℕ}
    {c f : Fin k → ℝ} {α area tLast dReg : ℝ}
    (hv : TwoBranchNodeValid c f α area tLast dReg) :
    let tNode := twoBranchPressureStep α area tLast (conduitConductance c f tLast) dReg
    let αEff := min α (3 / 4)
    (∀ dt : ℝ, 0 ≤ dt → dt ≤ tNode →
      dt * (conduitConductance c f dt + dReg) ≤ 8 * αEff ^ 2 * area ∧
      8 * αEff ^ 2 * area ≤ (9 / 2) * area) ∧
    ((∀ j, f j = 0) → dReg = 0 →
      tNode ≤ αEff * Real.sqrt (8 * area / ∑ j : Fin k, c j)) := sorry

/-- T13.4g [H] Coupled network spectral-radius bound for the friction- and regulator-aware
two-branch `dynwave.c` v3 limiter: taking the network
minimum `dt = twoBranchNetworkStep ...` over all nodes in `nodeList` (covering `S`) and
`tUnpatched` enforces the exact friction- and regulator-aware per-node Picard budget on every
`i ∈ S`, bounds the Rayleigh quotient `μ` of every nonzero perturbation `v` supported on `S`
(unsurcharged nodes held fixed) by `16 * (min α (3 / 4))² ≤ 9 < 16 < 18`, and places every
eigenvalue of `picardModeMatrix (1 / 2) μ` at modulus `1 / 2`. -/
theorem two_branch_network_spectral_bound {n : Type*} [Fintype n] [DecidableEq n]
    {S : Finset n} {K_c K_f K_reg : n → n → ℝ} {κ_c κ_f κ_reg m : n → ℝ}
    {α tLast minStep tUnpatched : ℝ} {nodeList : List n}
    (hnet : TwoBranchNetworkValid S K_c K_f K_reg κ_c κ_f κ_reg m α tLast tUnpatched nodeList) :
    let dt := twoBranchNetworkStep S K_c K_f K_reg κ_c κ_f κ_reg m α tLast tUnpatched nodeList
    let αEff := min α (3 / 4)
    let K_eff := effEdgeConductance K_c K_f K_reg dt
    let κ_eff := effBdryConductance κ_c κ_f κ_reg dt
    0 ≤ dt ∧ dt ≤ tUnpatched ∧
    (minStep ≤ dt → max minStep dt = dt) ∧
    (∀ i ∈ S, dt * (offSum K_eff i + κ_eff i) ≤ 8 * αEff ^ 2 * m i ∧
      8 * αEff ^ 2 * m i ≤ (9 / 2) * m i) ∧
    (∀ v : n → ℝ, (∀ i, i ∉ S → v i = 0) →
      dt * edgeEnergy K_eff κ_eff v ≤ 16 * αEff ^ 2 * ∑ i, m i * v i ^ 2) ∧
    (∀ v : n → ℝ, v ≠ 0 → (∀ i, i ∉ S → v i = 0) →
      let μ := dt * edgeEnergy K_eff κ_eff v / ∑ i, m i * v i ^ 2
      0 ≤ μ ∧ μ ≤ 16 * αEff ^ 2 ∧ μ ≤ 9 ∧
      ∀ z : ℂ, IsModeEigenvalue (1 / 2) μ z → ‖z‖ = 1 / 2) := sorry

/-- T13.4d [H] Below-crown and EXTRAN invariance (with explicit storage-node scope):
(i) when no node is at or above crown (`∀ nd ∈ nodes, ¬ nd.IsSurcharged`),
`patchedVariableStep` equals `unpatchedVariableStep` for every surcharge method;
(ii) under `EXTRAN`, `patchedVariableStep` equals `unpatchedVariableStep` unconditionally;
(iii) every below-crown non-outfall node satisfies `¬ nd.IsSurcharged`, whereas a storage
node (`isStorage = true, isOutfall = false`) with water level at or above connecting-pipe
crown (`fudge < crownDepth ≤ depth + fudge`) satisfies `nd.IsSurcharged` and is scanned. -/
theorem free_surface_untouched (α maxStep : ℝ)
    (links : List LinkStepState) (nodes : List NodeStepState) :
    ((∀ nd ∈ nodes, ¬ nd.IsSurcharged) →
      ∀ method : SurchargeMethod,
        patchedVariableStep method α maxStep links nodes =
          unpatchedVariableStep maxStep links nodes) ∧
    patchedVariableStep .extran α maxStep links nodes =
      unpatchedVariableStep maxStep links nodes ∧
    (∀ nd : NodeStepState, nd.isOutfall = false → nd.depth + nd.fudge < nd.crownDepth →
      ¬ nd.IsSurcharged) ∧
    (∀ nd : NodeStepState, nd.isOutfall = false → nd.isStorage = true →
      nd.fudge < nd.crownDepth → nd.crownDepth ≤ nd.depth + nd.fudge →
      nd.IsSurcharged) := sorry

end FloodLeanSwmm.SwmmSlotVarstep
