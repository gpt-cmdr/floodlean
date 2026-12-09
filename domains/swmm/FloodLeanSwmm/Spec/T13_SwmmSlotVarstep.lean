module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
public import FloodLeanSwmm.Spec.GraphEnergy

/-! T13 spec `SwmmSlotVarstep`: EPA SWMM Preissmann-slot + variable-step surcharged
timestep bypass, explicit linearized link-then-node Picard operator, and 1-pass
surcharged stability limiter (`USEPA/Stormwater-Management-Model#247`,
`src/solver/dynwave.c`, `src/solver/dwflow.c`).

Honest scope: The spectral theorems concern the frozen-coefficient, frictionless
linearization of SWMM's coupled link-then-node relaxed Picard pass with `ω = 1/2`
on the surcharged node subset `S`, together with the two-branch friction- and
regulator-aware nodal step bound `twoBranchPressureStep`. They provide a formal
design rationale for the limiter in the linearized model, not a proof about the
full nonlinear `dynwave.c` solver (unrelaxed pass 0, finite `MaxTrials`,
iterate-dependent `B`/`M`, non-smooth clamps, link bypassing, outfall updates,
and `MinRouteStep` floor override).

Definitions only. Trusted; provers never edit this file. -/

@[expose] public section

noncomputable section

open Finset Matrix FloodLeanSwmm.Core
open scoped Classical
namespace FloodLeanSwmm.SwmmSlotVarstep

/-- Physical parameters of a pressurized conduit under Preissmann slot surcharge
(`dwflow.c:575-619`, `link.c`). Note: in SWMM `getSlotWidth` enforces a Sjöberg
lower floor `T_slot ≥ 0.01 * wMax`; this structure represents the abstract positive
parameter space. -/
structure SlotPipeParams where
  g : ℝ
  A_full : ℝ
  T_slot : ℝ
  L : ℝ
  v : ℝ

/-- Physical validity bundle for a pressurized Preissmann-slot pipe:
positive gravity, full pipe area, slot top width, and pipe length. -/
structure SlotPipeParams.Valid (p : SlotPipeParams) : Prop where
  hg : 0 < p.g
  hA : 0 < p.A_full
  hT : 0 < p.T_slot
  hL : 0 < p.L

/-- Preissmann slot gravity-wave celerity `c_slot = sqrt(g * A_full / T_slot)`. -/
def slotWaveSpeed (p : SlotPipeParams) : ℝ :=
  Real.sqrt (p.g * p.A_full / p.T_slot)

/-- Preissmann slot Courant time step `dt_cfl = L / (|v| + c_slot)`. -/
def slotCourantStep (p : SlotPipeParams) : ℝ :=
  p.L / (|p.v| + slotWaveSpeed p)

/-- Surcharge method selector (`enums.h`, `dynwave.c:159, 677`). -/
inductive SurchargeMethod where
  | extran
  | slot
  deriving DecidableEq

/-- Per-conduit state inspected by `getLinkStep` (`dynwave.c:851-892`).
The boolean `isSurcharged` abstracts all `getLinkStep` skip conditions: full closed
conduits (`link_getFroude = 0 ≤ 0.01`) as well as negligible flow (`q ≤ FUDGE`)
or area (`a1 ≤ FUDGE`). -/
structure LinkStepState where
  isSurcharged : Bool
  freeStep : ℝ

/-- Per-node state inspected by `getNodeStep` (`dynwave.c:938-978`) and
`getPressureStep` (1-pass SLOT surcharged limiter).
`isStorage` distinguishes `STORAGE` units from junctions; `conductanceRate` is the
frozen-conductance (`f = 0`) nodal rate `offSum K_rate i + κ_rate i` (for
friction-damped conduits and `dt`-independent regulators see `twoBranchPressureStep`). -/
structure NodeStepState where
  isOutfall : Bool
  isStorage : Bool
  depth : ℝ
  crownDepth : ℝ
  fudge : ℝ
  freeStep : ℝ
  surfArea : ℝ
  conductanceRate : ℝ

/-- A non-outfall node is at or above its connecting-pipe crown when
`crownDepth > fudge` and `depth + fudge ≥ crownDepth` (`dynwave.c:920-922`).
This is the exact non-outfall set skipped by `getNodeStep` and scanned by
`getPressureStep`, and includes `STORAGE` nodes (`isStorage = true`) whose water
surface lies above pipe crown. Below-crown non-outfall nodes satisfy `¬ nd.IsSurcharged`. -/
def NodeStepState.IsSurcharged (nd : NodeStepState) : Prop :=
  nd.isOutfall = false ∧ nd.fudge < nd.crownDepth ∧ nd.crownDepth ≤ nd.depth + nd.fudge

/-- Link contribution in unpatched `getLinkStep` (`dynwave.c:866-890`):
skipped conduits (`isSurcharged = true`) leave `maxStep` unchanged. -/
def linkStepContrib (maxStep : ℝ) (lk : LinkStepState) : ℝ :=
  if lk.isSurcharged then maxStep else min maxStep lk.freeStep

/-- Node contribution in unpatched `getNodeStep` (`dynwave.c:955-975`):
outfalls and nodes at or above their crown (`depth + fudge ≥ crownDepth`) are skipped. -/
def nodeStepContrib (maxStep : ℝ) (nd : NodeStepState) : ℝ :=
  if nd.isOutfall = true ∨ nd.crownDepth ≤ nd.depth + nd.fudge then maxStep
  else min maxStep nd.freeStep

/-- Unpatched `getVariableStep` (`dynwave.c:803-847`) before the `MinRouteStep` floor. -/
def unpatchedVariableStep (maxStep : ℝ) (links : List LinkStepState)
    (nodes : List NodeStepState) : ℝ :=
  let tLinks := links.foldl (fun acc lk => min acc (linkStepContrib maxStep lk)) maxStep
  nodes.foldl (fun acc nd => min acc (nodeStepContrib maxStep nd)) tLinks

/-- Per-node 1-pass SLOT pressure-step limiter in the frozen-conductance (`f = 0`)
model: for non-outfall nodes at or above crown with positive conductance rate, clamps
`tMin` by `min α (3 / 4) * sqrt(8 * nd.surfArea / nd.conductanceRate)`. Capping `α` at `3 / 4`
matches `alpha = MIN(CourantFactor, 0.75)` in `dynwave.c` v3 (`project.c` accepts
`CourantFactor ∈ (0, 2]`), keeping `μ ≤ 16 * (3 / 4)² = 9 < 16 < 18` for finite-trial
convergence headroom. Outfalls and below-crown nodes are left untouched. -/
def pressureNodeStep (α tMin : ℝ) (nd : NodeStepState) : ℝ :=
  if nd.IsSurcharged ∧ 0 < nd.conductanceRate then
    min tMin (min α (3 / 4) * Real.sqrt (8 * nd.surfArea / nd.conductanceRate))
  else
    tMin

/-- Patched `getVariableStep` before the `MinRouteStep` floor: applies the 1-pass
`getPressureStep` scan under `SLOT` and leaves `EXTRAN` untouched. -/
def patchedVariableStep (method : SurchargeMethod) (α maxStep : ℝ)
    (links : List LinkStepState) (nodes : List NodeStepState) : ℝ :=
  let tUnpatched := unpatchedVariableStep maxStep links nodes
  match method with
  | .extran => tUnpatched
  | .slot => nodes.foldl (fun acc nd => min acc (pressureNodeStep α tUnpatched nd)) tUnpatched

/-- Patched `getVariableStep` including SWMM's `MinRouteStep` lower floor
(`dynwave.c:845`: `if ( tMin < MinRouteStep ) tMin = MinRouteStep;`). -/
def patchedVariableStepFloored (method : SurchargeMethod) (α minStep maxStep : ℝ)
    (links : List LinkStepState) (nodes : List NodeStepState) : ℝ :=
  max minStep (patchedVariableStep method α maxStep links nodes)

/-- Single-mode link-update half-step of SWMM's frozen-coefficient relaxed Picard pass
(`dwflow.c:265`), written in head units `r = (dt / 2) M⁻¹ Gᵀ q`:
  `r' = (1 - ω) * r + ω * (μ / 2) * y`. -/
def picardLinkStep (ω μ : ℝ) (r y : ℝ) : ℝ × ℝ :=
  ((1 - ω) * r + ω * (μ / 2) * y, y)

/-- Single-mode node-update half-step of SWMM's frozen-coefficient relaxed Picard pass
(`dynwave.c:709`), using the updated flow state `r'`:
  `y' = (1 - ω) * y - ω * r'`. -/
def picardNodeStep (ω : ℝ) (r y : ℝ) : ℝ × ℝ :=
  (r, (1 - ω) * y - ω * r)

/-- Full single-mode link-then-node relaxed Picard pass `(r', y') = L(r, y)`. -/
def picardPass (ω μ : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let s1 := picardLinkStep ω μ s.1 s.2
  picardNodeStep ω s1.1 s1.2

/-- Explicit 2×2 matrix representation of the linearized link-then-node relaxed
Picard pass `picardPass ω μ` acting on `![r, y]`:
  `[[1 - ω, ω μ / 2], [-ω (1 - ω), (1 - ω) - ω² μ / 2]]`. -/
def picardModeMatrix (ω μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - ω, ω * μ / 2; -(ω * (1 - ω)), (1 - ω) - ω ^ 2 * μ / 2]

/-- Complex eigenvalue predicate for the explicit 2×2 Picard mode operator
`picardModeMatrix ω μ`. -/
def IsModeEigenvalue (ω μ : ℝ) (z : ℂ) : Prop :=
  ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (picardModeMatrix ω μ).map Complex.ofReal *ᵥ v = z • v

/-- Full `n`-node frozen-coefficient linearized link-then-node relaxed Picard pass
acting on `(r, y)` where `r = (dt / 2) M⁻¹ Gᵀ q` and `L = assemble K κ`:
  `r'ᵢ = (1 - ω) rᵢ + ω (dt / 2) ((L y)ᵢ / mᵢ)`,
  `y'ᵢ = (1 - ω) yᵢ - ω r'ᵢ`. -/
def networkPicardPass {n : Type*} [Fintype n] [DecidableEq n]
    (ω dt : ℝ) (K : n → n → ℝ) (κ m : n → ℝ)
    (state : (n → ℝ) × (n → ℝ)) : (n → ℝ) × (n → ℝ) :=
  let r' : n → ℝ := fun i =>
    (1 - ω) * state.1 i + ω * (dt / 2) * ((assemble K κ *ᵥ state.2) i / m i)
  let y' : n → ℝ := fun i => (1 - ω) * state.2 i - ω * r' i
  (r', y')

/-- Characteristic polynomial `det(z I - picardModeMatrix ω μ)` of one eigenmode
`μ = dt * λ_k` of SWMM's linearized link-then-node relaxed Picard pass. -/
def passPoly (ω μ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 - ((2 * (1 - ω) - ω ^ 2 * μ / 2 : ℝ) : ℂ) * z + (((1 - ω) ^ 2 : ℝ) : ℂ)

/-- Exact spectral-radius stability threshold `μ_crit(ω) = 2 * ((2 - ω) / ω)²`
(`= 18` for SWMM's `ω = 1 / 2`). -/
def picardThreshold (ω : ℝ) : ℝ :=
  2 * ((2 - ω) / ω) ^ 2

/-- Uncoupled 1-field scalar damped nodal iteration amplification factor
`1 - ω * (1 + dt * lam)` (distinct from the coupled 2-field Gauss-Seidel pass;
included as a scalar comparison baseline with threshold `2 / ω - 1 = 3` at `ω = 1 / 2`). -/
def dampedScalarFactor (ω dt lam : ℝ) : ℝ :=
  1 - ω * (1 + dt * lam)

/-- Step-dependent friction-damped conduit conductance sum at candidate step `t`:
`∑ j, c_j * t / (1 + f_j * t)`, matching `dwflow.c:239-243` where `dq1 + dq5 = f_j * dt`. -/
def conduitConductance {k : ℕ} (c f : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin k, c j * t / (1 + f j * t)

/-- Two-branch friction- and regulator-aware nodal pressure step implemented in
remediated `dynwave.c:getPressureStep` (v3, `alpha = MIN(CourantFactor, 0.75)`):
- shrinking/holding (`budget ≤ tLast * (dCond + dReg)`): monotone linear bound
  `budget / (dCond + dReg)`, valid at every friction level `f_j ≥ 0`;
- growing (`budget > tLast * (dCond + dReg)`): quadratic root solving
  `(dCond / tLast) * t² + dReg * t = budget`, scaling only conduit `dqdh` by `t / tLast`
  and leaving `dt`-independent regulator/inlet-control `dqdh` unscaled. -/
def twoBranchPressureStep (α area tLast dCond dReg : ℝ) : ℝ :=
  let αEff := min α (3 / 4)
  let budget := 8 * αEff ^ 2 * area
  let dTotal := dCond + dReg
  if budget ≤ tLast * dTotal then
    budget / dTotal
  else
    2 * budget / (dReg + Real.sqrt (dReg ^ 2 + 4 * (dCond / tLast) * budget))

/-- Validity bundle for a single surcharged node with `k` friction-damped conduits
(`c_j, f_j ≥ 0`), `dt`-independent regulator conductance `dReg ≥ 0`, positive nodal
surface area `area`, positive previous step `tLast`, and positive `CourantFactor` `α`
(which may exceed `3 / 4` and is capped at `min α (3 / 4)`). -/
structure TwoBranchNodeValid {k : ℕ} (c f : Fin k → ℝ) (α area tLast dReg : ℝ) : Prop where
  hc : ∀ j, 0 ≤ c j
  hf : ∀ j, 0 ≤ f j
  hα_pos : 0 < α
  harea_pos : 0 < area
  htLast_pos : 0 < tLast
  hdReg_nonneg : 0 ≤ dReg
  hdTotal_pos : 0 < conduitConductance c f tLast + dReg

/-- Effective linearized edge conductance at candidate step `t`, combining
friction-damped conduit `dqdh` (`K_c i j * t / (1 + K_f i j * t)`) and
`dt`-independent relaxed regulator/inlet-control `dqdh` (`K_reg i j`; excludes
unrelaxed pumps in `dwflow.c`, which are outside this `ω = 1/2` model and have
threshold `μ = 6`). -/
def effEdgeConductance {n : Type*} (K_c K_f K_reg : n → n → ℝ) (t : ℝ) (i j : n) : ℝ :=
  K_c i j * t / (1 + K_f i j * t) + K_reg i j

/-- Effective linearized boundary conductance at candidate step `t`, combining
friction-damped outfall conduit `dqdh` and `dt`-independent boundary regulator `dqdh`. -/
def effBdryConductance {n : Type*} (κ_c κ_f κ_reg : n → ℝ) (t : ℝ) (i : n) : ℝ :=
  κ_c i * t / (1 + κ_f i * t) + κ_reg i

/-- Nodal sum of `dt`-scaled conduit `dqdh` at step `t` (`Xnode[i].sumdqdhCond`). -/
def nodeCondSum {n : Type*} [Fintype n] [DecidableEq n]
    (K_c K_f : n → n → ℝ) (κ_c κ_f : n → ℝ) (t : ℝ) (i : n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, K_c i j * t / (1 + K_f i j * t)) +
    κ_c i * t / (1 + κ_f i * t)

/-- Nodal sum of `dt`-independent relaxed regulator/culvert `dqdh` (`Xnode[i].sumdqdhReg`;
excludes unrelaxed pumps in `dwflow.c`, which are outside this `ω = 1/2` model and have
threshold `μ = 6`). -/
def nodeRegSum {n : Type*} [Fintype n] [DecidableEq n]
    (K_reg : n → n → ℝ) (κ_reg : n → ℝ) (i : n) : ℝ :=
  offSum K_reg i + κ_reg i

/-- Per-node contribution of the two-branch `getPressureStep` scan for node `i`:
clamps `tMin` by `twoBranchPressureStep` iff `i ∈ S` and `0 < dCond(tLast) + dReg`. -/
def twoBranchNodeContrib {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) (K_c K_f K_reg : n → n → ℝ) (κ_c κ_f κ_reg m : n → ℝ)
    (α tLast tMin : ℝ) (i : n) : ℝ :=
  let dCond := nodeCondSum K_c K_f κ_c κ_f tLast i
  let dReg := nodeRegSum K_reg κ_reg i
  if i ∈ S ∧ 0 < dCond + dReg then
    min tMin (twoBranchPressureStep α (m i) tLast dCond dReg)
  else
    tMin

/-- Network-wide two-branch variable-step scan matching `dynwave.c:getVariableStep`
calling `getPressureStep` over all nodes in `nodeList` under `SLOT`, taking the
minimum of `tUnpatched` and every surcharged node's two-branch limit. -/
def twoBranchNetworkStep {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) (K_c K_f K_reg : n → n → ℝ) (κ_c κ_f κ_reg m : n → ℝ)
    (α tLast tUnpatched : ℝ) (nodeList : List n) : ℝ :=
  nodeList.foldl
    (fun acc i => min acc (twoBranchNodeContrib S K_c K_f K_reg κ_c κ_f κ_reg m α tLast tUnpatched i))
    tUnpatched

/-- Validity bundle for a friction- and regulator-aware SLOT network over node index set `n`
with designated at-or-above-crown subset `S : Finset n` covered by `nodeList`. -/
structure TwoBranchNetworkValid {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) (K_c K_f K_reg : n → n → ℝ) (κ_c κ_f κ_reg m : n → ℝ)
    (α tLast tUnpatched : ℝ) (nodeList : List n) : Prop where
  hKc : EdgeData K_c
  hKf : EdgeData K_f
  hKreg : EdgeData K_reg
  hκc : ∀ i, 0 ≤ κ_c i
  hκf : ∀ i, 0 ≤ κ_f i
  hκreg : ∀ i, 0 ≤ κ_reg i
  hm : ∀ i, 0 < m i
  hα_pos : 0 < α
  htLast_pos : 0 < tLast
  htUnp_nn : 0 ≤ tUnpatched
  hcover : ∀ i ∈ S, i ∈ nodeList

/-- Frozen-conductance (`f = 0`) coupled SLOT network bundle over node index set `n`
with designated at-or-above-crown subset `S : Finset n`. Nodes in `S` are covered by
surcharged entries in `nodes` (which may include storage nodes above pipe crown);
unsurcharged nodes `i ∉ S` are unconstrained by `getPressureStep`. Safety factor
`α > 0` is capped internally at `min α (3 / 4)` (`CourantFactor ∈ (0, 2]`). -/
structure SurchargedNetworkValid {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n)
    (K_rate : n → n → ℝ) (κ_rate m : n → ℝ)
    (α maxStep : ℝ) (links : List LinkStepState) (nodes : List NodeStepState) : Prop where
  hK : EdgeData K_rate
  hκ : ∀ i, 0 ≤ κ_rate i
  hm : ∀ i, 0 < m i
  hα_pos : 0 < α
  hmax_pos : 0 < maxStep
  hlinks_nonneg : ∀ lk ∈ links, 0 ≤ lk.freeStep
  hnodes_nonneg : ∀ nd ∈ nodes, 0 ≤ nd.freeStep ∧ 0 ≤ nd.surfArea ∧ 0 ≤ nd.conductanceRate
  hcover : ∀ i ∈ S, ∃ nd ∈ nodes,
    nd.IsSurcharged ∧ nd.surfArea = m i ∧ nd.conductanceRate = offSum K_rate i + κ_rate i

end FloodLeanSwmm.SwmmSlotVarstep
