module

public import Mathlib.Tactic

/-!
# Spec `InterfaceFluxConservation` (2D subdomain partition, skew-symmetric interface flux)

Formal specification of discrete finite-volume mass bookkeeping on a mesh whose cells `n`
are partitioned into subdomains `σ` by a labelling `part : n → σ`:

1. Each ordered cell pair `(i, j)` carries a face flux `q i j` (volume per unit time leaving
   cell `i` towards cell `j`); a conservative face / interface exchange is skew-symmetric,
   `q i j = -q j i` (in particular `q i i = 0`).
2. A single explicit (or the converged result of a semi-implicit) volume update is
   `V' i = V i + dt * (b i - ∑ j, q i j)` with external boundary forcing `b`
   (inflow hydrographs, rainfall, outfall boundaries).
3. The subdomain-to-subdomain interface flux is
   `interfaceFlux part q s t = ∑ i ∈ cells s, ∑ j ∈ cells t, q i j`.

The frozen theorems state that skew-symmetry makes total volume change equal external forcing
exactly (zero mass created or destroyed on any interior face, including subdomain interfaces),
that each subdomain balance closes using only its own forcing and its interface fluxes, and
that a non-skew (mismatched one-sided) interface hand-off can destroy mass (losing the
conservation guarantee; skew-symmetry is necessary for pairwise face cancellation, though
aggregate global mass can still balance on three or more cells when face mismatches cancel).

Definitions only. Trusted statement surface; provers never edit this file.

Literature context (public): domain-decomposition flood modeling — Yu (2010, DOI
10.1016/j.envsoft.2010.03.003, parallel 2D flood inundation model with domain decomposition)
and Hariri, Weill, Gustedt, & Charpentier (2022, DOI 10.2166/hydro.2022.078, balanced
watershed decomposition for HEC-RAS rain-on-grid simulations combining 2D subunit meshes with
1D channels and passing outflow from upstream to downstream units).

## Abstraction & Placeholder Ledger — `InterfaceFluxConservation`

| Item | Kind | Source pointer | `L1` model probe | `L2` compiled-engine status |
| :--- | :--- | :--- | :--- | :--- |
| Face flux `q i j` (exact real face flux; no numerical flux function, no wet/dry face limiter modelled) | abstract-input | Generic finite-volume face-flux assembly of a 2D shallow-water / diffusive-wave model (analytical L1 model; no engine source pinned) | `probe_if_skew_conservation_exact` | Pending |
| Skew-symmetry `q i j = -q j i` across a subdomain interface (requires both subdomains to use one shared interface flux value per face per step) | abstract-input | Subdomain interface exchange step (analytical L1 model) | `probe_if_nonskew_interface_mass_creation` | Pending |
| Time-step `dt` and lagged/asynchronous subdomain time-stepping (different `dt` per subdomain is NOT modelled) | skipped-branch | Local time-stepping / sub-cycling across interfaces (analytical L1 model) | `probe_if_async_dt_interface_defect` | Pending |
| Negative-depth / dry-cell clamping after the update (`V' i < 0 → 0`) | skipped-branch | Wet/dry positivity guard (analytical L1 model) | `probe_if_dry_clamp_mass_defect` | Pending |
| External forcing `b` (boundary hydrographs, rainfall, outfalls) | abstract-input | Boundary-condition assembly (analytical L1 model) | `probe_if_skew_conservation_exact` | Pending |
-/

@[expose] public section

noncomputable section

open Finset

namespace FloodLeanSubdomainInterface.InterfaceFluxConservation

/-- Cells belonging to subdomain `s` under the partition labelling `part`. -/
def cellsOf {n σ : Type*} [Fintype n] [DecidableEq σ] (part : n → σ) (s : σ) : Finset n :=
  Finset.univ.filter (fun i => part i = s)

/-- Net face outflow of cell `i`: `∑ j, q i j`. -/
def netOutflow {n : Type*} [Fintype n] (q : n → n → ℝ) (i : n) : ℝ :=
  ∑ j, q i j

/-- One finite-volume volume update `V' i = V i + dt * (b i - ∑ j, q i j)`. -/
def stepVolume {n : Type*} [Fintype n] (V b : n → ℝ) (q : n → n → ℝ) (dt : ℝ) : n → ℝ :=
  fun i => V i + dt * (b i - netOutflow q i)

/-- Total stored volume `∑ i, V i`. -/
def totalVolume {n : Type*} [Fintype n] (V : n → ℝ) : ℝ :=
  ∑ i, V i

/-- Stored volume of subdomain `s`. -/
def subdomainVolume {n σ : Type*} [Fintype n] [DecidableEq σ] (part : n → σ) (V : n → ℝ)
    (s : σ) : ℝ :=
  ∑ i ∈ cellsOf part s, V i

/-- External forcing applied to subdomain `s`. -/
def subdomainForcing {n σ : Type*} [Fintype n] [DecidableEq σ] (part : n → σ) (b : n → ℝ)
    (s : σ) : ℝ :=
  ∑ i ∈ cellsOf part s, b i

/-- Interface flux from subdomain `s` to subdomain `t`:
`∑ i ∈ cells s, ∑ j ∈ cells t, q i j`. -/
def interfaceFlux {n σ : Type*} [Fintype n] [DecidableEq σ] (part : n → σ)
    (q : n → n → ℝ) (s t : σ) : ℝ :=
  ∑ i ∈ cellsOf part s, ∑ j ∈ cellsOf part t, q i j

/-- Validity bundle: conservative (skew-symmetric) face and interface exchange,
`q i j = -q j i` for every ordered cell pair, with a non-negative time step. -/
structure SkewInterfaceExchange {n : Type*} (q : n → n → ℝ) (dt : ℝ) : Prop where
  hSkew : ∀ i j, q i j = -q j i
  hDtNonneg : 0 ≤ dt

end FloodLeanSubdomainInterface.InterfaceFluxConservation
