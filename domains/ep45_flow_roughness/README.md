# FloodLean Domain: `domains/ep45_flow_roughness` (`FloodLeanEp45FlowRoughness`)

Standalone Lean `v4.36.0` package and paired Python model-level (`L1` algebraic/numerical) probe
suite for the flow-adjusted roughness (`n`-factor) and depth-varying roughness questions raised in
Kleinschmidt Group's *Full Momentum* Episode 45 ("Hidden RAS Feature! Flow Adjusted N Factor",
Chris Goodell and Ben Cary). Isolated with its own `lakefile.toml`, `lake-manifest.json` (pinned
identically to `domains/faer_direct_accel`), `comparator.json`, `spec/headline.txt`, and
`spec/SHA256SUMS.txt`.
Stage 0 candidate: `FM-03` (Track 2).

> **Toolchain & Epistemic Status (`HYPOTHESIS`, locally kernel-checked, non-attesting):**
> On the authoring Windows host the pinned toolchain (`leanprover/lean4:v4.36.0`, Mathlib
> `v4.36.0` cache) was installed in an isolated directory and the following gate steps were run
> locally: `lake build --wfail FloodLeanEp45FlowRoughness Solution` (0 errors, 0 warnings),
> `lake build Challenge` (only the expected `sorry` stubs), `gate/AxiomAudit.lean`
> (149 declarations, 10 headline triples, 0 failures; only `propext`, `Classical.choice`,
> `Quot.sound`), `leanchecker` kernel replay of all 6 library modules, and a local stand-in for
> `lake comparator` (29/29 frozen statements structurally identical between `Challenge` and
> `Solution`, standard axioms only; a mutated-statement negative control is detected). All 11
> Python model-level (`L1` algebraic/numerical) probes pass; **compiled-engine `L2` differential
> verification against HEC-RAS remains pending**. **The claim status stays `HYPOTHESIS` until Tier A
> Linux `bubblewrap --paranoid` + `lake comparator` + SLSA attestation succeeds in CI**, which is
> required before attaching the `KERNEL-VERIFIED (EXACT ARITHMETIC)` label.

**Author & Attribution:** William M. Katzenmeyer, P.E., C.F.M., CLB Engineering Corporation (ORCID: [`0009-0009-3288-8204`](https://orcid.org/0009-0009-3288-8204)).
**Dual Licensing:** Lean specifications, proofs, witnesses, and Python probes are **MIT** (`LICENSE`); this documentation is **CC-BY-4.0** (`LICENSE-DOCS`).
**Public sources:** Episode page `https://www.kleinschmidtgroup.com/full-momentum/full-momentum-episode-45-hidden-ras-feature-flow-adjusted-n-factor/`; video `https://www.youtube.com/watch?v=DQQio5ruE4Y` (`[33:36]-[36:24]` roughness-factor demo table, `[44:44]-[47:24]` depth-roughness debate); USACE HEC-RAS 2D User's Manual (`https://www.hec.usace.army.mil/confluence/rasdocs/r2dum/latest/development-of-a-2d-or-combined-1d-2d-model/flow-roughness-factor-curves-in-calibration-regions`) documenting the `n₀ ≤ 0.09 s/m^(1/3)` applicability guard and polygon outflow lookup.

---

## Frozen Theorem Suites (29 Theorems, 7 Hypothesis Bundles, 7 Witnesses)

| Module | Theorems | `L1` Exact Arithmetic | Model Probes (`L1` Scalar) | `L2` Compiled-Engine Differential | `L3` Trace Replay | `L4` Float Bounds |
| :--- | :---: | :--- | :--- | :--- | :---: | :---: |
| **`FlowRoughnessElasticity`** (Theorem Family 1 + Episode 45 `C4` counterexample) | **19** | Compiled locally (`HYPOTHESIS`) | **PASS** (8/8 model probes) | Pending (no HEC-RAS differential run yet) | Not yet attempted | Not yet attempted |
| **`DepthRoughnessDichotomy`** (Theorem Family 2, Goodell-vs-Cary) | **10** | Compiled locally (`HYPOTHESIS`) | **PASS** (3/3 model probes) | Pending (no HEC-RAS differential run yet) | Not yet attempted | Not yet attempted |

### Theorem Family 1 — Flow-Roughness Elasticity Criterion (`FlowRoughnessElasticity`)

With `G(Q) := Q · f(Q)` (the steady Manning balance `Q f(Q) = K₀(h) √S_f`) and elasticity
`ε_{f,Q} = Q f'(Q) / f(Q)`:

| ID | Theorem | Statement |
| :--- | :--- | :--- |
| FR.1 | `balanceMap_hasDerivAt` | `HasDerivAt f f' Q`, `f Q > 0` ⟹ `G'(Q) = f(Q) (1 + ε)` |
| FR.2 | `balanceMap_deriv_pos_iff` | `f Q > 0` ⟹ (`f(Q)(1 + ε) > 0 ↔ ε > -1`) |
| FR.3 | `balanceMap_deriv_pos_iff_elasticity` | `G'(Q) > 0 ↔ ε_{f,Q} > -1` |
| FR.4 | `balanceMap_strictMonoOn_of_elasticity` | `ε > -1` on `[a, b]` ⟹ `G` strictly increasing on `[a, b]` |
| FR.5a | `affineSeg_hasDerivAt` | an affine table segment has derivative `s` |
| FR.5b | `affineSeg_balance_sub` | `G(Q₂) - G(Q₁) = (Q₂ - Q₁)(fᵢ - s Qᵢ + s (Q₁ + Q₂))` (exact) |
| FR.6 | `affineSeg_strictMonoOn_iff` | `s < 0`, `Qᵢ < Qⱼ`: `G` strictly increasing on `[Qᵢ, Qⱼ]` **iff** `fᵢ - s Qᵢ + 2 s Qⱼ ≥ 0` |
| FR.6b | `affineSeg_criterion_iff_elasticity` | that criterion **iff** `ε(Qⱼ⁻) ≥ -1` |
| FR.7 | `laggedFlowMap_hasDerivAt` | lagged update `Q_{k+1} = C / f(Q_k)` has multiplier `-ε_{f,Q}` at a fixed point |
| C4.1 | `ep45Factor_knots` | `f(0) = 4`, `f(1) = 1`, `f(2) = 1/2` |
| C4.2 | `ep45Factor_pos` | `f > 0` on `[0, 2]` |
| C4.3 | `ep45Factor_eq_affineSeg` | the table is the segments `4 - 3Q` and `1 - (Q - 1)/2` |
| C4.4 | `ep45_three_discharges` | **`G(1/3) = G(1) = G(2) = 1`** (three discharges, one balance) |
| C4.5 | `ep45_balance_peak` | `G(2/3) = 4/3` |
| C4.6 | `ep45_balance_not_injOn` | `G` is **not injective** on `[0, 2]` |
| C4.7 | `ep45_balance_not_monotoneOn` | `G` is **not monotone** on `[0, 2]` |
| C4.8 | `ep45_segments_not_strictMonoOn` | both segments fail FR.6 (criteria `-2` and `-1/2`) |
| C4.9 | `ep45_elasticity_lt_neg_one` | at `Q = 9/10`: `f' = -3`, `ε = -27/13 < -1`, `G'(9/10) = -7/5 < 0` |
| C4.10 | `ep45_lagged_runaway_at_two` | at `Q* = 2` (`C = 1`), the affine-extension `ep45Factor` has two-sided lagged multiplier `+2` (a clamped table has left slope `+2` and right slope `0`) |

### Theorem Family 2 — Depth-Roughness Goodell-vs-Cary Dichotomy (`DepthRoughnessDichotomy`)

| ID | Theorem | Statement |
| :--- | :--- | :--- |
| DR.1a | `conveyance_strictMonoOn_of_monotone_radius` | `A` positive strictly increasing, `R` positive **non-decreasing**, `n` positive non-increasing ⟹ `K = A R^(2/3) / n` strictly increasing |
| DR.1 | `implicit_conveyance_strictMonoOn` | (a) as stated in Episode 45 terms: `A`, `R` positive strictly increasing, `n` positive non-increasing ⟹ `K` **unconditionally** strictly increasing |
| DR.2 | `powerLawRoughness_pos_antitoneOn` | `n₀ h^ε` with `n₀ > 0`, `ε ≤ 0` is positive and non-increasing on `h > 0` |
| DR.3 | `laggedDepthMap_hasDerivAt` | `Φ(h) = α (n₀ h^ε)^(1/β)` has `Φ'(h) = (ε/β) Φ(h) / h` |
| DR.4 | `laggedDepth_multiplier_at_fixedPoint` | (b) at a fixed point `Φ(h*) = h*`: **`Φ'(h*) = ε/β`** |
| DR.5 | `laggedDepth_flip_iff` | `β > 0`: `ε/β < -1 ↔ ε < -β` |
| DR.6 | `laggedDepth_abs_multiplier_gt_one` | `ε < -β` ⟹ `|Φ'(h*)| > 1` |
| DR.7 | `manning_wide_channel_flip_iff` | `β = 5/3`: flip iff `ε < -5/3` |
| DR.8 | `linearized_flip_divergence` | `λ < -1`, `e₀ ≠ 0`: `e_{k+1} e_k < 0` and `|e_k| < |e_{k+1}|` (period-2 flip divergence) |
| DR.9 | `goodell_cary_dichotomy` | for `n = n₀ h^ε`, `ε ≤ 0`: implicit `K` strictly increasing **and** lagged multiplier `ε/β < -1` whenever `ε < -β` |

### Findings surfaced by formalization (read before citing)

1. **Sign of the lagged depth multiplier.** The Track D2 brief wrote `Φ'(h*) = -ε/β`. With
   `n(h) = n₀ h^ε` and `Φ(h) = α n(h)^(1/β)`, the proved multiplier is **`Φ'(h*) = +ε/β`**
   (DR.4), which is negative for physical decreasing roughness (`ε < 0`); that negativity is
   exactly what makes the instability a *period-2 flip* (DR.8) rather than monotone runaway. For
   `β > 0` and physical non-increasing roughness `ε ≤ 0`, the magnitude threshold
   `|Φ'(h*)| = |ε/β| > 1 ⟺ ε < -β` holds (`ε < -β → |ε/β| > 1` is DR.6; general real `ε` also
   has the `ε > β` branch). The `-ε` multiplier belongs to the lagged *flow*-roughness update
   `Q_{k+1} = C / f(Q_k)` (FR.7, mining doc §1.2 B.1).
2. **Boundary of the piecewise-linear criterion.** The Stage 0 mining note stated the segment
   criterion with a strict `> 0`. FR.6 proves the sharp form `≥ 0`: at equality `G'` vanishes
   only at the right knot and `G` is still strictly increasing (checked exactly by
   `probe_affine_segment_criterion_sweep`), so `> 0` is sufficient but not necessary.
3. **The monotone-radius hypothesis is load-bearing.** DR.1 needs `R` non-decreasing; at a
   compound-channel bank-full break `R` drops and `K` can fall (`8.012 → 3.723` for a 1-to-10
   width break, `probe_c4_overbank_radius_drop`). The theorem does not prove too much.
4. **What the Episode 45 flume did not show.** The fold `G(1/3) = G(1) = G(2)` is a property of the
   balance map. The half-width calibration region in the episode's flume, the inflow-prescribed
   upstream boundary, and HEC-RAS's regional-outflow lookup are not modelled, so this package
   does not claim the native solver misbehaved on that run (see `first_unjustified_step`).

### Package Layout

- `FloodLeanEp45FlowRoughness/Spec/` — Frozen trusted definitions with FloodLean v2.2 **Abstraction & Placeholder Ledgers** (`FlowRoughnessElasticity.lean`, `DepthRoughnessDichotomy.lean`).
- `Challenge/` & `Challenge.lean` — Frozen theorem statements checked by `lake comparator`.
- `FloodLeanEp45FlowRoughness/Proof/` — Zero-`sorry` Lean `v4.36.0` proofs (`ite_eq_left`/`ite_eq_right`, no deprecated `if_pos`/`if_neg`, `autoImplicit = false`) with proof-plan headers and explicit `first_unjustified_step` annotations.
- `FloodLeanEp45FlowRoughness/Witness/` — Concrete non-vacuity witnesses (Episode 45 table at `Q = 9/10` and `Q* = 2`, control segment `2 - Q/2` on `[0, 1]`, normalized wide-channel witness `A = R = h` with `n = h^(-2)`, lagged fixed point `h* = 1` with multiplier `-6/5`, linear flip `λ = -6/5`) audited by `gate/AxiomAudit.lean`.
- `probes/probe_ep45_roughness.py` — Standalone Python model-level (`L1` algebraic/numerical, standard library only: `fractions`, `math`, `struct`) magnitude, floating-point rounding, and boundary falsifier probes (compiled-engine `L2` differential verification remains pending).
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt` — Frozen verification manifest (LF-normalized hashes, including `lean-toolchain` and `lake-manifest.json`).

---

## Abstraction & Placeholder Ledger Summary (FloodLean v2.2 §1 Rule 8)

> All probes below are standalone Python **model-level (`L1` scalar)** checks; compiled-engine `L2` differential verification against HEC-RAS remains pending.

| Module | Placeholder / Omitted Mechanism | Kind | Paired Model Probe | Observed Model-Probe Outcome (`L1` Scalar; Engine `L2` Pending) |
| :--- | :--- | :--- | :--- | :--- |
| `FlowRoughnessElasticity` | Native 2D applicability guard: base Manning's `n > 0.09 s/m^(1/3)` is not scaled (`n₀ · f(Q)` applies only where `n₀ ≤ 0.09`) | `skipped-branch` | `probe_native_n0_applicability_guard_model` | Threshold pair around `0.09` at `Q = 0.5` (`f = 2.5`): `n₀ = 0.089` scales to `0.2225`, `n₀ = 0.091` remains unscaled `0.0910` (factor `1.0`); native compiled-engine `L2` evidence pending |
| `FlowRoughnessElasticity` | Differentiable `f` (product rule identity) | `abstract-input` | `probe_elasticity_identity_finite_difference` | 500 random `f = a + b e^(-cQ)`: max relative `|FD - f(1 + ε)| = 4.71e-10` |
| `FlowRoughnessElasticity` | Episode 45 table as `ep45Factor` on `[0, 2]` (affine continuation `3/2 - Q/2` beyond `Q = 2`; clamping not modelled in `ep45Factor`) | `abstract-input` | `probe_ep45_table_exact_sweep` | Exact: `G(1/3) = G(1) = G(2) = 1` (complete root set via factored polynomials `-(3Q - 1)(Q - 1)` on `[0, 1]` and `-(Q - 1)(Q - 2)/2` on `[1, 2]`), `G(2/3) = 4/3`, criteria `(-2, -1/2)`, `ε(0.9) = -27/13`, `G'(0.9) = -7/5`; Lean definition equals table interpolation on `[0, 2]` |
| `FlowRoughnessElasticity` | Interior knot kink (`Q = 1`), clamped endpoint (`Q = 2`), and unprobed native lag/update rule | `skipped-branch` | `probe_lagged_flow_fixed_point_runaway` | `C = 1`: `Q* = 1/3` converges (multiplier `1/3`); at `Q* = 2`, affine-extension `C4.10` has two-sided slopes `(+2, +2)` whereas clamped toy table has one-sided slopes `(+2, 0)` (perturbation below `2` doubles per step; overshoot clamps straight back to `2.0`); knot `Q* = 1` one-sided multipliers `(3, 0.5)` |
| `FlowRoughnessElasticity` | Regional polygon outflow surrogate `Q_out = Σ max(0, Q_e · n̂_e)` replaced by scalar `Q` (Control `C5`; exact native aggregation rule unextracted) | `skipped-branch` | `probe_c5_perimeter_outflow_kink` | One reversing perimeter face: `dQ_out/dt` jumps `-0.1 → 0.4`; `d f(Q_out)/dt` flips sign `0.05 → -0.2` |
| `FlowRoughnessElasticity` | `0 < f Q` guard (Control `C3`) | `startup-override` | `probe_c3_zero_factor_guard` | Lean's `x / 0 = 0` would give `ε = 0 > -1` for a zero factor; the bundle requires `0 < f Q` |
| `FlowRoughnessElasticity` | Exact reals vs `f32` (Control `C6`) | `abstract-input` | `probe_c6_f32_fold_detection` | `f32` (grid step `1e-7`) keeps `G(1) = G(2) = 1` exactly; maximal-value spans have width `3.634e-4` (`1,569` maximizers in `1,051` runs across `3,635` samples with gaps at `2/3`, not a contiguous plateau) and `6.904e-4` (`6,905` maximizers in `1` run at `3/2`), matching the `2 √(ulp / curvature)` scale |
| `FlowRoughnessElasticity` | (criterion boundary, not an abstraction) | — | `probe_affine_segment_criterion_sweep` | `289/400` admissible exact segments (`111` skipped with `f(Q_j) ≤ 0`), `0` mismatches with FR.6; equality case strictly increasing |
| `DepthRoughnessDichotomy` | Exact `A`, `R`, `n`; `f32` tables | `abstract-input` | `probe_implicit_conveyance_monotone` | Rectangular `B = 10`, `h ∈ [0.01, 10.49]`, `n = 0.06 h^ε`, `ε ∈ {0, -1, -2, -5}`: min `K(h_{i+1}) / K(h_i)` from `1.0122` to `1.0638`; `f32` also strictly increasing |
| `DepthRoughnessDichotomy` | Monotone `R` (Control `C4`) | `skipped-branch` | `probe_c4_overbank_radius_drop` | Bank-full break: `R 0.3333 → 0.0915`, `K 8.012 → 3.723` (FLAGGED, hypothesis is load-bearing) |
| `DepthRoughnessDichotomy` | Wide-channel normal depth; power-law `n` on `h > 0`; linearized multiplier only (Controls `C2`, `C8`) | `abstract-input` / `startup-override` / `skipped-branch` | `probe_lagged_depth_flip` | `β = 5/3`: `ε = -1` converges alternating (multiplier `-0.6`); `ε = -5/3` exact period-2 orbit (multiplier `-1`); `ε = -2` diverges alternating (multiplier `-1.2`, deviation `47` after 24 steps); first step from `h₀ = 2` moves `|Δh| = 1.565` |

---

## What Lean Does NOT Prove (`domains/ep45_flow_roughness`)

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| **Native 2D applicability guard (`n₀ ≤ 0.09 s/m^(1/3)`)** | No | `n₀ · f(Q)` models only faces where HEC-RAS applies the factor; model threshold pair is in `probe_native_n0_applicability_guard_model` and native `L2` measurement is pending. |
| **HEC-RAS's internal update rule for the 2D Flow Roughness Factor** (previous-step lag, Picard outer iteration, or implicit) | No | FR.7 analyses a lagged scalar update only (and C4.10 uses the affine continuation beyond `Q = 2`); a compiled-engine `L2` HEC-RAS 7.0.2 differential flume probe with deck, policy, and receipt is pending. |
| **Regional polygon outflow `Q_out` and reversing-flow faces** (Control `C5`) | No | Modelled by a scalar `Q` using positive-perimeter-flux surrogate `Σ max(0, Q_e · n̂_e)` without native extraction; kink is exhibited in `probe_c5_perimeter_outflow_kink`. |
| **The full 2D diffusion-wave / SWE solve with depth-varying `n`** | No | DR.3–DR.8 linearize one wide-channel normal-depth relation; DR.1 is a property of the face table, not of a Newton solve's convergence radius. |
| **Single-step magnitude bounds** (Control `C8`) | No | Signs and multipliers only; first-step magnitudes appear in `probe_lagged_depth_flip`. |
| **IEEE-754 `f32` table interpolation** (Control `C6`) | No | `probe_c6_f32_fold_detection`, `probe_implicit_conveyance_monotone` (standalone Python model checks, not compiled-engine `L2`). |
| **Physical validation, regulatory acceptance, or PE seal** | No | Mathematical-model (`L1`) and standalone scalar-probe evidence only; compiled-engine `L2` code verification (ASME V&V 20-2009 (R2021) / NASA-STD-7009B) is pending. |

### Companion Track 1 hardening (`FM-01` / `FM-02`)

`ras-commander-fast-unsteady` previously skipped the two `T`/`F` switches under
`Flow and Seasonal Roughness Flag (plan)` in the `.b##` boundary sidecar. A companion fail-closed
patch (branch `fix/refuse-flow-and-seasonal-roughness-flags`) parses them and refuses
`plan.flow_roughness_factors` / `plan.seasonal_roughness_factors`, and guards the dry-mesh
`Calibration Regions/Flow Roughness Factor = 1.0` output. That patch is independent of this
package and establishes rejection behavior only (not compiled-engine `L2` execution of the feature):
the theorems here explain *why* an un-modelled flow-roughness table must not be silently read as
`1.0`.

---

## Verification Commands

```bash
# Standalone Python model-level (L1 scalar) probes (zero bytecode pollution, standard library only):
python -I -B domains/ep45_flow_roughness/probes/probe_ep45_roughness.py

# Public Tier A (GitHub Actions Linux + bubblewrap --paranoid + SLSA Build Provenance):
# Run `.github/workflows/verify-domain.yml` with domain=ep45_flow_roughness

# Local Linux native bubblewrap / Docker (requires Lean v4.36.0 environment):
GATE_PARANOID=1 bash gate/gate.sh --domain domains/ep45_flow_roughness
bash gate/runners/local_bwrap.sh --domain domains/ep45_flow_roughness
```
