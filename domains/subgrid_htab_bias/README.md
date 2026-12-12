# FloodLean Domain: `domains/subgrid_htab_bias` (`FloodLeanSubgridHtabBias`)

Standalone Lean `v4.36.0` package on **subgrid bathymetry storage, volume–elevation table (HTAB)
interpolation bias, and Manning face-conveyance splitting**, with paired Python model-level probes.

> **Epistemic status: `HYPOTHESIS`.** The proofs compile and were replayed **locally on one Windows
> host only**. Tier-A Linux CI (`bubblewrap --paranoid`, `lake comparator`, external checkers, SLSA
> attestation) **has not run**, and no independent blind back-translation of `Spec/` + `Challenge/`
> has been done. Do not attach a kernel-verified label to anything in this package.
>
> **The `Spec/` freeze is provisional.** `spec/SHA256SUMS.txt` pins the statement surface for review.
> Three ledger items still lack a compiled-engine (`L2`) probe (wet/dry and tiny-area guards,
> face-table filters, above-table face extrapolation) and remain open freeze blockers.

**Author:** William M. Katzenmeyer, P.E., C.F.M., CLB Engineering Corporation (ORCID:
[`0009-0009-3288-8204`](https://orcid.org/0009-0009-3288-8204)).
**Licensing:** Lean sources and Python probes are **MIT** (`LICENSE`); this documentation is
**CC-BY-4.0** (`LICENSE-DOCS`).

**Public references:** V. Casulli (2009), *A high-resolution wetting and drying algorithm for
free-surface hydrodynamics*, Int. J. Numer. Meth. Fluids 60(4), 391–408,
[`10.1002/fld.1896`](https://doi.org/10.1002/fld.1896) (subgrid bathymetry); Volp et al. (2013),
[`10.1002/wrcr.20324`](https://doi.org/10.1002/wrcr.20324) (subgrid face conveyance and roughness).
Subgrid volume convexity and additivity are classical and are **not** claimed as new here. The
conveyance inequalities are likely classical in compound-channel practice; novelty has not been
literature-checked and is not claimed.

---

## Theorem suite (18 frozen statements in `comparator.json`)

`V(z) = ∫ max 0 (z - b) dμ` is cell storage; `V̂ = tabV T sa` is the table lookup (`0` at or below
the first knot, linear between knots, slope `sa` above the last knot).

| ID | Lean name | `L1` exact-arithmetic statement (summary; `HYPOTHESIS` pending Tier-A CI) |
| :--- | :--- | :--- |
| T1a | `storage_convexOn` | Finite `μ`, measurable bounded bed: `V` is convex. |
| T1b | `storage_mono_lipschitz` | `z₁ ≤ z₂` ⟹ `0 ≤ V z₂ - V z₁ ≤ μ(univ) (z₂ - z₁)`. |
| T1c | `storage_eq_zero_of_ae_le` | `z ≤ b` a.e. ⟹ `V z = 0`. |
| T2 | `storage_additive_equal_wse` | Additivity over a finite measurable partition at equal `z`. |
| T3 | `chord_dominates` | `V` convex, knots on `V`, `V(z_first) = 0` ⟹ `V ≤ V̂` on `[z_first, z_last]`, for **any** retained knot subset. |
| T4 | `filter_bias_le_tau_area` | T3 hypotheses plus `0 ≤ τ`, `0 ≤ sa`, chord slopes `≤ sa`, **`RuleE`** ⟹ `0 ≤ V̂ - V ≤ τ · sa`. |
| T5 | `chord_error_le_quarter` | `V` convex on `[a, b]`, secants in `[m_lo, m_hi]` ⟹ `0 ≤ chord - V ≤ (b - a)(m_hi - m_lo)/4` (attained). |
| T6 | `f32_perturbation_bound` | Equal-length increasing tables, knot errors `≤ δz, δV`, first values `0`, `\|slope\| ≤ M` ⟹ `\|V̂' - V̂\| ≤ δV + M δz` on the common range (attained). |
| T7 | `gradz_lipschitz_bound` | `\|V(z̄) - ∫ (z - b)⁺ dμ\| ≤ ∫ \|z - z̄\| dμ` (three integrability hypotheses). |
| T7ʷ | `gradz_not_signed` | Two-pixel instances give `+1/2` and `-1/2`: `∇z` has no sign. |
| T8 | `storage_error_budget` | `E = I + F + Q + G`; per-term bounds ⟹ two-sided interval for `E`. |
| T8-w | `storage_error_budget_wired` | The same on concrete `storage`/`tabV` objects, discharged by T4, T6, T7. |
| T8-s | `storage_error_not_signed` | Two instances meeting every wired hypothesis have `E = +1/2` and `E = -1/2`. |
| T9 | `conveyance_subadditive` | `K(A₁+A₂, P₁+P₂) ≤ K(A₁,P₁) + K(A₂,P₂)`, `K = A^(5/3)/P^(2/3)`. |
| T9-F | `conveyance_subadditive_finset` | Finite family with dry sub-faces (`P = 0 → A = 0`). |
| T9-HE | `conveyance_subadditive_HE` | Holds with Horton–Einstein composite roughness (Hölder, `p = 5/3`, `q = 5/2`). |
| T9-lin | `conveyance_not_subadditive_linear_nP` | **Fails** for linear perimeter-weighted `n_P`: coarse `K = 605` exceeds the sum. |
| T9-int | `conveyance_not_subadditive_interior_perimeter` | **Fails** when the coarse perimeter is less than `P₁ + P₂`. |

`spec/headline.txt` lists 13 theorem / hypothesis-bundle / witness triples.

### Negative controls (in `Witness/`, not frozen)

Earlier drafts of T3–T6 omitted hypotheses and are **false**; each has a machine-checked
counterexample: `v1_chord_dominates_false` (`V ≡ 1`), `v1_filter_bound_false` (bias `10⁴ × τ·sa`),
`v1_chord_error_false` (non-convex `V`), `v1_perturbation_bound_false` (more than `10³ ×` the bound).

### Limits of specific statements (read before citing)

1. **T9 equality cases are not characterised.** Only the inequality is proved, plus one equality
   instance at equal hydraulic radius. No "equality iff" statement is claimed for T9 or T9-HE.
2. **T9 and T9-F are corollaries of T9-HE** (`n ≡ 1`), not a separate Jensen proof.
3. **T8 is conditional.** In `storage_error_budget` every term bound, including `0 ≤ F ≤ τ · sa`, is a
   hypothesis. The wired form bounds only the *merged* term `I + F = V̂_τ - V` through `RuleE` against
   exact `V`; it does not prove the sign of the filter term `F` alone and does not use T5.
4. **`RuleE` is assumed.** A knot-level discharge (`ruleE_of_knotcheck`) is not formalized.
5. **T6 does not use `Ṽ_0 = 0`**; it stays in the bundle for fidelity to stored tables. The bundle
   also asks for `T' ≠ []`, which `Forall₂` already implies.
6. **Hypotheses are packaged in structures** (`*Valid`) so that `gate/AxiomAudit.lean` can check
   non-vacuity; reviewers should read the structure fields as part of each statement.

---

## Abstraction & Placeholder Ledger summary

Full tables are in the `Spec/*.lean` headers. All probes are standalone **model-level** Python;
compiled-engine `L2` verification is pending for every row.

| Abstraction or omission | Kind | Probe | Open? |
| :--- | :--- | :--- | :---: |
| Terrain measure `(Ω, μ, b)`: raster sampling of the preprocessor | abstract-input | `probe_storage_pixel_additivity` | `L2` pending |
| Knot placement before filtering | abstract-input | `probe_chord_dominance_sweep` | `L2` pending |
| Tolerance-filter rule (`RuleE`), `τ`, `sa` | abstract-input | `probe_filter_bound_decimation` | `L2` pending |
| `float32` storage as free `δz`, `δV`; knot collapse excluded by hypothesis | abstract-input | `probe_f32_perturbation`, `probe_f32_knot_collapse` | `L2` pending |
| Single-knot tables; above-table slope; segment choice at knots | skipped-branch / override | `probe_single_knot_branch`, `probe_above_table_slope`, `probe_knot_continuity` | `L2` pending |
| `NaN` guard; non-zero slope on the dry branch | skipped-branch | `probe_nan_guard_not_modelled`, `probe_dry_branch_guard` | `L2` pending |
| Wet/dry and tiny-area guards | skipped-branch | `probe_dry_branch_guard` | **freeze blocker** |
| Face-table tolerance filters | skipped-branch | `probe_face_filter_model` | **freeze blocker** |
| Face extrapolation above the last knot | skipped-branch | `probe_face_above_table_model` | **freeze blocker** |
| Exact-section conveyance (engines may interpolate `A`, `P`, `n`, `R` separately) | abstract-input | `probe_engine_radius_gap` | `L2` pending |
| One cell WSE `z̄` | abstract-input | `probe_gradz_sign_witness` | `L2` pending |

---

## What Lean Does NOT Prove

| Aspect | Covered by `L1` Lean proof? | Companion evidence / scope note |
| :--- | :---: | :--- |
| IEEE-754 rounding of stored tables or of the lookup | No | T6 is parameterised by `δz, δV`; an `L4` float model is not attempted |
| That any real preprocessor filter satisfies `RuleE` | **No** (assumed) | The rule is undocumented |
| That stored knots lie on the exact terrain storage curve | No (assumed, `OnCurve`) | Depends on terrain sampling |
| Sign of the total storage error | **No, and none exists** | `gradz_not_signed`, `storage_error_not_signed` |
| Conveyance behaviour in any engine's interpolated face tables | No | T9 is for exact sections at equal WSE |
| Linear `n_P` or other composite roughness rules | No (`n_P` is **false**) | `conveyance_not_subadditive_linear_nP` |
| Wet/dry guards, face-table filters, above-table face law, `NaN` guard, dry-branch slope | No | Ledger rows above |
| Dynamic refinement error (time stepping, wet/dry, Courant, start-up) | No | Not tested |
| Solver convergence on real meshes | No | Not tested |
| Physical validation, PE seal, or regulatory approval | No | Validation is outside code verification (ASME VVUQ 1-2022) |

---

## Local build and replay

From this directory, with `elan` providing `leanprover/lean4:v4.36.0`:

```bash
lake exe cache get
lake build --wfail FloodLeanSubgridHtabBias Solution   # no errors, no warnings
lake build Challenge                                   # only the expected `sorry` warnings
lake env lean --run ../../gate/AxiomAudit.lean FloodLeanSubgridHtabBias
python -I -B probes/probe_subgrid_htab_bias.py
python ../../scripts/leak_scan.py --root .
```

Tier B / Tier A gate (Linux with `bubblewrap`; **not yet run for this package**):

```bash
GATE_PARANOID=1 bash gate/gate.sh --domain domains/subgrid_htab_bias   # from the repository root
```

## Layout

- `FloodLeanSubgridHtabBias/Spec/{Storage,Table,Filter,Conveyance,Budget}.lean` — trusted definitions.
- `Challenge/`, `Challenge.lean` — frozen statements (`sorry`).
- `FloodLeanSubgridHtabBias/Proof/` — zero-`sorry` proofs with proof-plan headers.
- `FloodLeanSubgridHtabBias/Witness/` — non-vacuity witnesses and negative controls.
- `Solution.lean`, `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt`.
- `probes/probe_subgrid_htab_bias.py` — exact-rational and numerical control checks.
