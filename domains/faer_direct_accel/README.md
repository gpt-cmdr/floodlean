# FloodLean Domain: `domains/faer_direct_accel` (`FloodLeanFaerDirectAccel`)

Standalone Lean `v4.36.0` package and paired `L2` executable probe suite for accelerated sparse direct solvers (`Eq-F32-LLT-PCG`, chord-Newton / cached-factor PCG safety, and subtree-parallel elimination-tree Cholesky determinism), isolated with its own `lakefile.toml`, `lake-manifest.json`, `comparator.json`, `spec/headline.txt`, and `spec/SHA256SUMS.txt`.

> **Toolchain & Epistemic Status (`UNCOMPILED-LOCAL`):**
> On the local authoring Windows host, `lake`, `lean`, `leanchecker`, and `elan` are not installed and the local WSL Linux disk is unavailable. All 19 Lean `v4.36.0` theorems (`Spec/`, `Challenge/`, `Proof/`, `Witness/`) have been statically audited for zero `sorry` in `Proof/` and `Witness/`, zero banned constructs, exact `Challenge/`-to-`Proof/` signature parity, and LF-normalized `spec/SHA256SUMS.txt`, and all 10 paired Python `L2` probes pass locally. **Status remains `HYPOTHESIS` / `UNCOMPILED-LOCAL` until Tier A Linux `bubblewrap --paranoid` + `lake comparator` + `AxiomAudit.lean` compilation succeeds in CI** (required before attaching the `KERNEL-VERIFIED (EXACT ARITHMETIC)` label).

**Author & Attribution:** William M. Katzenmeyer, P.E., C.F.M., CLB Engineering Corporation (ORCID: [`0009-0009-3288-8204`](https://orcid.org/0009-0009-3288-8204)).
**Dual Licensing:** Lean specifications, proofs, witnesses, and Python probes are **MIT** (`LICENSE`); this documentation is **CC-BY-4.0** (`LICENSE-DOCS`).

---

## Frozen Theorem Suites (19 Theorems Total, 6 Hypothesis Bundles, 6 Witnesses)

| Module | Theorems | `L1` Exact Arithmetic | `L2` Executable Probes | `L3` Trace Replay | `L4` Float Bounds |
| :--- | :---: | :--- | :--- | :---: | :---: |
| **`SymmetricEquilibration`** (`Eq-F32-LLT-PCG` diagonal congruence) | **8** | `L1` Staged (`UNCOMPILED-LOCAL`) | **`L2` PASS** (4/4 probes) | Not yet attempted | Not yet attempted |
| **`ChordNewtonRootEquivalence`** (residual gate & linear contraction) | **6** | `L1` Staged (`UNCOMPILED-LOCAL`) | **`L2` PASS** (3/3 probes) | Not yet attempted | Not yet attempted |
| **`SubtreeDisjointCommutativity`** (e-tree bitwise schedule invariance) | **5** | `L1` Staged (`UNCOMPILED-LOCAL`) | **`L2` PASS** (3/3 probes) | Not yet attempted | Not yet attempted |

### Package Layout

- `FloodLeanFaerDirectAccel/Spec/` — Frozen trusted definitions with FloodLean v2.2 **Abstraction & Placeholder Ledgers** (`SymmetricEquilibration.lean`, `ChordNewtonRootEquivalence.lean`, `SubtreeDisjointCommutativity.lean`).
- `Challenge/` & `Challenge.lean` — Frozen theorem statements checked by `lake comparator`.
- `FloodLeanFaerDirectAccel/Proof/` — Zero-`sorry` Lean `v4.36.0` proofs with FloodLean v2.2 proof-plan headers and explicit `first_unjustified_step` annotations.
- `FloodLeanFaerDirectAccel/Witness/` — Concrete non-vacuity witnesses (`2x2` SPD M-matrix `[[4, -1], [-1, 9]]`, `2`-cell mass-balance root, scalar/matrix contraction witnesses, disjoint column-operator witness) audited by `gate/AxiomAudit.lean`.
- `probes/verify_faer_accel_l2.py` — Paired executable Python (`numpy` + `fractions`) magnitude, floating-point rounding, and boundary falsifier probes.
- `comparator.json`, `spec/headline.txt`, `spec/SHA256SUMS.txt` — Frozen verification manifest.

---

## Abstraction & Placeholder Ledger Summary (FloodLean v2.2 §1 Rule 8)

Every abstract parameter, skipped branch, and boundary override declared in the three `Spec/*.lean` headers is paired with an executable probe in `probes/verify_faer_accel_l2.py`:

| Module | Placeholder / Omitted Mechanism | Kind | Paired `L2` Probe | Observed Local `L2` Outcome |
| :--- | :--- | :--- | :--- | :--- |
| `SymmetricEquilibration` | Exact `A : n → n → ℝ` matrix entries & heterogeneous scales | `abstract-input` | `probe_equilibration_condition_sweep` | Exact rational witness OK; `kappa_raw` up to `1.77e12` drops to `kappa_hat = 30.33`, 2 PCG iters, `rel_res <= 5.4e-15` |
| `SymmetricEquilibration` | Exact `s_i = 1 / sqrt(A_ii)` without IEEE-754 rounding | `abstract-input` | `probe_equilibration_sqrt_rounding_and_diag` | Max `|s_i^2 A_ii - 1|`: `2.22e-16` (`f64`), `1.79e-7` (`f32`) over `[1e-12, 1e12]` |
| `SymmetricEquilibration` | `f32` Cholesky cliff (`kappa(A_hat) >= 1e8`) & automatic `f64` fallback | `skipped-branch` | `probe_equilibration_f32_cliff_and_f64_fallback` | `f32` PCG passes through `kappa_hat = 1e6`; cliff triggers `f32_nonpositive_pivot` at `1e8..1e12` and `f64` fallback recovers `rel_res <= 1.82e-18` |
| `SymmetricEquilibration` | Dry-cell zero / near-zero diagonal floor clamp (`A_ii <= diag_floor`) | `startup-override` | `probe_equilibration_near_zero_diagonal_guard` | Unguarded `A_ii = 0` yields `inf`; `diag_floor = 1e-12` bounds scale to `1e6` |
| `ChordNewtonRootEquivalence` | Exact nonlinear residual evaluation `F(z)` vs `f64` accumulation | `abstract-input` / `skipped-branch` | `probe_chord_newton_residual_gate_invariance` | Fresh Newton (3 iters) vs stale iter-0 Chord-Newton (8 iters): both pass `1e-12`, global defect `2.43e-13 <= 12*eps`, root diff `6.36e-14` |
| `ChordNewtonRootEquivalence` | Frozen Jacobian `J` across wetting-front diagonal jumps (Control `C8`) & refactor trigger | `abstract-input` / `startup-override` | `probe_chord_newton_wetting_front_jump_c8` | Contraction regime `rho = 0.25` matches geometric bound; `C8` wetting jump gives `rho_jump = 49.54` (stale chord diverges), adaptive refactor restores `9.21e-19` |
| `ChordNewtonRootEquivalence` | `dw.rs:929` unconditional pass-0 solve exit bypass without residual gate | `skipped-branch` | `probe_chord_newton_pass0_exit_bypass_falsifier` | Bypassing residual gate leaves defect `4.935`; enforcing residual gate reaches `7.96e-12` in 5 iters |
| `SubtreeDisjointCommutativity` | Pure `Cols α` state map, sequential inner kernels, and dynamic scheduler | `abstract-input` / `skipped-branch` | `probe_subtree_etree_schedule_bit_determinism` | 50 distinct random topological schedules on 15-col binary e-tree yield `0` ULP difference (`factor_residual_inf = 5.69e-16`) |
| `SubtreeDisjointCommutativity` | Parallel/reordered inner supernode floating-point reduction | `skipped-branch` | `probe_subtree_nonassociative_inner_reduction_boundary` | Reordered cancelling `f64` sum shifts `1.0` to `2.0`, confirming sequential inner kernels are required |
| `SubtreeDisjointCommutativity` | Ancestor separator barrier (`W_child cap R_parent != empty`) | `startup-override` | `probe_subtree_ancestor_dependency_ordering_falsifier` | Executing parent 8 before child 0 corrupts Cholesky factor (`||L L^T - A||_inf = 4.83e-2`) |

---

## What Lean Does NOT Prove (`domains/faer_direct_accel`)

| Aspect | Covered by `L1` Lean Proof? | Companion Evidence / Scope Note |
| :--- | :---: | :--- |
| **IEEE-754 `f32`/`f64` rounding, `sqrt` error, & cancellation** | No | Exact real-arithmetic proofs (`ℝ`) do not bound `f32` Cholesky pivot loss at high `kappa(A_hat)` or `f64` residual accumulation drift; tested empirically in `L2` probes (`L4` via `Init.Data.Float.Model` / `FloatLib` is future work). |
| **Diagonal floor clamps, `f64` fallback thresholds, & refactorization triggers** | No (outside modeled branch) | Guard clamps (`diag_floor`), `f32`-to-`f64` fallback logic, and adaptive chord-Newton refactorization heuristics are outside `L1` and verified via `L2` boundary probes. |
| **Nonlinear wetting-front Jacobian jumps & outer Newton loop branches** | No | `CN.3`–`CN.6` analyze linear frozen-Jacobian contraction (`rho < 1`); wetting-front jumps (Control `C8`) and `dw.rs:929` unconditional pass-0 exit bypasses are explicitly falsified in `L2` probes. |
| **Parallel inner-supernode BLAS/SIMD non-associativity & shared-memory aliasing** | No | `ST.1`–`ST.5` assume pure deterministic sequential inner supernode kernels (`FootprintedOp`) without data races; inner-reduction non-associativity and topological barrier violations are tested in `L2`. |
| **Local Lean kernel compilation on this Windows host** | Pending Tier A CI | `lake`/`lean`/`leanchecker` are absent locally (`UNCOMPILED-LOCAL`); requires Linux `ubuntu-24.04` Tier A `bubblewrap --paranoid` + SLSA attestation before `KERNEL-VERIFIED (EXACT ARITHMETIC)` status. |
| **Convergence on arbitrary real-world meshes, physical validation, or PE seal** | No | Code verification evidence (ASME V&V 20-2009 (R2021) / NASA-STD-7009B) only; never solution verification, physical validation, regulatory approval, or a Professional Engineer seal. |

---

## Verification Commands

```bash
# Paired L2 executable probes (zero bytecode pollution):
PYTHONDONTWRITEBYTECODE=1 python -I -B domains/faer_direct_accel/probes/verify_faer_accel_l2.py

# Public Tier A (GitHub Actions Linux + bubblewrap --paranoid + SLSA Build Provenance):
# Run `.github/workflows/verify-domain.yml` with domain=faer_direct_accel

# Local Linux native bubblewrap / Docker (requires Lean v4.36.0 environment):
GATE_PARANOID=1 bash gate/gate.sh --domain domains/faer_direct_accel
bash gate/runners/local_bwrap.sh --domain domains/faer_direct_accel
```
