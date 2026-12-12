module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Spec `Conveyance` — Manning face conveyance of exact sections and its splitting behaviour

Manning conveyance of an exact section with wetted area `A` and wetted perimeter `P` (SI, rough
coefficient `n`): `Kn A P n = A^(5/3) / (n · P^(2/3))`, and `K A P = Kn A P 1`. Splitting a coarse
face into sub-faces `i ∈ s` at the **same** water-surface elevation with
`A = Σ Aᵢ`, `P = Σ Pᵢ` (no interior interface perimeter) is compared through a composite roughness:

* uniform `n` (`K`),
* Horton–Einstein composite `n_HE = ((Σ Pᵢ nᵢ^(3/2)) / Σ Pᵢ)^(2/3)` (`nHE`),
* linear wetted-perimeter-weighted `n_P = (Σ Pᵢ nᵢ) / Σ Pᵢ` (`nLin`), used **only** to state a
  counterexample (scope guard).

Definitions and hypothesis bundles only. Trusted statement surface; provers never edit this file.

**Total-function conventions (audited).** `K 0 0 = 0^(5/3) / 0^(2/3) = 0 / 0 = 0` (dry sub-face
convention); `x / 0 = 0` on `ℝ`; `Real.rpow` with a positive base throughout the live branches.

## Abstraction & Placeholder Ledger — `Conveyance`

| Item | Kind | Source pointer | Paired `L2` boundary probe |
| :--- | :--- | :--- | :--- |
| Face conveyance from exact `A`, `P`, uniform `n` (the engine interpolates area, perimeter, `n` and hydraulic radius independently) | abstract-input | Stage lookup in the face property table | `probe_engine_radius_gap` |
| Above the last face knot: perimeter held constant, radius scaled with extrapolated area, `n` interpolated linearly in elevation | skipped-branch | Face property table above-table extrapolation | `probe_face_above_table_model` (model-level; engine `L2` pending, **open freeze blocker**) |
| Face-table filters (`Face Area Conveyance Ratio`, `Face Profile Tolerance`) | skipped-branch | Preprocessor face-table tolerance filters | `probe_face_filter_model` (model-level; engine `L2` pending, **open freeze blocker**) |
| Dry sub-faces: `P i = 0 → A i = 0`, `K 0 0 = 0` (`0/0 = 0`) | skipped-branch | Dry sub-face inside a wet coarse face | `probe_conveyance_subadditivity` |
| Interior interface perimeter excluded: the coarse perimeter is `Σ Pᵢ` | abstract-input | Coarse-face section built from sub-face sections | `probe_interior_perimeter` |
| Composite roughness rule of the coarse face (`n_HE` vs linear `n_P`) is abstract | abstract-input | Multiple-Manning-n face composite rule | `probe_conveyance_dichotomy` |
| `Real.rpow` conventions (`0^(5/3) = 0`, `x / 0 = 0`) in `K`, `Kn`, `nHE`, `nLin` | abstract-input | Lean `Real` arithmetic | `probe_dry_subface_convention` |
-/

@[expose] public section

noncomputable section

namespace FloodLeanSubgridHtabBias

/-- Conveyance of an exact section `(A, P)` with `n = 1`: `A^(5/3) / P^(2/3)`. -/
def K (A P : ℝ) : ℝ :=
  A ^ ((5 : ℝ) / 3) / P ^ ((2 : ℝ) / 3)

/-- Conveyance with Manning roughness `n`: `A^(5/3) / (n · P^(2/3))`. -/
def Kn (A P n : ℝ) : ℝ :=
  A ^ ((5 : ℝ) / 3) / (n * P ^ ((2 : ℝ) / 3))

/-- Horton–Einstein composite roughness of the sub-faces in `s`:
`((Σ Pᵢ nᵢ^(3/2)) / Σ Pᵢ)^(2/3)`. -/
def nHE {ι : Type*} (s : Finset ι) (P n : ι → ℝ) : ℝ :=
  ((∑ i ∈ s, P i * n i ^ ((3 : ℝ) / 2)) / (∑ i ∈ s, P i)) ^ ((2 : ℝ) / 3)

/-- Linear wetted-perimeter-weighted roughness `(Σ Pᵢ nᵢ) / Σ Pᵢ` — used **only** for the
counterexample witness. -/
def nLin {ι : Type*} (s : Finset ι) (P n : ι → ℝ) : ℝ :=
  (∑ i ∈ s, P i * n i) / (∑ i ∈ s, P i)

/-- Hypothesis bundle for the binary uniform-`n` split (`T9`). -/
structure FacePairValid (A₁ A₂ P₁ P₂ : ℝ) : Prop where
  posP₁ : 0 < P₁
  posP₂ : 0 < P₂
  nonnegA₁ : 0 ≤ A₁
  nonnegA₂ : 0 ≤ A₂

/-- Hypothesis bundle for the finite-family uniform-`n` split with dry sub-faces (`T9-F`). -/
structure DrySubfacesValid {ι : Type*} (s : Finset ι) (A P : ι → ℝ) : Prop where
  nonnegA : ∀ i ∈ s, 0 ≤ A i
  nonnegP : ∀ i ∈ s, 0 ≤ P i
  dry : ∀ i ∈ s, P i = 0 → A i = 0

/-- Hypothesis bundle for the Horton–Einstein composite split (`T9-HE`). -/
structure HortonEinsteinValid {ι : Type*} (s : Finset ι) (A P n : ι → ℝ) : Prop where
  nonempty : s.Nonempty
  nonnegA : ∀ i ∈ s, 0 ≤ A i
  posP : ∀ i ∈ s, 0 < P i
  posN : ∀ i ∈ s, 0 < n i

end FloodLeanSubgridHtabBias
