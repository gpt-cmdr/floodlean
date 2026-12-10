module

public import FloodLeanBenchmark1d2d.Spec.A1D001_CircularPipe

/-! A1D-001 challenge `CircularPipe`: frozen statements. Trusted; provers never edit this file. -/

@[expose] public section

namespace FloodLeanBenchmark1d2d.CircularPipe

/-- C1 [H] The monotone range ends where the sector angle is `5π/3`. -/
theorem theta_yMono (p : PipeParams) (hp : p.Valid) : theta p.D (yMono p.D) = 5 * Real.pi / 3 :=
  sorry

/-- C2 [H] The Manning flow strictly increases with depth on `[0, (2 + √3) D / 4]`. -/
theorem flow_strictMonoOn (p : PipeParams) (hp : p.Valid) :
    StrictMonoOn (manningFlow p) (Set.Icc 0 (yMono p.D)) := sorry

/-- C3 [H] So a normal depth in `[0, (2 + √3) D / 4]` is unique: bisection there cannot pick a
wrong root. -/
theorem normal_depth_unique (p : PipeParams) (hp : p.Valid) (y₁ y₂ : ℝ)
    (h₁ : y₁ ∈ Set.Icc 0 (yMono p.D)) (h₂ : y₂ ∈ Set.Icc 0 (yMono p.D))
    (h : manningFlow p y₁ = manningFlow p y₂) : y₁ = y₂ := sorry

/-- C4 The A1D-001 flows each have exactly one normal depth in `[0, yMono 1]`: for 0.15 and
0.5 m³/s it lies in `(1/4, 1/2)` m, for 1.0 m³/s in `(3/4, yMono 1)` m. -/
theorem a1d001_normal_depths :
    (∃ y, 1 / 4 < y ∧ y < 1 / 2 ∧ manningFlow a1d001 y = 3 / 20 ∧
      ∀ y' ∈ Set.Icc 0 (yMono 1), manningFlow a1d001 y' = 3 / 20 → y' = y) ∧
    (∃ y, 1 / 4 < y ∧ y < 1 / 2 ∧ manningFlow a1d001 y = 1 / 2 ∧
      ∀ y' ∈ Set.Icc 0 (yMono 1), manningFlow a1d001 y' = 1 / 2 → y' = y) ∧
    (∃ y, 3 / 4 < y ∧ y < yMono 1 ∧ manningFlow a1d001 y = 1 ∧
      ∀ y' ∈ Set.Icc 0 (yMono 1), manningFlow a1d001 y' = 1 → y' = y) := sorry

end FloodLeanBenchmark1d2d.CircularPipe
