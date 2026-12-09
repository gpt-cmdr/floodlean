---
name: stage0-discovery
description: Divergent mining and brainstorming skill (default Builder family) scoped to the adopter's [mission] lane in .floodlean.site.toml; applies 7 Mathematical Forensics Patterns and 5 Practical Performance & Workflow Patterns to generate 5-10 falsifiable candidate hypotheses for stage0-triage.
---

# Stage 0 Discovery — Mission-Scoped Divergent Mining & Forensics

Run this skill when exploring a solver codebase, profiling a real workload, or auditing a numerical subsystem for high-value engineering fixes, subtle defects, or verifiable invariants. **Default role:** Builder family (high-throughput code reading, symbolic inspection, and profiling) feeding directly into a fresh-context Referee running [`stage0-triage`](../stage0-triage/SKILL.md).

> **Core Discipline:** Diverge wide *inside* your configured mission lane, generate concrete falsifiable hypotheses, and hand them straight to `stage0-triage` for ruthless screening. Do **not** start writing Lean proofs, large patches, or papers during Discovery.

---

## 1. Mission-Lane Scope Guard (`.floodlean.site.toml` `[mission]`)

Before reading code or filing candidates, check the adopter's `[mission]` table in `.floodlean.site.toml` (template in [`.floodlean.site.toml.example`](../../../.floodlean.site.toml.example)):

| Lane Classification | Budget Policy | Action |
| :--- | :--- | :--- |
| **Core lane** (`core_lane`) | **Full build/proof budget.** | Mine aggressively across both mathematical forensics and practical performance/workflow patterns. |
| **Adjacent engines** (`adjacent_lanes`) | **Conditional budget ONLY.** | Invest **only** when a finding transfers directly to the core lane (shared numerical kernel, theorem pattern, or test harness) **OR** fixes a high-impact defect with an active collaborator. |
| **Out-of-lane** (`out_of_lane_policy = "note-and-stop"`) | **Zero implementation budget.** | Write a **5-line note** (repo/file pointer, symptom, suspected mechanism, why out-of-lane) and **STOP**. Never drift off-mission. |

---

## 2. Seven Mathematical Forensics Patterns (Where Real Solver Bugs & Theorems Hide)

Systematically scan candidate codebases against these 7 defect classes:

1. **Piecewise branch-boundary discontinuities:** Rating curves, weir/orifice/culvert regime switches, crown/surcharge transitions, and submergence asymmetry where left and right limits diverge or derivatives jump abruptly across a threshold.
2. **Coupled-heuristic blind spots & spectral instability:** Two locally reasonable heuristics interacting to bypass stability limits (e.g., adaptive timestep limiters bypassed when a slot/surcharge regime alters wave speed, or relaxation factors fighting damping heuristics).
3. **Tabulated-geometry & inverse-lookup coherence:** Broken round-trip or integral invariants in shape/cross-section tables (`A(Y(a)) != a`, `∫ W dy != A_full`), non-monotone spline/table interpolation, or algebraic typos (missing parentheses, wrong coefficients) in analytical shape kernels.
4. **Discrete conservation & positivity under limiters/clamps:** Dry-cell residual checks that silently mask mass loss, sub-invert tangents or floor clamps creating artificial volume, and donor/flux limiters violating discrete non-negativity or conservation.
5. **Concurrency, atomic word-split & reduction non-determinism:** Interleaved low/high 32-bit atomics corrupting 64-bit state, unordered parallel or GPU `atomicAdd` reductions introducing run-to-run drift, and race-prone shared-memory stencils.
6. **Precision, FMA-contraction & subnormal cliffs:** `f32`/`f64`/double-single divergence, unexpected `libm` FMA pull-ins or compiler `-ffp-contract` drift across toolchains, catastrophic cancellation near zero depth/slope, and cross-vendor GPU precision or shared-memory limits.
7. **Checkpoint/restart & boundary-condition state-reconstruction invariants:** Schema/version upgrades dropping state fields, summation-order residue breaking bit-reproducible restarts, and excluded node/boundary profiles silently altering resumed runs.

---

## 3. Five Practical Performance & Workflow Patterns

Narrow practical engineering wins are valuable outcomes in their own right. Scan real representative workloads for:

1. **Memory-bandwidth ceilings:** AoS-vs-SoA layout waste, strided sparse accesses, cache-line thrashing, and repeated heap allocations inside hot timestep loops.
2. **Solver iteration & preconditioner bottlenecks:** Stale or mismatched preconditioners, over-tight inner linear tolerances, redundant matrix assembly, or poor matrix ordering driving excessive iterations.
3. **I/O, codec & raster hotspots:** Unbuffered per-step disk writes, unaligned HDF5/GeoTIFF chunk access, redundant decompression/reprojection, or text-parsing stalls dominating wall time.
4. **GPU sync & host-device transfer stalls:** Implicit `cudaDeviceSynchronize` / blocking host readbacks inside timestep loops, unpinned staging buffers, or tiny kernel launch overhead.
5. **Silent parity & configuration traps:** Legacy-vs-modern code-path divergence (e.g., C vs C++ port drift), debug/release flag skew, silent unit/datum conversion mismatches, or fallback defaults masking broken configs.

---

## 4. Required Discovery Handoff Output (5–10 Candidates → `stage0-triage`)

Produce **5–10 concrete, source-anchored candidate hypotheses** (never vague wishlists) using the table below, then hand off directly to a fresh-context Referee running [`stage0-triage`](../stage0-triage/SKILL.md):

```markdown
## Stage 0 Discovery Candidates (`<target-repo@commit>`)

| ID | Lane (`Core` / `Adjacent` / `Out-of-Lane`) | Pattern (`Math #1–7` / `Perf #1–5`) | Source Pointer (`file:line`) | Concrete Hypothesis | Falsifier / Repro Sketch | Effort Bucket (`<1d` / `1-5d` / `1-4w`) | Practical Payoff Estimate |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `D-01` | Core | Math #1 | `src/link.c:412` | Side-orifice crown branch jumps at `h = D` | Sweep `h in [D-1e-6, D+1e-6]` in exact rationals + live binary | `1-5d` | Eliminates mass-balance chatter on surcharged culverts |
```

- **Out-of-lane items:** Record only a 5-line note outside the candidate table and STOP — do not spend falsifier or proof effort on them.
- **Next step:** Invoke [`stage0-triage`](../stage0-triage/SKILL.md) (Filter 1 → optional Filter 2) before writing production patches, Lean proofs, or manuscripts.
