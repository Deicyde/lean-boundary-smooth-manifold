# The boundary of a smooth manifold is a smooth manifold (Lean 4)

A Lean 4 / [Mathlib](https://github.com/leanprover-community/mathlib4) formalization proving that the **boundary `∂M` of a Cᵏ manifold-with-boundary `M` is itself a Cᵏ manifold** of dimension `n − 1` — a genuine `IsManifold` instance, for an **arbitrary smoothness `k`** with `1 ≤ k`.

The construction is the classical chart-restriction argument, and crucially the **boundary-preservation** step is proved from the **inverse function theorem** rather than topological invariance of domain — so it stays entirely within the smooth category. This corresponds to a result currently marked as a TODO in Mathlib's manifold library.

The development is **`sorry`-free** and uses only Mathlib's standard axioms.

> **What "smooth manifold" means here.** A `ChartedSpace` instance alone is *not* a smooth manifold — it only provides charts. The smooth structure is the `IsManifold` instance, which requires the chart **transition maps to be `Cᵏ`**. Both are proved below.

## Main results

All in [`GeometricAnalysis/BoundarySmooth.lean`](GeometricAnalysis/BoundarySmooth.lean) (the Lean library is named `GeometricAnalysis`; `𝓡∂ (n+1)` is the half-space model, `𝓡 n` the Euclidean model):

- **`boundaryIsManifold`** *(headline)* — `IsManifold (𝓡 n) k ((𝓡∂ (n+1)).boundary M)`: the boundary is a Cᵏ manifold. Its only smoothness hypothesis is `[IsManifold (𝓡∂ (n+1)) k M] + [Fact (1 ≤ k)]`; the C¹ facts the charts need are derived via `IsManifold.of_le`. Proved by showing each boundary transition `(boundaryChart x).symm ≫ₕ boundaryChart x'` is `ContDiffOn ℝ k`.
- **`smooth_boundary_invariant`** — a Cᵏ (`k ≥ 1`) half-space chart sends boundary points to the boundary hyperplane `{x₀ = 0}`. Proved via the inverse function theorem (a local-minimum argument on the first coordinate), *not* invariance of domain.
- **`boundaryChart`** / **`boundaryChartedSpace`** — the boundary charts (restrict a chart of `M` to `∂M`, project `∂Hⁿ⁺¹ ≅ ℝⁿ`) and the resulting `ChartedSpace (EuclideanSpace ℝ (Fin n)) (∂M)`.

The mathematical approach follows the standard treatment (e.g. Lee, *Introduction to Smooth Manifolds*, ch. 1). No text from that book is reproduced here.

## Specification / interface

[`GeometricAnalysis/Spec.lean`](GeometricAnalysis/Spec.lean) is a concise, **`sorry`-free** interface: the key public declarations restated with their signatures and discharged by **delegating to the real proof** (`:= _root_.…`). Reading it shows the exact public API (ctrl-click any name to jump to its real definition), and because each statement is *proved by* the real declaration, the file doubles as a **drift guard** — if a real signature ever changes, `Spec.lean` stops compiling and `lake build` fails. (An earlier hand-written `sorry` spec silently understated the statements by omitting the `[IsManifold …]` instances; the delegating form makes that impossible.)

## How this was generated

This formalization was produced **autonomously by [Aristotle](https://aristotle.harmonic.fun), Harmonic's automated theorem prover**, driven through a multi-agent pipeline over **three supervised rounds**:

1. **ChartedSpace at C∞.** Aristotle proved `smooth_boundary_invariant` (the inverse-function-theorem core) and built the `ChartedSpace` on `∂M`, at fixed smoothness `⊤`.
2. **Generalize + smooth structure.** Generalized `⊤` to an arbitrary `k` (`1 ≤ k`) and added the missing `IsManifold` instance (`ContDiffOn ℝ k` transition maps) — turning "charted space" into "smooth manifold".
3. **Minimal hypothesis.** Removed a redundant `[IsManifold … 1 M]` assumption, leaving only `[IsManifold … k M] + [Fact (1 ≤ k)]` (C¹ derived via `IsManifold.of_le`).

Each round ran **supervisor → Aristotle worker → reviewer**: Aristotle is integrated as a *worker* ("Mode B") inside a fork of Meta's [AutoformBot](https://github.com/facebookresearch/autoform-bot); a Claude **supervisor** assesses the current code and emits a targeted fix-task; Aristotle solves it (building on prior proofs); a Claude **reviewer** gates the merge using mechanical ground truth (full-file scan + `#print axioms`) under an adversarial rubric; and a Claude **live-steering judge** watches the event stream and can redirect Aristotle mid-run (in round 3 it fired to pull Aristotle out of a dead end when it wrongly believed Mathlib lacked `IsManifold.of_le`). The build gate (`lake build`) and merge are the pipeline's own.

The Lean commits in the source development were authored by `Aristotle (Harmonic)`; orchestration (supervisor, reviewer, steering) ran on Claude via Claude Code.

## Verification

```
$ lake build
# compiles cleanly: 0 errors, 0 `sorry`

$ #print axioms boundaryIsManifold
'boundaryIsManifold' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, no custom axioms — only the three standard Lean/Mathlib axioms (checked for `boundaryIsManifold`, `boundaryChartedSpace`, `smooth_boundary_invariant`).

## Building

Requires [`elan`](https://github.com/leanprover/elan); the toolchain (Lean `v4.28.0`) is pinned in `lean-toolchain`, and Mathlib is pinned in `lake-manifest.json`.

```bash
lake exe cache get   # fetch prebuilt Mathlib oleans (recommended)
lake build
```

## Attribution

- **Lean proofs:** Aristotle (Harmonic) — <https://aristotle.harmonic.fun>
- **Orchestration:** an AutoformBot fork (Aristotle worker integration) + Claude (Claude Code) for the supervisor / reviewer / live-steering roles.
- Generated 2026-05/06.
