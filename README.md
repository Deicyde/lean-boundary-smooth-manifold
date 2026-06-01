# The boundary of a smooth manifold is a smooth manifold (Lean 4)

A Lean 4 / [Mathlib](https://github.com/leanprover-community/mathlib4) formalization proving that the **boundary `∂M` of a smooth manifold-with-boundary `M` is itself a smooth manifold** of dimension `n − 1` — i.e. it carries a `ChartedSpace (EuclideanSpace ℝ (Fin n))` instance.

The construction is the classical chart-restriction argument, and crucially the **boundary-preservation** step is proved from the **inverse function theorem** rather than topological invariance of domain — so it stays entirely within the smooth category. This corresponds to a result currently marked as a TODO in Mathlib's manifold library.

The development is **`sorry`-free** and uses only Mathlib's standard axioms.

## Main results

All in [`GeometricAnalysis/BoundarySmooth.lean`](GeometricAnalysis/BoundarySmooth.lean) (the Lean library is named `GeometricAnalysis`):

- **`smooth_boundary_invariant`** — a smooth half-space chart sends boundary points to the boundary hyperplane `{x₀ = 0}`. Proved via the inverse function theorem (a local-minimum argument on the first coordinate).
- **`boundaryChart`** — the boundary chart: restrict a chart of `M` to `∂M` and project the boundary hyperplane `∂Hⁿ⁺¹ ≅ ℝⁿ` (drop the first coordinate).
- **`boundaryChartedSpace`** — the resulting `ChartedSpace (EuclideanSpace ℝ (Fin n)) ((modelWithCornersEuclideanHalfSpace (n+1)).boundary M)` instance.

The mathematical approach follows the standard treatment (e.g. Lee, *Introduction to Smooth Manifolds*, ch. 1). No text from that book is reproduced here.

## Specification / interface

For quick human verification of *what* is proved (without reading the proofs):

- [`GeometricAnalysis/Spec.lean`](GeometricAnalysis/Spec.lean) — a standalone (`import Mathlib`-only), one-screen interface: the key public declarations with their exact signatures and proofs elided (`sorry`). Read this to confirm the statements are the intended ones — note in particular the `[IsManifold …]` instances, which are genuine parts of the statements.
- [`GeometricAnalysis/SpecCheck.lean`](GeometricAnalysis/SpecCheck.lean) — a compiler-enforced **drift guard**: it restates each signature and discharges it *by delegating to the real proof*. If any real signature ever changes, `SpecCheck` stops compiling and `lake build` fails — so `Spec.lean` cannot silently drift out of sync with the proofs. (This guard already caught two faithfulness bugs in an earlier hand-written spec.)

## How this was generated

This formalization was produced **autonomously by [Aristotle](https://aristotle.harmonic.fun), Harmonic's automated theorem prover**, driven through a multi-agent pipeline:

1. **Pipeline.** Aristotle was integrated as a *worker* ("Mode B") inside a fork of Meta's [AutoformBot](https://github.com/facebookresearch/autoform-bot) — the framework behind the ATLAS formal library. The worker hands Aristotle the whole Lean project plus a task; Aristotle runs its own proof search and returns finished files, which then flow through the pipeline's standard `lake build` gate and git merge.
2. **Supervisor.** A Claude agent assessed an initial scaffold — in which the hard analytic core (`smooth_boundary_invariant`, the inverse-function-theorem argument) was already proved but the chart-axiom obligations were stubbed with `sorry` — and emitted a targeted fix-task to complete exactly those obligations without altering the proved theorems.
3. **Worker.** Aristotle discharged the remaining proof obligations, building on the existing proofs (it did not re-derive them).
4. **Reviewer.** A Claude agent reviewed the result (no `sorry`/axioms, faithfulness, soundness) and approved; the `lake build` gate passed and the change was merged.

The Lean commits in the source development were authored by `Aristotle (Harmonic)`. Orchestration (supervisor and reviewer) ran on Claude via Claude Code.

## Verification

```
$ lake build
# compiles cleanly: 0 errors, 0 `sorry`

$ #print axioms boundaryChartedSpace
'boundaryChartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, no custom axioms — only the three standard Lean/Mathlib axioms.

## Building

Requires [`elan`](https://github.com/leanprover/elan); the toolchain (Lean `v4.28.0`) is pinned in `lean-toolchain`, and Mathlib is pinned in `lake-manifest.json`.

```bash
lake exe cache get   # fetch prebuilt Mathlib oleans (recommended)
lake build
```

## Attribution

- **Lean proofs:** Aristotle (Harmonic) — <https://aristotle.harmonic.fun>
- **Orchestration:** an AutoformBot fork (Aristotle worker integration) + Claude (Claude Code) for the supervisor/reviewer roles.
- Generated 2026-05-31.
