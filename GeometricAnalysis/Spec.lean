import Mathlib

/-!
# Spec — boundary of a smooth manifold is a smooth manifold

A concise, human-readable interface: the **key public declarations** of
`GeometricAnalysis.BoundarySmooth`, with proofs elided (`sorry`). This file is
standalone (`import Mathlib` only) so the statements can be read and checked
without the full development.

The signatures here are kept faithful to the real declarations by
`GeometricAnalysis.SpecCheck`, which proves each one *by delegation to the real
proof* — so if a real signature ever changes, the build breaks until this spec
is updated. (Note the `[IsManifold …]` instances: they are part of the genuine
statements, not optional.)
-/

open Manifold

namespace BoundarySmoothSpec

/-- The boundary hyperplane `∂Hⁿ⁺¹ = {x₀ = 0}` is homeomorphic to `ℝⁿ`
(drop the first coordinate). -/
def boundaryHomeomorph (n : ℕ) :
    {x : EuclideanSpace ℝ (Fin (n + 1)) // x 0 = 0} ≃ₜ EuclideanSpace ℝ (Fin n) := sorry

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) ⊤ M]

/-- **Boundary invariance.** A smooth half-space chart sends boundary points to
the boundary hyperplane `{x₀ = 0}`. Proved via the inverse function theorem
(not topological invariance of domain). -/
theorem smooth_boundary_invariant
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M)
    (x : M) (hxs : x ∈ e.source)
    (hxb : (modelWithCornersEuclideanHalfSpace (n + 1)).IsBoundaryPoint x) :
    ((modelWithCornersEuclideanHalfSpace (n + 1)) (e x)) 0 = 0 := sorry

/-- The converse: a chart-coordinate-zero point is a boundary point. -/
theorem isBoundaryPoint_of_chart_coord_zero
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M)
    (p : M) (hps : p ∈ e.source)
    (h0 : ((modelWithCornersEuclideanHalfSpace (n + 1)) (e p)) 0 = 0) :
    (modelWithCornersEuclideanHalfSpace (n + 1)).IsBoundaryPoint p := sorry

/-- `extChartAt` packaging: boundary points have first extended-chart coordinate `0`. -/
theorem extChartAt_boundary_coord_zero
    (x y : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary M)
    (hy : (y : M) ∈ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (x : M)).source) :
    ((extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (x : M)) (y : M)) 0 = 0 := sorry

/-- A boundary chart on `∂M`: restrict a chart of `M` and project to `ℝⁿ`. -/
def boundaryChart
    (x : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary M) :
    OpenPartialHomeomorph
      ((modelWithCornersEuclideanHalfSpace (n + 1)).boundary M)
      (EuclideanSpace ℝ (Fin n)) := sorry

/-- **Main result.** The boundary `∂M` is a smooth `n`-manifold: it carries a
`ChartedSpace (EuclideanSpace ℝ (Fin n))` structure. -/
def boundaryChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin n))
      ((modelWithCornersEuclideanHalfSpace (n + 1)).boundary M) := sorry

end BoundarySmoothSpec
