import GeometricAnalysis.BoundarySmooth

/-!
# Spec — the boundary of a smooth manifold is a smooth manifold

A concise, **`sorry`-free** interface to `GeometricAnalysis.BoundarySmooth`: the key
public declarations, restated and discharged by delegating to the real
declaration (`:= _root_.…`). Reading this file shows the exact public API;
ctrl-click any name to jump to its real definition/proof. Because each statement
is proved *by* the real one, this file is also a **drift guard**.

Notation (`open Manifold`): `𝓡∂ (n+1)` = `modelWithCornersEuclideanHalfSpace (n+1)`
(half-space model); `𝓡 n` = `modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))`
(Euclidean model of the boundaryless boundary).

Headline: `boundaryIsManifold` — for a Cᵏ manifold-with-boundary `M` (`1 ≤ k`,
as `[Fact (1 ≤ k)]`), the boundary `∂M` is itself a Cᵏ manifold (a genuine
`IsManifold` instance). The C¹ facts the chart construction needs are derived
from the Cᵏ assumption via `IsManifold.of_le`, so no separate C¹ hypothesis is
required at the user-facing level.
-/

open Manifold

namespace BoundarySmoothSpec

/-- The boundary hyperplane `∂Hⁿ⁺¹ = {x₀ = 0}` is homeomorphic to `ℝⁿ` (drop `x₀`). -/
def boundaryHomeomorph (n : ℕ) :
    {x : EuclideanSpace ℝ (Fin (n + 1)) // x 0 = 0} ≃ₜ EuclideanSpace ℝ (Fin n) :=
  _root_.boundaryHomeomorph n

/-! ### Boundary invariance (smoothness `k`, `1 ≤ k`) -/

section Invariance
variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) k M]

/-- A Cᵏ (`k ≥ 1`) half-space chart sends boundary points to the boundary
hyperplane `{x₀ = 0}` — via the inverse function theorem, not invariance of domain. -/
theorem smooth_boundary_invariant (hk : 1 ≤ k)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M)
    (x : M) (hxs : x ∈ e.source) (hxb : (𝓡∂ (n + 1)).IsBoundaryPoint x) :
    ((𝓡∂ (n + 1)) (e x)) 0 = 0 :=
  _root_.smooth_boundary_invariant hk e he x hxs hxb

/-- The converse: a chart-coordinate-zero point is a boundary point. -/
theorem isBoundaryPoint_of_chart_coord_zero (hk : 1 ≤ k)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M)
    (p : M) (hps : p ∈ e.source) (h0 : ((𝓡∂ (n + 1)) (e p)) 0 = 0) :
    (𝓡∂ (n + 1)).IsBoundaryPoint p :=
  _root_.isBoundaryPoint_of_chart_coord_zero hk e he p hps h0

end Invariance

/-! ### Boundary charts (need only C¹) -/

section Charts
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]

/-- `extChartAt` packaging: boundary points have first extended-chart coordinate `0`. -/
theorem extChartAt_boundary_coord_zero
    (x y : (𝓡∂ (n + 1)).boundary M)
    (hy : (y : M) ∈ (extChartAt (𝓡∂ (n + 1)) (x : M)).source) :
    ((extChartAt (𝓡∂ (n + 1)) (x : M)) (y : M)) 0 = 0 :=
  _root_.extChartAt_boundary_coord_zero x y hy

/-- A boundary chart on `∂M`: restrict a chart of `M` and project `∂Hⁿ⁺¹ ≅ ℝⁿ`. -/
noncomputable def boundaryChart (x : (𝓡∂ (n + 1)).boundary M) :
    OpenPartialHomeomorph ((𝓡∂ (n + 1)).boundary M) (EuclideanSpace ℝ (Fin n)) :=
  _root_.boundaryChart x

/-- `∂M` is a charted space modeled on `ℝⁿ` (chart structure; smoothness of the
transitions is `boundaryIsManifold`). -/
noncomputable def boundaryChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary M) :=
  _root_.boundaryChartedSpace

end Charts

/-! ### Smooth structure on the boundary (the main result) -/

section SmoothStructure
variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) k M] [hk : Fact (1 ≤ k)]

/-- **Main result.** The boundary `∂M` of a Cᵏ manifold-with-boundary (`1 ≤ k`) is
itself a Cᵏ manifold (boundary chart transitions are `ContDiffOn ℝ k`): a genuine
`IsManifold` instance, modeled on `ℝⁿ` (boundaryless). The only smoothness
assumption is `[IsManifold (𝓡∂ (n+1)) k M] + [Fact (1 ≤ k)]`; the C¹ structure the
chart construction needs is materialized in the type via `IsManifold.of_le hk.out`. -/
noncomputable def boundaryIsManifold :
    letI : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le hk.out
    IsManifold (𝓡 n) k ((𝓡∂ (n + 1)).boundary M) :=
  _root_.boundaryIsManifold

end SmoothStructure

end BoundarySmoothSpec
