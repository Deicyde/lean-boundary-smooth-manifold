import GeometricAnalysis.BoundarySmooth

/-!
# SpecCheck — drift guard for `GeometricAnalysis.Spec`

Each `example` below restates a key signature from `Spec.lean` and discharges it
**by delegating to the real declaration** in `BoundarySmooth.lean`. If a real
signature ever changes (extra hypothesis, weaker conclusion, renamed instance,
…), the corresponding delegation stops type-checking and `lake build` fails —
forcing `Spec.lean` to be brought back in sync. This is the compiler-enforced
guarantee that the spec cannot silently drift from the proofs.
-/

open Manifold

namespace BoundarySmoothSpecCheck

example (n : ℕ) :
    {x : EuclideanSpace ℝ (Fin (n + 1)) // x 0 = 0} ≃ₜ EuclideanSpace ℝ (Fin n) :=
  boundaryHomeomorph n

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) ⊤ M]

example
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M)
    (x : M) (hxs : x ∈ e.source)
    (hxb : (modelWithCornersEuclideanHalfSpace (n + 1)).IsBoundaryPoint x) :
    ((modelWithCornersEuclideanHalfSpace (n + 1)) (e x)) 0 = 0 :=
  smooth_boundary_invariant e he x hxs hxb

example
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M)
    (p : M) (hps : p ∈ e.source)
    (h0 : ((modelWithCornersEuclideanHalfSpace (n + 1)) (e p)) 0 = 0) :
    (modelWithCornersEuclideanHalfSpace (n + 1)).IsBoundaryPoint p :=
  isBoundaryPoint_of_chart_coord_zero e he p hps h0

example
    (x y : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary M)
    (hy : (y : M) ∈ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (x : M)).source) :
    ((extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (x : M)) (y : M)) 0 = 0 :=
  extChartAt_boundary_coord_zero x y hy

noncomputable example
    (x : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary M) :
    OpenPartialHomeomorph
      ((modelWithCornersEuclideanHalfSpace (n + 1)).boundary M)
      (EuclideanSpace ℝ (Fin n)) :=
  boundaryChart x

noncomputable example :
    ChartedSpace (EuclideanSpace ℝ (Fin n))
      ((modelWithCornersEuclideanHalfSpace (n + 1)).boundary M) :=
  boundaryChartedSpace

end BoundarySmoothSpecCheck
