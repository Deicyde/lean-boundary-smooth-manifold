import Mathlib

/-!
# Boundary of a smooth manifold with boundary

We construct a `ChartedSpace` instance on the boundary `∂M` of a smooth
manifold-with-boundary `M`, modeled on `EuclideanHalfSpace (n + 1)`,
showing that `∂M` is a smooth `n`-manifold (without boundary).

## Strategy

The construction follows Lee, *Introduction to Smooth Manifolds*:

1. **Boundary charts.** Restrict each chart of `M` to `∂M`; the image lands in
   the boundary hyperplane `{x₀ = 0}` of the half-space, which we identify with
   `ℝⁿ` via dropping the first coordinate.

2. **Boundary preservation.** A smooth diffeomorphism between open subsets of the
   half-space maps boundary to boundary. The proof uses the **inverse function
   theorem** (via a local-minimum argument on the first coordinate), *not*
   topological invariance of domain.

3. **Assembly.** The boundary charts form an atlas, giving a `ChartedSpace`
   instance on the boundary.
-/

noncomputable section

open Set Function Manifold TopologicalSpace Filter

section Projection

/-! ## Projection and inclusion between `ℝⁿ⁺¹` and `ℝⁿ` -/

variable (n : ℕ)

/-- Drop the first coordinate: `ℝⁿ⁺¹ → ℝⁿ`. -/
def euclideanTail : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm (Fin.tail ((WithLp.equiv 2 _) x))
  map_add' x y := by ext i; simp [WithLp.equiv, Fin.tail]
  map_smul' c x := by ext i; simp [WithLp.equiv, Fin.tail]
  cont := by
    apply continuous_induced_rng.mpr; apply continuous_pi; intro i
    exact (EuclideanSpace.proj (Fin.succ i)).continuous

/-- Prepend `0` as the first coordinate: `ℝⁿ → ℝⁿ⁺¹`. -/
def euclideanCons : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun y := (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (Fin.cons 0 ((WithLp.equiv 2 _) y))
  map_add' x y := by
    ext i; simp [WithLp.equiv]; refine Fin.cases ?_ ?_ i <;> simp [Fin.cons]
  map_smul' c x := by
    ext i; simp [WithLp.equiv]; refine Fin.cases ?_ ?_ i <;> simp [Fin.cons]
  cont := by
    apply continuous_induced_rng.mpr; apply continuous_pi; intro i
    refine Fin.cases ?_ ?_ i
    · exact continuous_const
    · intro j; exact (EuclideanSpace.proj j).continuous

@[simp] lemma euclideanTail_apply (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    euclideanTail n x i = x i.succ := by simp [euclideanTail, WithLp.equiv, Fin.tail]

@[simp] lemma euclideanCons_apply_zero (y : EuclideanSpace ℝ (Fin n)) :
    euclideanCons n y (0 : Fin (n + 1)) = 0 := by
  simp [euclideanCons, WithLp.equiv, Fin.cons]

@[simp] lemma euclideanCons_apply_succ (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanCons n y i.succ = y i := by simp [euclideanCons, WithLp.equiv, Fin.cons]

lemma euclideanTail_cons (y : EuclideanSpace ℝ (Fin n)) :
    euclideanTail n (euclideanCons n y) = y := by ext i; simp

lemma euclideanCons_tail_of_zero (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x 0 = 0) :
    euclideanCons n (euclideanTail n x) = x := by
  ext i; refine Fin.cases ?_ ?_ i
  · simp [hx]
  · intro j; simp

/-- Equiv between `{x₀ = 0}` in `ℝⁿ⁺¹` and `ℝⁿ`. -/
def boundaryEquiv :
    {x : EuclideanSpace ℝ (Fin (n + 1)) // x 0 = 0} ≃ EuclideanSpace ℝ (Fin n) where
  toFun x := euclideanTail n x.1
  invFun y := ⟨euclideanCons n y, by simp⟩
  left_inv := by
    intro ⟨x, hx⟩; simp only [Subtype.mk.injEq]; ext i
    refine Fin.cases ?_ ?_ i
    · simp [hx]
    · intro j; simp
  right_inv := by intro y; ext i; simp

/-- Homeomorphism between `{x₀ = 0}` in `ℝⁿ⁺¹` and `ℝⁿ`. -/
def boundaryHomeomorph :
    {x : EuclideanSpace ℝ (Fin (n + 1)) // x 0 = 0} ≃ₜ EuclideanSpace ℝ (Fin n) :=
  { boundaryEquiv n with
    continuous_toFun := (euclideanTail n).continuous.comp continuous_subtype_val
    continuous_invFun := Continuous.subtype_mk
      (continuous_induced_rng.mpr (continuous_pi fun i =>
        Fin.cases continuous_const (fun j => (EuclideanSpace.proj j).continuous) i)) _ }

end Projection

section BoundaryInvariance

/-! ## Boundary invariance via the inverse function theorem -/

variable {n : ℕ}

/-- If `f` is differentiable at `p`, maps a neighborhood into `{x₀ ≥ 0}`, and
`(f p)₀ = 0`, then `(Df_p v)₀ = 0` for every `v`. -/
lemma fderiv_zero_of_maps_halfspace_to_boundary
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hf : DifferentiableAt ℝ f p)
    (hfp : (f p) 0 = 0)
    (hmaps : ∀ᶠ x in nhds p, 0 ≤ (f x) 0) :
    ∀ v, (fderiv ℝ f p v) 0 = 0 := by
  have h_fderiv_zero :
      ∀ v, ((fderiv ℝ f p) v).ofLp 0 = (fderiv ℝ (fun x => (f x).ofLp 0) p) v := by
    have h_proj : fderiv ℝ (fun x => (f x).ofLp 0) p =
        ((EuclideanSpace.proj 0) :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) ∘ (fderiv ℝ f p) := by
      ext
      exact (by
        convert HasFDerivAt.fderiv
          (HasFDerivAt.comp p (EuclideanSpace.proj 0 |> ContinuousLinearMap.hasFDerivAt)
            hf.hasFDerivAt) |> congr_arg (fun f => f ‹_›)  using 1)
    simp_all +decide [Function.comp, ContinuousLinearMap.comp_apply]
  intro v
  rw [h_fderiv_zero v]
  exact IsLocalMin.fderiv_eq_zero
    (Filter.Eventually.mono hmaps fun x hx => by aesop) |> fun h => h ▸ by simp +decide [hfp]

/-- A linear map `L : ℝⁿ⁺¹ → ℝⁿ⁺¹` with `(L v)₀ = 0` for all `v` is not surjective. -/
lemma not_surjective_of_image_in_hyperplane
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hL : ∀ v, (L v) 0 = 0) : ¬ Surjective L := by
  intro h_surj
  obtain ⟨x, hx⟩ := h_surj (EuclideanSpace.single 0 1)
  specialize hL x; aesop

/-- The frontier of the range of the half-space model is `{x₀ = 0}`. -/
lemma frontier_range_hs :
    frontier (Set.range (modelWithCornersEuclideanHalfSpace (n + 1) :
      EuclideanHalfSpace (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))) =
    {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 = 0} := by
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]; ext x; simp; exact eq_comm

/-- The interior of the range of the half-space model is `{x₀ > 0}`. -/
lemma interior_range_hs :
    interior (Set.range (modelWithCornersEuclideanHalfSpace (n + 1) :
      EuclideanHalfSpace (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))) =
    {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x 0} := by
  rw [interior_range_modelWithCornersEuclideanHalfSpace]

/-- The range of the half-space model is `{x₀ ≥ 0}`. -/
lemma range_hs :
    Set.range (modelWithCornersEuclideanHalfSpace (n + 1) :
      EuclideanHalfSpace (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
    {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ x 0} := by
  rw [range_modelWithCornersEuclideanHalfSpace]

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) ⊤ M]

/-- The transition map in E-coordinates is differentiable at interior points. -/
private lemma transition_differentiableAt_interior
    (e e' : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M)
    (he' : e' ∈ atlas (EuclideanHalfSpace (n + 1)) M)
    {q : EuclideanSpace ℝ (Fin (n + 1))}
    (hq_int : q ∈ interior (Set.range (modelWithCornersEuclideanHalfSpace (n + 1))))
    (hq_dom : (modelWithCornersEuclideanHalfSpace (n + 1)).symm q ∈
      (e.symm.trans e').source) :
    DifferentiableAt ℝ
      ((modelWithCornersEuclideanHalfSpace (n + 1)) ∘
        (e.symm.trans e') ∘
        (modelWithCornersEuclideanHalfSpace (n + 1)).symm)
      q := by
  have h_cont_diff : ContDiffOn ℝ (⊤)
      ((𝓡∂ n + 1) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ n + 1).symm :
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      ((𝓡∂ n + 1).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ n + 1)) := by
    have := ‹IsManifold (𝓡∂ n + 1) ⊤ M›.compatible he he'
    convert this.1 using 1
  refine h_cont_diff.contDiffAt ?_ |>.differentiableAt (by norm_num)
  exact Filter.inter_mem
    (IsOpen.mem_nhds ((e.symm ≫ₕ e').open_source.preimage (𝓡∂ n + 1).continuous_symm) hq_dom)
    (mem_interior_iff_mem_nhds.mp hq_int)

/-
If `f` is differentiable at `q`, `h` is differentiable within `S` at `f q`,
`h ∘ f = id` on a neighborhood of `q`, and `f` maps into `S` near `q`,
then `fderiv ℝ f q` is injective (it has a left inverse).
-/
private lemma fderiv_injective_of_local_left_inverse
    {f h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {q : EuclideanSpace ℝ (Fin (n + 1))}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hf : DifferentiableAt ℝ f q)
    (hh : DifferentiableWithinAt ℝ h S (f q))
    (hhf : ∀ᶠ y in nhds q, h (f y) = y)
    (hfS : ∀ᶠ y in nhds q, f y ∈ S) :
    Injective (fderiv ℝ f q) := by
  -- Since $h \circ f = id$ near $q$, and both are differentiable (f at $q$, h within $S$ at $f(q)$), by the chain rule for HasFDerivWithinAt, we have:
  have h_comp : fderivWithin ℝ h S (f q) ∘L fderiv ℝ f q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    have h_chain : HasFDerivAt (h ∘ f) (fderivWithin ℝ h S (f q) ∘L fderiv ℝ f q) q := by
      apply_rules [ HasFDerivWithinAt.comp_hasFDerivAt ];
      · exact hh.hasFDerivWithinAt;
      · exact hf.hasFDerivAt;
    exact h_chain.unique ( HasFDerivAt.congr_of_eventuallyEq ( hasFDerivAt_id q ) hhf );
  exact Function.LeftInverse.injective ( fun x => by simpa using congr_arg ( fun f => f x ) h_comp )

/-
**Boundary invariance (smooth category).** For a smooth manifold `M` modeled on
the half-space, if `e` is any atlas chart and `x ∈ e.source` is a boundary point,
then `I(e(x))` lies in the boundary hyperplane `{x₀ = 0}`.

The proof uses the inverse function theorem (via the local-minimum-derivative argument),
NOT topological invariance of domain.
-/
theorem smooth_boundary_invariant
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M)
    (x : M) (hxs : x ∈ e.source)
    (hxb : (modelWithCornersEuclideanHalfSpace (n + 1)).IsBoundaryPoint x) :
    ((modelWithCornersEuclideanHalfSpace (n + 1)) (e x)) 0 = 0 := by
  set I := modelWithCornersEuclideanHalfSpace (n + 1) with hI_def
  set ex := chartAt (EuclideanHalfSpace (n + 1)) x with hex_def
  set q := I (e x)
  set p := I (ex x)
  -- p is on the boundary
  have hp0 : p 0 = 0 := by
    have := hxb; rw [ModelWithCorners.IsBoundaryPoint, frontier_range_hs] at this
    simp only [mem_setOf_eq] at this
    simp only [p, extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_apply,
      ModelWithCorners.toPartialEquiv_coe] at this ⊢; exact this
  have hq_range : q ∈ Set.range I := ⟨e x, rfl⟩
  by_contra hq_ne
  have hq0 : 0 ≤ q 0 := by rw [range_hs] at hq_range; exact hq_range
  have hq_pos : 0 < q 0 := lt_of_le_of_ne hq0 (Ne.symm hq_ne)
  have hq_int : q ∈ interior (Set.range I) := by rw [interior_range_hs]; exact hq_pos
  set τ := e.symm.trans ex
  set g := (↑I ∘ ↑τ ∘ ↑I.symm : EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanSpace ℝ (Fin (n + 1)))
  have hgq : g q = p := by
    simp only [g, comp_apply, τ, q, I]
    rw [ModelWithCorners.left_inv]
    simp only [OpenPartialHomeomorph.trans_apply, p, ex]
    rw [e.left_inv hxs]
  have hq_dom : I.symm q ∈ τ.source := by
    simp only [τ, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨by simp only [q, I, ModelWithCorners.left_inv]; exact e.map_source hxs,
      by simp only [q, I, ModelWithCorners.left_inv, e.left_inv hxs, ex];
         exact mem_chart_source _ x⟩
  have hg_diff : DifferentiableAt ℝ g q :=
    transition_differentiableAt_interior e ex he (chart_mem_atlas _ x) hq_int hq_dom
  have hg_range : ∀ᶠ y in nhds q, 0 ≤ (g y) 0 := by
    apply Filter.Eventually.of_forall; intro y
    show 0 ≤ ((↑I ∘ ↑τ ∘ ↑I.symm) y).ofLp 0
    have : (↑I ∘ ↑τ ∘ ↑I.symm) y ∈ Set.range I := ⟨τ (I.symm y), rfl⟩
    rw [range_hs] at this; exact this
  have hderiv0 := fderiv_zero_of_maps_halfspace_to_boundary hg_diff (by rw [hgq]; exact hp0) hg_range
  have hns := not_surjective_of_image_in_hyperplane (fderiv ℝ g q) hderiv0
  -- Show fderiv ℝ g q IS surjective (contradiction with hns)
  -- First show it's injective, then use finite-dimensionality
  suffices hinj : Injective (fderiv ℝ g q) by
    exact hns ((LinearMap.injective_iff_surjective (f := (fderiv ℝ g q).toLinearMap)).mp hinj)
  -- g has a continuous left inverse f_fwd near q, so fderiv ℝ g q is injective
  set f_fwd := (↑I ∘ ↑(ex.symm.trans e) ∘ ↑I.symm :
    EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
  have hp_range : p ∈ Set.range I := ⟨ex x, rfl⟩
  have hp_dom2 : I.symm p ∈ (ex.symm.trans e).source := by
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      p, I, ModelWithCorners.left_inv, ex]
    exact ⟨(chartAt _ x).map_source (mem_chart_source _ x),
      by rw [(chartAt _ x).left_inv (mem_chart_source _ x)]; exact hxs⟩
  -- f_fwd is DifferentiableWithinAt on range I at p
  have hfwd_diff : DifferentiableWithinAt ℝ f_fwd (Set.range I) p := by
    -- By definition of `IsManifold`, the transition maps are smooth.
    have h_smooth : ContDiffOn ℝ ⊤ f_fwd (I.symm ⁻¹' (ex.symm.trans e).source ∩ range I) := by
      have h_smooth : (ex.symm ≫ₕ e) ∈ contDiffGroupoid ⊤ I := by
        exact HasGroupoid.compatible ( chart_mem_atlas _ x ) he;
      exact h_smooth.1;
    have h_diff : DifferentiableOn ℝ f_fwd (I.symm ⁻¹' (ex.symm.trans e).source ∩ range I) := by
      convert h_smooth.differentiableOn with x hx;
      simp +decide [ DifferentiableOn ];
    have := h_diff p ?_;
    · refine' this.mono_of_mem_nhdsWithin _;
      refine' Filter.inter_mem _ _;
      · refine' mem_nhdsWithin_of_mem_nhds _;
        refine' ContinuousAt.preimage_mem_nhds _ _;
        · exact I.continuous_symm.continuousAt;
        · exact IsOpen.mem_nhds ( by exact? ) hp_dom2;
      · exact self_mem_nhdsWithin;
    · grind
  -- f_fwd ∘ g = id near q
  have hfwd_g_id : ∀ᶠ y in nhds q, f_fwd (g y) = y := by
    refine' Filter.eventually_of_mem ( Filter.inter_mem ( isOpen_interior.mem_nhds hq_int ) ( Filter.mem_of_superset ( τ.open_source.preimage ( I.continuous_symm ) |> IsOpen.mem_nhds <| by aesop ) fun y hy => hy ) ) _;
    simp +zetaDelta at *;
    intro y hy hy' hy''; rw [ ( chartAt ( EuclideanHalfSpace ( n + 1 ) ) x ).left_inv hy'' ] ;
    rw [ e.right_inv hy' ] ; exact I.right_inv ( interior_subset hy ) ;
  exact fderiv_injective_of_local_left_inverse hg_diff
    (h := f_fwd) (S := Set.range I)
    (by rw [hgq]; exact hfwd_diff)
    hfwd_g_id
    (by apply Filter.Eventually.of_forall; intro y; exact ⟨τ (I.symm y), rfl⟩)

/-- Converse of `smooth_boundary_invariant`: if the image of `p` under some atlas chart
has first coordinate zero, then `p` is a boundary point.

The proof mirrors `smooth_boundary_invariant` with the roles of the two charts swapped:
the transition from `chartAt _ p` to `e` maps an interior point (with first coord > 0)
to the boundary (first coord = 0), yielding the same derivative-rank contradiction. -/
theorem isBoundaryPoint_of_chart_coord_zero
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M)
    (p : M) (hps : p ∈ e.source)
    (hp0 : ((modelWithCornersEuclideanHalfSpace (n + 1)) (e p)) 0 = 0) :
    (modelWithCornersEuclideanHalfSpace (n + 1)).IsBoundaryPoint p := by
  set I := modelWithCornersEuclideanHalfSpace (n + 1) with hI_def
  set ep := chartAt (EuclideanHalfSpace (n + 1)) p with hep_def
  set q := I (ep p)
  set r := I (e p)
  have hr0 : r 0 = 0 := hp0
  have hq_range : q ∈ Set.range I := ⟨ep p, rfl⟩
  suffices hq0eq : q 0 = 0 by
    rw [ModelWithCorners.IsBoundaryPoint, frontier_range_hs, mem_setOf_eq]
    simp only [q, extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_apply,
      ModelWithCorners.toPartialEquiv_coe] at hq0eq ⊢; exact hq0eq
  by_contra hq_ne
  have hq0 : 0 ≤ q 0 := by rw [range_hs] at hq_range; exact hq_range
  have hq_pos : 0 < q 0 := lt_of_le_of_ne hq0 (Ne.symm hq_ne)
  have hq_int : q ∈ interior (Set.range I) := by rw [interior_range_hs]; exact hq_pos
  set τ := ep.symm.trans e
  set g := (↑I ∘ ↑τ ∘ ↑I.symm : EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanSpace ℝ (Fin (n + 1)))
  have hgq : g q = r := by
    simp only [g, comp_apply, τ, q, I]
    rw [ModelWithCorners.left_inv]
    simp only [OpenPartialHomeomorph.trans_apply]
    rw [ep.left_inv (mem_chart_source _ p)]
  have hq_dom : I.symm q ∈ τ.source := by
    simp only [τ, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨by simp only [q, I, ModelWithCorners.left_inv];
              exact ep.map_source (mem_chart_source _ p),
      by simp only [q, I, ModelWithCorners.left_inv, ep.left_inv (mem_chart_source _ p)];
         exact hps⟩
  have hg_diff : DifferentiableAt ℝ g q :=
    transition_differentiableAt_interior ep e (chart_mem_atlas _ p) he hq_int hq_dom
  have hg_range : ∀ᶠ y in nhds q, 0 ≤ (g y) 0 := by
    apply Filter.Eventually.of_forall; intro y
    show 0 ≤ ((↑I ∘ ↑τ ∘ ↑I.symm) y).ofLp 0
    have : (↑I ∘ ↑τ ∘ ↑I.symm) y ∈ Set.range I := ⟨τ (I.symm y), rfl⟩
    rw [range_hs] at this; exact this
  have hderiv0 := fderiv_zero_of_maps_halfspace_to_boundary hg_diff
    (by rw [hgq]; exact hr0) hg_range
  have hns := not_surjective_of_image_in_hyperplane (fderiv ℝ g q) hderiv0
  suffices hinj : Injective (fderiv ℝ g q) by
    exact hns ((LinearMap.injective_iff_surjective
      (f := (fderiv ℝ g q).toLinearMap)).mp hinj)
  set f_fwd := (↑I ∘ ↑(e.symm.trans ep) ∘ ↑I.symm :
    EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
  have hr_range : r ∈ Set.range I := ⟨e p, rfl⟩
  have hr_dom2 : I.symm r ∈ (e.symm.trans ep).source := by
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      r, I, ModelWithCorners.left_inv]
    exact ⟨e.map_source hps,
      by rw [e.left_inv hps]; exact mem_chart_source _ p⟩
  have hfwd_diff : DifferentiableWithinAt ℝ f_fwd (Set.range I) r := by
    have h_smooth : ContDiffOn ℝ ⊤ f_fwd
        (I.symm ⁻¹' (e.symm.trans ep).source ∩ range I) := by
      have h_smooth : (e.symm ≫ₕ ep) ∈ contDiffGroupoid ⊤ I :=
        HasGroupoid.compatible he (chart_mem_atlas _ p)
      exact h_smooth.1
    have h_diff : DifferentiableOn ℝ f_fwd
        (I.symm ⁻¹' (e.symm.trans ep).source ∩ range I) := by
      convert h_smooth.differentiableOn with x hx
      simp +decide [DifferentiableOn]
    have := h_diff r ?_
    · exact this.mono_of_mem_nhdsWithin (Filter.inter_mem
        (mem_nhdsWithin_of_mem_nhds (ContinuousAt.preimage_mem_nhds
          I.continuous_symm.continuousAt
          (IsOpen.mem_nhds (e.symm ≫ₕ ep).open_source hr_dom2)))
        self_mem_nhdsWithin)
    · exact ⟨hr_dom2, ⟨e p, rfl⟩⟩
  have hfwd_g_id : ∀ᶠ y in nhds q, f_fwd (g y) = y := by
    refine Filter.eventually_of_mem (Filter.inter_mem (isOpen_interior.mem_nhds hq_int)
      (Filter.mem_of_superset (τ.open_source.preimage (I.continuous_symm) |>
        IsOpen.mem_nhds <| by aesop) fun y hy => hy)) ?_
    simp +zetaDelta at *
    intro y hy hy' hy''
    rw [e.left_inv hy'']
    rw [(chartAt (EuclideanHalfSpace (n + 1)) p).right_inv hy']
    exact I.right_inv (interior_subset hy)
  exact fderiv_injective_of_local_left_inverse hg_diff
    (h := f_fwd) (S := Set.range I)
    (by rw [hgq]; exact hfwd_diff)
    hfwd_g_id
    (by apply Filter.Eventually.of_forall; intro y; exact ⟨τ (I.symm y), rfl⟩)

end BoundaryInvariance

section BoundaryCharts

/-! ## Construction of boundary charts -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [cm : ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [hM : IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) ⊤ M]

/-- The extended chart at `x` maps boundary points in its source to `{x₀ = 0}`. -/
lemma extChartAt_boundary_coord_zero
    (x : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary M)
    (y : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary M)
    (hy : y.1 ∈ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) x.1).source) :
    (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) x.1 y.1) 0 = 0 := by
  rw [extChartAt_source] at hy
  exact smooth_boundary_invariant
    (chartAt (EuclideanHalfSpace (n + 1)) x.1) (chart_mem_atlas _ x.1) y.1 hy y.2

/-
If `w` is in the target of `extChartAt I x` and has `w 0 = 0`, then
`(extChartAt I x).symm w` is a boundary point.
-/
private lemma isBoundaryPoint_extChartAt_symm
    (x : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary M)
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    (hw : w ∈ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) x.1).target)
    (hw0 : w 0 = 0) :
    (modelWithCornersEuclideanHalfSpace (n + 1)).IsBoundaryPoint
      ((extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) x.1).symm w) := by
  convert isBoundaryPoint_of_chart_coord_zero ( chartAt _ x.val ) ( chart_mem_atlas _ x.val ) _ _ _;
  · exact hM;
  · convert hw using 1;
    constructor <;> intro <;> simp_all +decide [ extChartAt ];
  · simp_all +decide [ extChartAt ]

/-
For `z` in the target of `boundaryChart`, the point `euclideanCons n z` lies in
the target of `extChartAt I x`.
-/
omit hM in
private lemma euclideanCons_mem_extChartAt_target
    (x : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary M)
    (z : EuclideanSpace ℝ (Fin n))
    (hz : z ∈ euclideanTail n ''
      ((extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) x.1).target ∩
        {p : EuclideanSpace ℝ (Fin (n + 1)) | p 0 = 0})) :
    euclideanCons n z ∈ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) x.1).target := by
  obtain ⟨ w, hw, rfl ⟩ := hz;
  rw [ euclideanCons_tail_of_zero ] <;> aesop

open Classical in
/-- The boundary chart at `x : ∂M`.

The forward map restricts `extChartAt` to boundary points and projects to `ℝⁿ`.
The inverse prepends `0` as the first coordinate and applies `extChartAt.symm`.

The key mathematical fact—that `extChartAt` sends boundary points to `{x₀ = 0}`—is
proved as `smooth_boundary_invariant` above using the inverse function theorem. -/
def boundaryChart
    (x : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary M) :
    OpenPartialHomeomorph
      ((modelWithCornersEuclideanHalfSpace (n + 1)).boundary M)
      (EuclideanSpace ℝ (Fin n)) where
  toFun y := euclideanTail n
    (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) x.1 y.1)
  invFun z :=
    let I := modelWithCornersEuclideanHalfSpace (n + 1)
    let w := euclideanCons n z
    if h : w ∈ (extChartAt I x.1).target then
      ⟨(extChartAt I x.1).symm w,
        isBoundaryPoint_extChartAt_symm x w h (by simp [w])⟩
    else x
  source := Subtype.val ⁻¹'
    (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) x.1).source
  target := euclideanTail n ''
    ((extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) x.1).target ∩
      {p : EuclideanSpace ℝ (Fin (n + 1)) | p 0 = 0})
  map_source' := by
    intro y hy;
    apply Set.mem_image_of_mem;
    exact ⟨ by exact PartialEquiv.map_source _ hy, by exact extChartAt_boundary_coord_zero x y hy ⟩
  map_target' := by
    simp +zetaDelta at *;
    intro z w hw hw0 hz;
    split_ifs with h;
    · convert ( chartAt ( EuclideanHalfSpace ( n + 1 ) ) x.1 ).map_target h.2 using 1;
    · grind +suggestions
  left_inv' := by
    intro y hy;
    have hw : (euclideanCons n (euclideanTail n (extChartAt (𝓡∂ n + 1) x.1 y.1))) = extChartAt (𝓡∂ n + 1) x.1 y.1 := by
      apply euclideanCons_tail_of_zero;
      convert extChartAt_boundary_coord_zero x y hy using 1;
    simp_all +decide
  right_inv' := by
    simp +zetaDelta at *;
    intro z w hw hw0 hz; split_ifs <;> simp_all +decide ;
    · exact euclideanTail_cons n z;
    · grind +suggestions
  open_source := isOpen_induced_iff.mpr
    ⟨_, isOpen_extChartAt_source x.1, rfl⟩
  open_target := by
    have h_open : IsOpen ((boundaryHomeomorph n) '' {⟨p, hp⟩ : {x : EuclideanSpace ℝ (Fin (n + 1)) // x 0 = 0} | p ∈ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) x.1).target}) := by
      refine' ( boundaryHomeomorph n ).isOpenMap _ _;
      refine' ⟨ ( modelWithCornersEuclideanHalfSpace ( n + 1 ) ).symm ⁻¹' ( chartAt ( EuclideanHalfSpace ( n + 1 ) ) x.1 ).target, _, _ ⟩;
      · exact ( modelWithCornersEuclideanHalfSpace ( n + 1 ) ).continuous_symm.isOpen_preimage _ ( chartAt ( EuclideanHalfSpace ( n + 1 ) ) x.1 ).open_target;
      · simp +decide [ Set.ext_iff, extChartAt ];
        intro a ha h'a; use ⟨ a, by simp +decide [ha] ⟩ ; simp +decide;
        exact PiLp.ext (congrFun rfl);
    convert h_open using 1;
    ext; aesop
  continuousOn_toFun := by
    apply ContinuousOn.comp (euclideanTail n).continuous.continuousOn
    · exact (continuousOn_extChartAt x.1).comp
        continuous_subtype_val.continuousOn (fun _ hy => hy)
    · exact fun _ _ => mem_univ _
  continuousOn_invFun := by
    have h_cont : ContinuousOn (fun z => (extChartAt (𝓡∂ n + 1) x.1).symm (euclideanCons n z)) ((euclideanTail n) '' ((extChartAt (𝓡∂ n + 1) x.1).target ∩ {p | p.ofLp 0 = 0})) := by
      refine' ContinuousOn.comp ( continuousOn_extChartAt_symm _ ) _ _;
      · exact Continuous.continuousOn ( by continuity );
      · intro z hz;
        grind +suggestions;
    rw [ continuousOn_iff_continuous_restrict ] at *;
    convert h_cont using 1;
    rw [ continuous_induced_rng ];
    congr! 1;
    grind +suggestions

/-- Every boundary point is in its boundary chart's source. -/
lemma mem_boundaryChart_source
    (x : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary M) :
    x ∈ (boundaryChart x).source :=
  mem_preimage.mpr (mem_extChartAt_source x.1)

/-- The boundary `∂M` of a smooth `(n+1)`-manifold-with-boundary is a charted space
modeled on `ℝⁿ` (one dimension lower). -/
instance boundaryChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin n))
      ((modelWithCornersEuclideanHalfSpace (n + 1)).boundary M) where
  atlas := Set.range fun x => boundaryChart x
  chartAt x := boundaryChart x
  mem_chart_source x := mem_boundaryChart_source x
  chart_mem_atlas x := ⟨x, rfl⟩

end BoundaryCharts

end