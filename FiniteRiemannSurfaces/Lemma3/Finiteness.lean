/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà, The Tau Ceti contributors
-/
module

public import FiniteRiemannSurfaces.Lemma3.Restriction
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Map
public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.Bergman.Lifting
public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.DolbeaultGluing
public import TauCeti.Analysis.Fredholm.Schwartz
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Leray
public import TauCeti.Geometry.Manifold.CoordinateBall
public import TauCeti.Topology.Sheaves.Leray.Colimit

/-!
# Finiteness of `H¹(X, 𝒪(D))` and Riemann-Roch (Lemma 3)

The facts of Tau Ceti about the cohomology of divisor sheaves that depend on
`TauCeti.BergmanSpace.restrict`, proved again with the restriction of
`FiniteRiemannSurfaces.Lemma3.Restriction`, for the structure sheaf only.

Adapted from Tau Ceti (Apache 2.0), files
`TauCeti/Analysis/Complex/RiemannSurface/Cohomology/Bergman/Finiteness.lean`,
`TauCeti/Analysis/Complex/RiemannSurface/Cohomology/FiniteDimensional.lean`,
`TauCeti/Analysis/Complex/RiemannSurface/Divisor/Cohomology/Basic.lean`,
`TauCeti/Analysis/Complex/RiemannSurface/Divisor/Cohomology/Map.lean` and
`TauCeti/Analysis/Complex/RiemannSurface/Divisor/RiemannRoch.lean`, because the Lean kernel
needs more than 8 GB to check the restriction map on which the originals depend.
-/

@[expose] public section

open CategoryTheory Metric Opposite Set TopologicalSpace TauCeti TauCeti.RiemannSurface
  TauCeti.RiemannSurface.ChartBergman TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped ContDiff ENNReal Manifold

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X]

section Nested

variable {ι : Type} [Finite ι] {e : ι → OpenPartialHomeomorph X ℂ} {W W' W'' : ι → Opens X}
  {c : ι → ℂ} {R : ι → ℝ≥0∞}

/-- Finitely many square-integrable cocycles on `W'` span every holomorphic cocycle on the
smaller cover `W''`, up to holomorphic coboundaries. -/
private theorem exists_finset_forall_cocycle_eq
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hW : ∀ i, (W i : Set X) ⊆ (e i).source)
    (hR : ∀ i, eball (c i) (R i) ⊆ (e i).target)
    (hKW : ∀ i, IsCompact (closure (W i : Set X)))
    (hWU : ∀ i, closure (W i : Set X) ⊆ (e i).source ∩ e i ⁻¹' eball (c i) (R i))
    (hW'W : ∀ i, closure (W' i : Set X) ⊆ W i)
    (hIW : ∀ i, closure (W'' i : Set X) ⊆ W' i) (hcov : IsOpenCover W'')
    (hW' : ∀ i, (W' i : Set X) ⊆ (e i).source) :
    ∃ s : Finset (cocycles₁ 1 hW'),
      ∀ ζ : ι → ι → X → ℂ, (∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ζ i j) (W'' i ⊓ W'' j)) →
        (∀ i j k, ∀ x ∈ W'' i ⊓ W'' j ⊓ W'' k, ζ i j x + ζ j k x = ζ i k x) →
        ∃ b ∈ Submodule.span ℂ (s : Set (cocycles₁ 1 hW')),
          ∃ η : ι → X → ℂ, (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (η i) (W'' i)) ∧
            ∀ i j, ∀ x ∈ W'' i ⊓ W'' j,
              ζ i j x = WeightedBergmanSpace.representative (b.val i j) (e i x) +
                η j x - η i x := by
  have h' (i : ι) : W' i ≤ W i := subset_closure.trans (hW'W i)
  have h'' (i : ι) : W'' i ≤ W' i := subset_closure.trans (hIW i)
  have hcov' : IsOpenCover W' :=
    IsOpenCover.mk (top_unique (hcov.iSup_eq_top ▸ iSup_mono h''))
  have hKW' (i : ι) : IsCompact (closure (W' i : Set X)) :=
    (hKW i).of_isClosed_subset isClosed_closure ((hW'W i).trans subset_closure)
  have hK : IsCompactOperator
      ((restrictCocycles hW hKW' hW'W hW').comp (outerProjection 1 hW h' h'')) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (isCompactOperator_restrictCocycles hW hKW' hW'W hW').comp_clm _
  have := Fintype.ofFinite ι
  -- Explicit instances: instance search through these imported subtypes does not unify.
  have : CompleteSpace (compatibleTriples 1 hW h' h'') :=
    completeSpace_compatibleTriples 1 hW h' h''
  have : CompleteSpace (cocycles₁ 1 hW') := completeSpace_cocycles₁ 1 _
  obtain ⟨s, hs⟩ :=
    ContinuousLinearMap.exists_finset_forall_eq_add_sub_of_surjective_of_isCompactOperator (𝕜 := ℂ)
      (E := compatibleTriples 1 hW h' h'') (F := cocycles₁ 1 hW')
      (middleProjection 1 hW h' h'')
      ((restrictCocycles hW hKW' hW'W hW').comp (outerProjection 1 hW h' h''))
      (middleProjection_surjective 1 he hW h' hR (fun _ ↦ rfl) hKW hWU hcov' hIW
        (fun _ _ ↦ mdifferentiableOn_const) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ one_mul 1)) hK
  refine ⟨s, fun ζ hζ hζc ↦ ?_⟩
  -- Extend `ζ` to a holomorphic cocycle `ζ'` on the discs, up to a coboundary on `W''`.
  obtain ⟨ζ', η₀, hζ', hζ'c, hη₀, hζη₀, -⟩ :=
    exists_mdifferentiableOn_cocycle_eq_add_smul_sub_of_chart_eball (ψ := 1) (ξ := ζ)
      (U := fun i ↦ (e i).source ∩ e i ⁻¹' eball (c i) (R i)) he hR (fun _ ↦ rfl)
      (V := fun i ↦ (W'' i : Set X)) (fun i ↦ (W'' i).isOpen)
      (fun i x hx ↦ hWU i (subset_closure (h' i (h'' i hx)))) hcov.iSup_set_eq_univ
      (fun _ _ ↦ mdifferentiableOn_const) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ one_mul 1) hζ
      (fun i j k x hx ↦ by simpa using hζc i j k x hx)
  obtain ⟨Z, hZc, hZ⟩ := exists_cocycle_representative_eq 1 he hKW'
    (fun i ↦ (hW'W i).trans (subset_closure.trans (hWU i))) (fun i ↦ (hW'W i).trans (hW i))
    ζ' hζ' hζ'c
  obtain ⟨b, hb, t, ht⟩ := hs ⟨Z, hZc⟩
  obtain ⟨-, -, ht'⟩ := (mem_compatibleTriples_iff 1 hW h' h'').mp t.property
  refine ⟨b, hb, fun i ↦ WeightedBergmanSpace.representative (t.val.2.2 i) ∘ e i - η₀ i,
    fun i ↦ ?_, fun i j x hx ↦ ?_⟩
  · exact (mdifferentiableOn_representative_comp_chart (he i)
      (fun x hx ↦ hW i (h' i (h'' i hx))) (t.val.2.2 i)).sub (hη₀ i)
  · have hz := (e i).map_mem_imageOpens (hW i (h' i (h'' i hx.1))) (V := W' i ⊓ W' j)
      ⟨h'' i hx.1, h'' j hx.2⟩
    have htt : WeightedBergmanSpace.representative (Z i j) (e i x) =
        WeightedBergmanSpace.representative (b.val i j) (e i x) +
          (WeightedBergmanSpace.representative (t.val.2.2 j) (e j x) -
            WeightedBergmanSpace.representative (t.val.2.2 i) (e i x)) := by
      have h := congrArg (fun v : cocycles₁ 1 hW' ↦
        WeightedBergmanSpace.representative (v.val i j) (e i x)) ht
      simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply,
        ContinuousLinearMap.comp_apply] at h
      rw [WeightedBergmanSpace.representative_add _ _ hz,
        WeightedBergmanSpace.representative_sub _ _ hz, coe_middleProjection,
        representative_restrictCocycles _ _ _ _ _ _ _ hz, coe_outerProjection,
        ht' i j x hx, Pi.one_apply, Pi.one_apply, Pi.one_apply, one_mul] at h
      linear_combination h
    have hZx := hZ i j x ⟨h'' i hx.1, h'' j hx.2⟩
    have hζx := hζη₀ i j x hx
    simp only [Pi.sub_apply, Function.comp_apply, Pi.one_apply, one_smul] at hζx ⊢
    linear_combination htt - hZx - hζx

/-- The degree one Čech cohomology of the structure sheaf on the innermost cover is finitely
generated. -/
private theorem finite_homology_one
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hR : ∀ i, eball (c i) (R i) ⊆ (e i).target)
    (hKW : ∀ i, IsCompact (closure (W i : Set X)))
    (hWU : ∀ i, closure (W i : Set X) ⊆ (e i).source ∩ e i ⁻¹' eball (c i) (R i))
    (hW'W : ∀ i, closure (W' i : Set X) ⊆ W i)
    (hIW : ∀ i, closure (W'' i : Set X) ⊆ W' i) (hcov : IsOpenCover W'') :
    Module.Finite ℂ (((cechComplexFunctor (C := Opens (TopCat.of X)) W'').obj
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj).homology 1) := by
  classical
  have hW (i : ι) : (W i : Set X) ⊆ (e i).source :=
    subset_closure.trans ((hWU i).trans inter_subset_left)
  have h' (i : ι) : W' i ≤ W i := subset_closure.trans (hW'W i)
  have h'' (i : ι) : W'' i ≤ W' i := subset_closure.trans (hIW i)
  have hW' := subset_source_of_le hW h'
  obtain ⟨s, hs⟩ := exists_finset_forall_cocycle_eq he hW hR hKW hWU hW'W hIW hcov hW'
  -- Restrict the sections of a square-integrable cocycle on `W'` to `W''`.
  let ρ : ((i j : ι) → (holomorphicStructureSheafModules 𝓘(ℂ) X).obj.obj (op (W' i ⊓ W' j)))
      →ₗ[ℂ] ((i j : ι) →
        (holomorphicStructureSheafModules 𝓘(ℂ) X).obj.obj (op (W'' i ⊓ W'' j))) :=
    LinearMap.piMap fun i ↦ LinearMap.piMap fun j ↦
      ((holomorphicStructureSheafModules 𝓘(ℂ) X).obj.map
        (homOfLE (inf_le_inf (h'' i) (h'' j))).op).hom
  let Ψ := ρ ∘ₗ toSections₁ he hW' ∘ₗ (cocycles₁ 1 hW').subtype
  have hΨ (ξ : cocycles₁ 1 hW') (i j : ι) (x : ↥(W'' i ⊓ W'' j)) :
      Ψ ξ i j x = WeightedBergmanSpace.representative (ξ.val i j) (e i x) := by
    change (holomorphicStructureSheafModules 𝓘(ℂ) X).obj.map
      (homOfLE (inf_le_inf (h'' i) (h'' j))).op (toSections₁ he hW' ξ.val i j) x = _
    rw [holomorphicStructureSheafModules.map_apply, toSections₁_apply]
  have hΨc (ξ : cocycles₁ 1 hW') :
      Ψ ξ ∈ CechOne.cocycles₁ (holomorphicStructureSheafModules 𝓘(ℂ) X).obj W'' := by
    refine (CechOne.mem_cocycles₁_iff _ _).2 fun i j k ↦ ?_
    refine holomorphicStructureSheafModules.ext_iff.2 fun x ↦ ?_
    have hx := x.property
    simp only [holomorphicStructureSheafModules.add_apply,
      holomorphicStructureSheafModules.sub_apply, holomorphicStructureSheafModules.map_apply,
      holomorphicStructureSheafModules.zero_apply, hΨ]
    have h := (mem_cocycles₁_iff 1 hW').1 ξ.property i j k x.val
      ⟨⟨h'' i hx.1.1, h'' j hx.1.2⟩, h'' k hx.2⟩
    rw [Pi.one_apply, Pi.one_apply, Pi.one_apply, one_mul] at h
    exact h
  let Φ := LinearMap.codRestrict
    (CechOne.cocycles₁ (holomorphicStructureSheafModules 𝓘(ℂ) X).obj W'') Ψ hΨc
  let Fh := CechOne.toHomology (holomorphicStructureSheafModules 𝓘(ℂ) X).obj W'' ∘ₗ Φ
  refine ⟨⟨s.image Fh, eq_top_iff.2 fun y _ ↦ ?_⟩⟩
  obtain ⟨z, rfl⟩ :=
    CechOne.toHomology_surjective (holomorphicStructureSheafModules 𝓘(ℂ) X).obj W'' y
  let ζ : ι → ι → X → ℂ := fun i j x ↦ if hx : x ∈ W'' i ⊓ W'' j then z.val i j ⟨x, hx⟩ else 0
  have hζ_eq (i j : ι) (x : ↥(W'' i ⊓ W'' j)) : ζ i j x = z.val i j x :=
    dite_eq_left x.property
  have hζ (i j : ι) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ζ i j) (W'' i ⊓ W'' j) := fun x hx ↦ by
    have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y : ↥(W'' i ⊓ W'' j) ↦ ζ i j y) ⟨x, hx⟩ :=
      (holomorphicStructureSheafModules.contMDiff (z.val i j) ⟨x, hx⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (hζ_eq i j))
    exact ((contMDiffAt_subtype_iff.1 hc).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hζc (i j k : ι) (x : X) (hx : x ∈ W'' i ⊓ W'' j ⊓ W'' k) :
      ζ i j x + ζ j k x = ζ i k x := by
    have h := congrArg (fun t ↦ t ⟨x, hx⟩) ((CechOne.mem_cocycles₁_iff _ _).1 z.property i j k)
    simp only [holomorphicStructureSheafModules.add_apply,
      holomorphicStructureSheafModules.sub_apply, holomorphicStructureSheafModules.map_apply,
      holomorphicStructureSheafModules.zero_apply] at h
    rw [hζ_eq i j ⟨x, hx.1⟩, hζ_eq j k ⟨x, hx.1.2, hx.2⟩, hζ_eq i k ⟨x, hx.1.1, hx.2⟩]
    linear_combination h
  obtain ⟨b, hb, η, hη, hζη⟩ := hs ζ hζ hζc
  -- `z` and the realization of `b` differ by the coboundary of `η`.
  have hηs (i : ι) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun x : W'' i ↦ η i x) := fun x ↦
    contMDiffAt_subtype_iff.2 (((hη i).contMDiffOn (W'' i).isOpen).contMDiffAt
      ((W'' i).isOpen.mem_nhds x.property))
  have hzb : CechOne.toHomology (holomorphicStructureSheafModules 𝓘(ℂ) X).obj W'' z = Fh b := by
    refine (CechOne.toHomology_eq_iff (holomorphicStructureSheafModules 𝓘(ℂ) X).obj W'' z
      (Φ b)).2 ⟨fun i ↦ holomorphicStructureSheafModules.ofContMDiff _ (hηs i), ?_⟩
    funext i j
    refine holomorphicStructureSheafModules.ext_iff.2 fun x ↦ ?_
    have h := hζη i j x x.property
    rw [hζ_eq, ← hΨ] at h
    simp only [CechOne.d₀₁_apply, Pi.sub_apply, holomorphicStructureSheafModules.sub_apply,
      holomorphicStructureSheafModules.map_apply,
      holomorphicStructureSheafModules.ofContMDiff_apply]
    change η j x - η i x = z.val i j x - Ψ b i j x
    linear_combination -h
  rw [hzb, Finset.coe_image, Submodule.span_image]
  exact Submodule.mem_map_of_mem hb

end Nested

/-- `H¹(X, 𝒪)` is finite-dimensional on a compact Riemann surface. -/
theorem finiteDimensional_cechCohomology_one_structureSheaf :
    FiniteDimensional ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) := by
  obtain ⟨ι, _, e, c, r, hatlas, hr, hK, -, hcov⟩ :=
    exists_finite_preimageBall_cover (H := ℂ) (X := X) 8 (κ := Unit) (V := fun _ ↦ ⊤)
      (.mk (iSup_const))
  have he (i : ι) : e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.subset_maximalAtlas (hatlas i)
  have hsmall (i : ι) (a : ℝ) (ha : a ≤ 8) : closedBall (c i) (a * r i) ⊆ (e i).target :=
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right ha (hr i).le)).trans (hK i)
  have hlt (i : ι) {a b : ℝ} (hab : a < b) : a * r i < b * r i :=
    mul_lt_mul_of_pos_right hab (hr i)
  have hfin := finite_homology_one (e := e) (c := c) he
    (W := fun i ↦ (e i).preimageBall (c i) (4 * r i))
    (W' := fun i ↦ (e i).preimageBall (c i) (2 * r i))
    (W'' := fun i ↦ (e i).preimageBall (c i) (r i)) (R := fun i ↦ .ofReal (8 * r i))
    (fun i ↦ by rw [eball_ofReal]; exact ball_subset_closedBall.trans (hK i))
    (fun i ↦ (e i).isCompact_closure_preimageBall (hsmall i 4 (by norm_num)))
    (fun i ↦ by
      rw [eball_ofReal, ← OpenPartialHomeomorph.coe_preimageBall]
      exact (e i).closure_preimageBall_subset (hsmall i 4 (by norm_num)) (hlt i (by norm_num)))
    (fun i ↦ (e i).closure_preimageBall_subset (hsmall i 2 (by norm_num)) (hlt i (by norm_num)))
    (fun i ↦ by
      have h := (e i).closure_preimageBall_subset (r := 1 * r i) (s := 2 * r i)
        (hsmall i 1 (by norm_num)) (hlt i (by norm_num))
      rwa [one_mul] at h)
    (.mk hcov)
  refine (Sheaf.finite_cechCohomology_one_iff_finite_homology_cechComplex _
    (fun V hV ↦ exists_finite_cover_subsingleton_H'_one_holomorphicStructureSheafModules V hV)
    (fun i ↦ (e i).preimageBall (c i) (r i)) hcov fun i ↦ ?_).2 hfin
  have hT : eball (c i) (.ofReal (r i)) ⊆ (e i).target := by
    have h := ball_subset_closedBall.trans (hsmall i 1 (by norm_num))
    rwa [one_mul, ← eball_ofReal] at h
  have hB : (e i).preimageBall (c i) (r i) =
      ⟨(e i).source ∩ e i ⁻¹' eball (c i) (.ofReal (r i)),
        (e i).isOpen_inter_preimage isOpen_eball⟩ := by
    ext x
    rw [SetLike.mem_coe, OpenPartialHomeomorph.mem_preimageBall, Opens.coe_mk, eball_ofReal]
    rfl
  rw [hB]
  exact subsingleton_H'_one_holomorphicStructureSheafModules_chart_eball (he i) hT

section Divisor

variable [ConnectedSpace X]

/-- `H¹(X, 𝒪(D))` is finite-dimensional for every divisor `D`.  It has high priority so that it
is used instead of the instance of Tau Ceti. -/
instance (priority := high) finiteDimensional_divisorCechCohomology_one (D : WeilDivisor X) :
    FiniteDimensional ℂ (divisorCechCohomology D 1) :=
  (finiteDimensional_divisorCechCohomology_one_iff D 0).mpr
    ((finiteDimensional_divisorCechCohomology_zero_iff 1).mpr
      finiteDimensional_cechCohomology_one_structureSheaf)

omit [ConnectedSpace X] in
/-- `h¹` does not increase when the divisor increases. -/
theorem finrank_divisorCechCohomology_one_le_of_le {D E : WeilDivisor X} (h : D ≤ E) :
    Module.finrank ℂ (divisorCechCohomology E 1) ≤ Module.finrank ℂ (divisorCechCohomology D 1) :=
  LinearMap.finrank_le_finrank_of_surjective (divisorCechCohomologyMapOfLE_one_surjective h)

/-- Adding a point to a divisor raises `h⁰ - h¹` by one. -/
private theorem finrank_pointTwist_euler_characteristic (D : WeilDivisor X) (x : X) :
    (Module.finrank ℂ ((divisorSheaf (D + WeilDivisor.ofPoint x)).obj.obj (op ⊤)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology (D + WeilDivisor.ofPoint x) 1) =
      (Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology D 1) + 1 := by
  classical
  have hS := ShortComplex.shortExact_of_iso (pointTwistSequenceIso D x)
    (pointTwistSequence_shortExact D x)
  rw [hS.finrank_euler_characteristic,
    show Module.finrank ℂ (ModuleCat.of ℂ (ULift ℂ)) = 1 from
      finrank_ulift.trans (Module.finrank_self ℂ), Nat.cast_one]

/-- Riemann-Roch: `h⁰(D) - h¹(D) = deg D + 1 - g`. -/
theorem finrank_divisorSheaf_euler_characteristic (D : WeilDivisor X) :
    (Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology D 1) =
      WeilDivisor.degree D + 1 - analyticGenus X := by
  refine WeilDivisor.induction_add_ofPoint (P := fun D : WeilDivisor X ↦
    (Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology D 1) =
      WeilDivisor.degree D + 1 - analyticGenus X) ?_ (fun D x ↦ ?_) D
  · rw [finrank_divisorSheaf_zero, analyticGenus_eq_finrank_divisorCechCohomology]
    simp
  · rw [finrank_pointTwist_euler_characteristic, map_add, WeilDivisor.degree_ofPoint]
    constructor <;> intro h <;> linarith

end Divisor

end FRS
