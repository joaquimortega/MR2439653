/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Defs
public import FiniteRiemannSurfaces.WeakLimits.Uniqueness
public import FiniteRiemannSurfaces.WeakLimits.Lemma10
public import FiniteRiemannSurfaces.WeakLimits.Theorem13
public import TauCeti.Geometry.Manifold.ContMDiff.Analytic

/-!
# Uniqueness sets, weak limits and sampling: Lemma 10, Theorems 13 and 9 (blueprint M12)

The definitions are in `WeakLimits/Defs.lean`, Lemma 10 in `WeakLimits/Lemma10.lean`, the
uniqueness property of sampling sets in `WeakLimits/Uniqueness.lean` and Theorem 13 in
`WeakLimits/Theorem13.lean`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate ContDiff

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-- **Lemma 14.** -/
theorem lemma14 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i))
    (φ₀ : ℂ → ℝ) (Λ₀ : Set ℂ) :
    IsWeakLimit S.carrier μ Λ φ₀ Λ₀ ↔
      ∃ i, IsWeakLimit (ball 0 1) (μ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) φ₀ Λ₀ := sorry

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] in
/-- The points of one funnel of a uniformly separated set are uniformly separated in the
coordinate of the end. -/
private theorem isUniformlySeparated_image_collar (hH : HasFunction (closure S.carrier))
    (hc : IsCompact (closure S.carrier)) (hs : IsUniformlySeparated S.carrier Λ)
    (i : Fin S.numEnds) {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) :
    IsUniformlySeparated (ball (0 : ℂ) 1) (S.collar i '' (Λ ∩ S.funnel i t)) := by
  obtain ⟨ε, hε, hdisj⟩ := hs
  obtain ⟨c, hc0, hdist⟩ := S.hypEDist_funnel hc hH i ht
  set δ := min c (c * ε)
  have hδ0 : 0 < δ := lt_min hc0 (mul_pos hc0 hε)
  refine ⟨δ, hδ0, ?_⟩
  rintro _ ⟨x, ⟨hxΛ, hxf⟩, rfl⟩ _ ⟨y, ⟨hyΛ, hyf⟩, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (h ▸ rfl)
  refine Set.disjoint_left.2 fun w hwx hwy ↦ ?_
  have hx1 : ‖S.collar i x‖ < 1 := hxf.2.2
  have hy1 : ‖S.collar i y‖ < 1 := hyf.2.2
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hwx.1
  have hdw : ∀ z : ℂ, ‖z‖ < 1 → w ∈ hypDisc (ball (0 : ℂ) 1) z δ →
      TauCeti.hyperbolicDist z w < δ / 2 := by
    intro z hz h
    have h1 := h.2
    rw [hypEDist_ball_zero_one hz hw1, ENNReal.ofReal_lt_ofReal_iff hδ0] at h1
    linarith
  have h1 := hdw _ hx1 hwx
  have h2 := hdw _ hy1 hwy
  have h3 : TauCeti.hyperbolicDist (S.collar i x) (S.collar i y) < δ := by
    have h4 := TauCeti.hyperbolicDist_triangle (z := S.collar i x) (u := w) (w := S.collar i y)
      (mem_ball_zero_iff.2 hx1) (mem_ball_zero_iff.2 hy1) (mem_ball_zero_iff.2 hw1)
    rw [TauCeti.hyperbolicDist_comm w] at h4
    linarith
  have hyS : y ∈ S.carrier := FiniteSurface.funnel_subset_carrier t hyf
  have hself : ∀ l ∈ S.carrier, l ∈ hypDisc S.carrier l ε := fun l hl ↦
    ⟨hl, by rw [hypEDist_self]; exact ENNReal.ofReal_pos.2 hε⟩
  have hfar : ENNReal.ofReal ε ≤ hypEDist S.carrier x y := by
    by_contra h'
    exact Set.disjoint_left.1 (hdisj hxΛ hyΛ hxy) ⟨hyS, not_le.1 h'⟩ (hself y hyS)
  have h5 := hfar.trans ((hdist x hxf y hyf).2 (h3.le.trans (min_le_left _ _)))
  have h6 : 0 ≤ c⁻¹ * TauCeti.hyperbolicDist (S.collar i x) (S.collar i y) :=
    mul_nonneg (inv_nonneg.2 hc0.le) (TauCeti.hyperbolicDist_nonneg _ _)
  rw [ENNReal.ofReal_le_ofReal_iff h6, le_inv_mul_iff₀ hc0] at h5
  exact h3.not_ge ((min_le_right _ _).trans h5)

/-- The point `(t + 1) / 2` of the annulus `t < ‖ζ‖ < 1`. -/
private theorem norm_midpoint_mem {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    t < ‖((((t + 1) / 2 : ℝ)) : ℂ)‖ ∧ ‖((((t + 1) / 2 : ℝ)) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  constructor <;> linarith

/-- A sampling set of a surface gives, in each end, a uniqueness set for the disc. -/
private theorem isUniquenessSet_disc_of_isSampling (h : IsGoodPair S φ μ)
    (hsam : IsSampling S.carrier φ Λ) (i : Fin S.numEnds) {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1)
    {φ' : ℂ → ℝ} {μ' : Measure ℂ} (h' : IsAssociatedWeight S i φ μ φ' μ') :
    IsUniquenessSet (ball 0 1) φ' (S.collar i '' (Λ ∩ S.funnel i t)) := by
  intro f hf h0 w hw
  have ht0 : 0 ≤ t := (S.inner_mem i).1.le.trans ht.1.le
  obtain ⟨C, hC⟩ := h'.abs_sub_le t ht
  have hfd : DifferentiableOn ℂ f (ball 0 1) := mdifferentiableOn_iff_differentiableOn.1 hf.1
  have hmaps : MapsTo (S.collar i) (S.funnel i t) (ball 0 1) := fun x hx ↦
    mem_ball_zero_iff.2 hx.2.2
  have hg : MemA (S.funnel i t) φ (f ∘ S.collar i) := by
    refine ⟨hf.1.comp (((contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
      one_ne_zero).mono fun x hx ↦ hx.1) hmaps, ?_⟩
    set M := (supNorm (ball (0 : ℂ) 1) φ' f).toReal
    have hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ * Real.exp (-φ' z) ≤ M := by
      intro z hz
      have h1 : ENNReal.ofReal (‖f z‖ * Real.exp (-φ' z)) ≤ supNorm (ball (0 : ℂ) 1) φ' f :=
        le_iSup₂ (f := fun y (_ : y ∈ ball (0 : ℂ) 1) ↦
          ENNReal.ofReal (‖f y‖ * Real.exp (-φ' y))) z hz
      exact (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1 h1
    refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (?_ :
      _ ≤ M * Real.exp C)) ENNReal.ofReal_lt_top
    have h1 : -φ x ≤ -φ' (S.collar i x) + C := by
      linarith [(abs_le.1 (hC x hx)).2]
    calc ‖f (S.collar i x)‖ * Real.exp (-φ x)
        ≤ ‖f (S.collar i x)‖ * (Real.exp (-φ' (S.collar i x)) * Real.exp C) := by
          rw [← Real.exp_add]
          gcongr
      _ = ‖f (S.collar i x)‖ * Real.exp (-φ' (S.collar i x)) * Real.exp C := by ring
      _ ≤ M * Real.exp C :=
          mul_le_mul_of_nonneg_right (hM _ (hmaps hx)) (Real.exp_pos _).le
  have hz := eq_zero_of_isSampling h hsam i ht hg fun l hl ↦ h0 _ ⟨l, hl, rfl⟩
  -- the function vanishes on an annulus, hence on the disc
  have hann : ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 → f ζ = 0 := by
    intro ζ h1 h2
    have hζ : ζ ∈ (S.collar i).target := by
      rw [S.collar_target i]
      exact ⟨ht.1.trans h1, h2.trans ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
    have h3 : (S.collar i).symm ζ ∈ S.funnel i t := by
      refine ⟨(S.collar i).map_target hζ, ?_⟩
      rw [(S.collar i).right_inv hζ]
      exact ⟨h1, h2⟩
    have := hz _ h3
    rwa [Function.comp_apply, (S.collar i).right_inv hζ] at this
  obtain ⟨m1, m2⟩ := norm_midpoint_mem ht0 ht.2
  have h0' : f =ᶠ[𝓝 ((((t + 1) / 2 : ℝ)) : ℂ)] 0 := by
    have hO : IsOpen {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hO.mem_nhds ⟨m1, m2⟩] with ζ hζ
    exact hann ζ hζ.1 hζ.2
  exact (hfd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (mem_ball_zero_iff.2 m2) h0' hw

omit [T2Space X] [BorelSpace X] in
/-- If the points of one end are a sampling set of the disc, then `Λ` is a uniqueness set of the
surface. -/
private theorem isUniquenessSet_of_isSampling_disc (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) {φ' : ℂ → ℝ} {μ' : Measure ℂ}
    (h' : IsAssociatedWeight S i φ μ φ' μ')
    (hsam : IsSampling (ball 0 1) φ' (S.collar i '' (Λ ∩ S.funnel i t))) :
    IsUniquenessSet S.carrier φ Λ := by
  intro f hf h0 x hx
  have ht0 : 0 ≤ t := (S.inner_mem i).1.le.trans ht.1.le
  obtain ⟨C, hC⟩ := h'.abs_sub_le t ht
  set P := unitDisc (S.inner i) (S.inner_mem i)
  have hgood : IsGoodPair P φ' μ' := isGoodPair_unitDisc (S.inner_mem i) h'.toIsDiscWeight
  have hPt : t ∈ Ioo (P.inner ⟨0, one_pos⟩) 1 := ht
  -- the function in the coordinate of the end
  have hψ : ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      ζ ∈ (S.collar i).target ∧ (S.collar i).symm ζ ∈ S.funnel i t := by
    intro ζ h1 h2
    have hζ : ζ ∈ (S.collar i).target := by
      rw [S.collar_target i]
      exact ⟨ht.1.trans h1, h2.trans ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
    refine ⟨hζ, (S.collar i).map_target hζ, ?_⟩
    rw [(S.collar i).right_inv hζ]
    exact ⟨h1, h2⟩
  have hPf : ∀ ζ ∈ P.funnel ⟨0, one_pos⟩ t, t < ‖ζ‖ ∧ ‖ζ‖ < 1 := fun ζ hζ ↦ hζ.2
  set g : ℂ → ℂ := f ∘ (S.collar i).symm with hg
  have hgmem : MemA (P.funnel ⟨0, one_pos⟩ t) φ' g := by
    refine ⟨mdifferentiableOn_iff_differentiableOn.2 fun ζ hζ ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hPf ζ hζ
      exact (differentiableAt_comp_symm (S.collar_mem i) S.isOpen_carrier hf.1 (hψ ζ h1 h2).1
        (FiniteSurface.funnel_subset_carrier t (hψ ζ h1 h2).2)).differentiableWithinAt
    set M := (supNorm S.carrier φ f).toReal
    have hM : ∀ y ∈ S.carrier, ‖f y‖ * Real.exp (-φ y) ≤ M := by
      intro y hy
      have h1 : ENNReal.ofReal (‖f y‖ * Real.exp (-φ y)) ≤ supNorm S.carrier φ f :=
        le_iSup₂ (f := fun z (_ : z ∈ S.carrier) ↦
          ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) y hy
      exact (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1 h1
    refine lt_of_le_of_lt (iSup₂_le fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (?_ :
      _ ≤ M * Real.exp C)) ENNReal.ofReal_lt_top
    obtain ⟨h1, h2⟩ := hPf ζ hζ
    obtain ⟨hζt, hζf⟩ := hψ ζ h1 h2
    have h3 := hC _ hζf
    rw [(S.collar i).right_inv hζt] at h3
    have h4 : -φ' ζ ≤ -φ ((S.collar i).symm ζ) + C := by linarith [(abs_le.1 h3).1]
    calc ‖f ((S.collar i).symm ζ)‖ * Real.exp (-φ' ζ)
        ≤ ‖f ((S.collar i).symm ζ)‖ *
            (Real.exp (-φ ((S.collar i).symm ζ)) * Real.exp C) := by
          rw [← Real.exp_add]
          gcongr
      _ = ‖f ((S.collar i).symm ζ)‖ * Real.exp (-φ ((S.collar i).symm ζ)) * Real.exp C := by
          ring
      _ ≤ M * Real.exp C := mul_le_mul_of_nonneg_right
          (hM _ (FiniteSurface.funnel_subset_carrier t hζf)) (Real.exp_pos _).le
  have hg0 := eq_zero_of_isSampling hgood hsam ⟨0, one_pos⟩ hPt hgmem fun l hl ↦ by
    obtain ⟨y, ⟨hyΛ, hyf⟩, rfl⟩ := hl.1
    rw [hg, Function.comp_apply, (S.collar i).left_inv hyf.1]
    exact h0 y hyΛ
  have hfun : ∀ y ∈ S.funnel i t, f y = 0 := by
    intro y hy
    have h1 : S.collar i y ∈ P.funnel ⟨0, one_pos⟩ t := by
      refine ⟨?_, hy.2⟩
      exact ⟨ht.1.trans hy.2.1,
        hy.2.2.trans ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
    have := hg0 _ h1
    rwa [hg, Function.comp_apply, (S.collar i).left_inv hy.1] at this
  -- the identity theorem
  have : IsManifold 𝓘(ℂ) ω X :=
    IsManifold.of_ne_zero (I := 𝓘(ℂ)) (m := 1) ω one_ne_zero inferInstance
  obtain ⟨m1, m2⟩ := norm_midpoint_mem ht0 ht.2
  obtain ⟨-, hx₀⟩ := hψ _ m1 m2
  have hopen : IsOpen (S.funnel i t) :=
    (S.collar i).isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have han : ∀ y ∈ S.carrier, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f y := fun y hy ↦ by
    set e := chartAt ℂ y
    have hye : y ∈ e.source := mem_chart_source ℂ y
    have hd : DifferentiableOn ℂ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' S.carrier) := fun w hw ↦
      (differentiableAt_comp_symm (IsManifold.chart_mem_maximalAtlas y) S.isOpen_carrier hf.1
        hw.1 hw.2).differentiableWithinAt
    have ha : AnalyticAt ℂ (f ∘ e.symm) (e y) :=
      hd.analyticAt ((e.isOpen_inter_preimage_symm S.isOpen_carrier).mem_nhds
        ⟨e.map_source hye, by rwa [mem_preimage, e.left_inv hye]⟩)
    refine contMDiffAt_iff.2
      ⟨hf.1.continuousOn.continuousAt (S.isOpen_carrier.mem_nhds hy), ?_⟩
    simpa [e, contDiffWithinAt_univ] using ha.contDiffAt
  refine TauCeti.eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt (g := 0) han
    (fun _ _ ↦ contMDiffAt_const) S.isConnected_carrier.isPreconnected
    (FiniteSurface.funnel_subset_carrier t hx₀) ?_ hx
  filter_upwards [hopen.mem_nhds hx₀] with y hy
  exact hfun y hy

/-- **Theorem 9.** -/
theorem theorem9 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsSampling S.carrier φ Λ ↔
      ∀ i, IsSampling (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) := by
  -- Theorem 13 on the disc of each end
  have hdisc : ∀ i, IsSampling (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) ↔
      IsUniquenessSet (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) ∧
        ∀ φ₀ Λ₀, IsWeakLimit (ball 0 1) (μ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) φ₀ Λ₀ →
          IsUniquenessSet (ball 0 1) φ₀ Λ₀ := by
    intro i
    refine theorem13 (S := unitDisc (S.inner i) (S.inner_mem i))
      (isGoodPair_unitDisc (S.inner_mem i) (h' i).toIsDiscWeight) ?_
      (isUniformlySeparated_image_collar h.hasFunction h.isCompact_closure hs i (ht i))
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    exact mem_ball_zero_iff.2 hx.2.2
  have hW := lemma14 h hΛ hs t ht φ' μ' h'
  constructor
  · intro hsam i
    have h13 := (theorem13 h hΛ hs).1 hsam
    exact (hdisc i).2 ⟨isUniquenessSet_disc_of_isSampling h hsam i (ht i) (h' i),
      fun φ₀ Λ₀ hlim ↦ h13.2 φ₀ Λ₀ ((hW φ₀ Λ₀).2 ⟨i, hlim⟩)⟩
  · intro hsam
    obtain ⟨i⟩ : Nonempty (Fin S.numEnds) := ⟨⟨0, S.numEnds_pos⟩⟩
    refine (theorem13 h hΛ hs).2 ⟨isUniquenessSet_of_isSampling_disc i (ht i)
      (h' i) (hsam i), fun φ₀ Λ₀ hlim ↦ ?_⟩
    obtain ⟨j, hj⟩ := (hW φ₀ Λ₀).1 hlim
    exact ((hdisc j).1 (hsam j)).2 φ₀ Λ₀ hj

end FRS
