/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Extension
public import FiniteRiemannSurfaces.Norms
public import FiniteRiemannSurfaces.Disc.SamplingAux
public import FiniteRiemannSurfaces.Density.Basic
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# The lemmas of Theorem 1 (blueprint M15)

Separation of sequences (L1), uniform discs (N4), the Lipschitz estimate on the surface (L2),
separation of interpolating sequences (L4) and separated sampling subsequences (L5).
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS

open Disc Density

/-! ### Injective discs as charts -/

section Charts

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- A holomorphic disc which is injective is an open map on the unit disc. -/
private theorem image_mem_nhds_of_injective_disc {V : Set X} {h : ℂ → X} (hh : IsDisc V h)
    (hi : InjOn h 𝔻) {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ 𝔻) {ζ : ℂ} (hζ : ζ ∈ U) :
    h '' U ∈ 𝓝 (h ζ) := by
  set e := chartAt ℂ (h ζ)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas _
  have hxe : h ζ ∈ e.source := mem_chart_source ℂ _
  set W := U ∩ h ⁻¹' e.source
  have hWo : IsOpen W :=
    (hh.1.continuousOn.mono hUD).isOpen_inter_preimage hU e.open_source
  have hζW : ζ ∈ W := ⟨hζ, hxe⟩
  have hd : DifferentiableOn ℂ (e ∘ h) W := fun w hw ↦
    (hh.differentiableAt_chart he (hUD hw.1) hw.2).differentiableWithinAt
  have hinj : InjOn (e ∘ h) W := fun a ha b hb hab ↦
    hi (hUD ha.1) (hUD hb.1) (e.injOn ha.2 hb.2 hab)
  have hne := TauCeti.deriv_ne_zero_of_injOn hd hWo hinj hζW
  have han : AnalyticAt ℂ (e ∘ h) ζ := hd.analyticAt (hWo.mem_nhds hζW)
  have heq : (e.symm ∘ (e ∘ h)) =ᶠ[𝓝 ζ] h := by
    filter_upwards [hWo.mem_nhds hζW] with w hw
    exact e.left_inv hw.2
  have hmap : map h (𝓝 ζ) = 𝓝 (h ζ) := by
    rw [← map_congr heq, ← map_map, han.hasStrictDerivAt.map_nhds_eq hne]
    exact (e.symm.map_nhds_eq (e.map_source hxe)).trans (congrArg 𝓝 (e.left_inv hxe))
  rw [← hmap]
  exact image_mem_map (hU.mem_nhds hζ)

/-- An injective holomorphic disc is the inverse of a chart of the maximal atlas. -/
private theorem exists_chart_of_injective_disc {V : Set X} {h : ℂ → X} (hh : IsDisc V h)
    (hi : InjOn h 𝔻) : ∃ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X,
      k.target = 𝔻 ∧ ⇑k.symm = h := by
  have hopen : IsOpenMap ((𝔻 : Set ℂ).domRestrict h) := by
    intro U hU
    have hU' : IsOpen (Subtype.val '' U) := isOpen_ball.isOpenMap_subtypeVal U hU
    have himg : (𝔻 : Set ℂ).domRestrict h '' U = h '' (Subtype.val '' U) := by
      rw [image_image]
      rfl
    rw [himg, isOpen_iff_mem_nhds]
    rintro _ ⟨ζ, hζ, rfl⟩
    exact image_mem_nhds_of_injective_disc hh hi hU' (Subtype.coe_image_subset _ _) hζ
  set H : OpenPartialHomeomorph ℂ X := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.toPartialEquiv h 𝔻) hh.1.continuousOn hopen isOpen_ball
  have hHs : H.source = 𝔻 := rfl
  refine ⟨H.symm, ?_, hHs, rfl⟩
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · refine MDifferentiableOn.contMDiffOn (fun y hy ↦ ?_) H.symm.open_source
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    set ζ := H.symm y
    have hζD : ζ ∈ 𝔻 := H.map_target hy
    have hyζ : h ζ = y := H.right_inv hy
    set e := chartAt ℂ y
    have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas _
    have hye : y ∈ e.source := mem_chart_source ℂ _
    set G := H.trans e
    have hζG : ζ ∈ G.source := by
      refine ⟨hζD, ?_⟩
      change h ζ ∈ e.source
      rw [hyζ]
      exact hye
    have hGζ : G ζ = e y := congrArg e hyζ
    have hey : e y ∈ G.target := hGζ ▸ G.map_source hζG
    have hGsymm : G.symm (e y) = ζ := by rw [← hGζ, G.left_inv hζG]
    have hd : DifferentiableOn ℂ G G.source := fun w hw ↦
      (hh.differentiableAt_chart he hw.1 hw.2).differentiableWithinAt
    have hne : deriv G ζ ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hd G.open_source G.injOn hζG
    have hder : HasDerivAt G (deriv G ζ) (G.symm (e y)) := by
      rw [hGsymm]
      exact (hd.differentiableAt (G.open_source.mem_nhds hζG)).hasDerivAt
    have hsymm : DifferentiableAt ℂ G.symm (e y) :=
      (G.hasDerivAt_symm hey hne hder).differentiableAt
    have heq : (G.symm ∘ e) =ᶠ[𝓝 y] H.symm := by
      filter_upwards [e.open_source.mem_nhds hye] with w hw
      change H.symm (e.symm (e w)) = H.symm w
      rw [e.left_inv hw]
    exact ((mdifferentiableAt_iff_differentiableAt.2 hsymm).comp y
      (((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (e.open_source.mem_nhds hye))).congr_of_eventuallyEq heq.symm
  · exact hh.1.contMDiffOn isOpen_ball

end Charts

/-! ### The lemmas -/

section Lemmas

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

include hS hH

variable {φ : X → ℝ} {μ : Measure X}

omit hS hH [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- **L1.** A sequence is uniformly separated if and only if its points are at a distance bounded
below. -/
theorem uniformlySeparated_iff {Λ : Set X} (hΛ : Λ ⊆ S.carrier) : IsUniformlySeparated S.carrier Λ ↔
    ∃ δ > (0 : ℝ), ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ENNReal.ofReal δ ≤ hypEDist S.carrier a b := by
  constructor
  · rintro ⟨ε, hε, hd⟩
    refine ⟨ε, hε, fun a ha b hb hab ↦ le_of_not_gt fun hlt ↦ ?_⟩
    refine disjoint_left.1 (hd ha hb hab) ⟨hΛ hb, hlt⟩ ⟨hΛ hb, ?_⟩
    rw [hypEDist_self]
    exact ENNReal.ofReal_pos.2 hε
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ / 2, half_pos hδ, fun a ha b hb hab ↦ disjoint_left.2 fun w hwa hwb ↦ ?_⟩
    refine not_lt.2 (h a ha b hb hab) ?_
    calc hypEDist S.carrier a b
        ≤ hypEDist S.carrier a w + hypEDist S.carrier w b := hypEDist_triangle a w b
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
          rw [hypEDist_comm (p := w) (q := b)]
          exact ENNReal.add_lt_add hwa.2 hwb.2
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- need N4 of M15: `exists_uniform_discs` of M04 -/
theorem uniform_discs : ∃ r₁ ∈ Ioc (0 : ℝ) 1, ∃ B ≥ (1 : ℝ), ∀ p ∈ S.carrier, ∃ h : ℂ → X,
    IsDisc S.carrier h ∧
    InjOn h 𝔻 ∧ h 0 = p ∧ ∀ q ∈ S.carrier, dS S p q < r₁ → ∃ b, h b = q ∧ ‖b‖ ≤ 1 / 2 ∧ ‖b‖ ≤ B *
    dS S p q := by
  obtain ⟨r₁, hr₁, B, hB, h⟩ := S.exists_uniform_discs hS hH
  refine ⟨r₁, hr₁, B, hB, fun p hp ↦ ?_⟩
  obtain ⟨f, hf, hi, h0, hq⟩ := h p hp
  refine ⟨f, hf, hi, h0, fun q hqS hd ↦ hq q ?_⟩
  exact (ENNReal.lt_ofReal_iff_toReal_lt ((N1 S hH).1 p hp q hqS)).2 hd

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [BorelSpace X] hS hH in
/-- Upper bound of the pull-back of the Laplacian by an injective disc. -/
private theorem map_chart_le_areaDisc {k : OpenPartialHomeomorph X ℂ} (hk : k.target = 𝔻)
    (hdisc : IsDisc S.carrier k.symm) {C : ℝ≥0}
    (hC : (μ.restrict k.source).map k ≤ C •
      (volume.restrict (k.target ∩ k.symm ⁻¹' S.carrier)).withDensity
        fun ζ ↦ hypDensity S.carrier k (k.symm ζ) ^ 2) :
    (μ.restrict k.source).map k ≤ C • areaDisc := by
  have hΩ : k.target ∩ k.symm ⁻¹' S.carrier = 𝔻 := by
    rw [hk]
    exact inter_eq_left.2 hdisc.2
  rw [hΩ] at hC
  have harea : areaDisc = (volume.restrict 𝔻).withDensity
      fun ζ ↦ ENNReal.ofReal (2 / (1 - ‖ζ‖ ^ 2)) ^ 2 := by
    have h : ((4 : ℝ≥0∞) • fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖ ^ 2)⁻¹ ^ 2))
        =ᵐ[volume.restrict 𝔻] fun ζ ↦ ENNReal.ofReal (2 / (1 - ‖ζ‖ ^ 2)) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have h1 : 0 ≤ 2 / (1 - ‖ζ‖ ^ 2) := div_nonneg two_pos.le (one_sub_sq_pos hζ).le
      rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_pow h1, ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [areaDisc, hyperbolicArea, ← withDensity_congr_ae h, withDensity_smul _ (by fun_prop)]
    rfl
  refine hC.trans (Measure.le_iff'.2 fun s ↦ ?_)
  rw [smul_apply, smul_apply, harea]
  refine smul_le_smul_of_nonneg_left (Measure.le_iff'.1 (withDensity_mono ?_) s) zero_le
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  have hζ1 := mem_ball_zero_iff.1 hζ
  refine pow_le_pow_left ?_ 2
  -- the density is tested with the disc composed with an automorphism
  have hf : IsDisc S.carrier (k.symm ∘ discInvolution ζ) :=
    hdisc.comp (differentiableOn_discInvolution hζ1) (mapsTo_discInvolution hζ1)
  have hder : ‖deriv (k ∘ (k.symm ∘ discInvolution ζ)) 0‖ = 1 - ‖ζ‖ ^ 2 := by
    have heq : (k ∘ (k.symm ∘ discInvolution ζ)) =ᶠ[𝓝 0] discInvolution ζ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with w hw
      exact k.right_inv (hk ▸ mapsTo_discInvolution hζ1 hw)
    rw [heq.deriv_eq, norm_deriv_discInvolution hζ1 (by simp)]
    simp
  refine iInf_le_of_le _ <| iInf₂_le_of_le hf
    (by rw [Function.comp_apply, discInvolution_zero_right]) ?_
  rw [hder, ENNReal.ofReal_div_of_pos (one_sub_sq_pos hζ), ENNReal.ofReal_ofNat]

omit [PreconnectedSpace X] in
/-- **L2.** The weighted modulus of a function of the space is Lipschitz for the hyperbolic
distance. -/
theorem lipschitz_weighted (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ) :
    ∃ C ≥ (0 : ℝ), ∀ f, MemA S.carrier φ f → ∀ p ∈ S.carrier, ∀ q ∈ S.carrier,
      |‖f p‖ * Real.exp (-φ p) - ‖f q‖ * Real.exp (-φ q)| ≤
        C * dS S p q * (supNorm S.carrier φ f).toReal := by
  obtain ⟨r₁, hr₁, B, -, hdiscs⟩ := uniform_discs S hS hH
  obtain ⟨c, C, -, hbounds⟩ := HasBoundedLaplacian.of_mem_maximalAtlas S.isOpen_carrier hw hb
  obtain ⟨C_L, hC_L, hL⟩ := lipschitz_wt C
  have hr0 : 0 < r₁ := hr₁.1
  refine ⟨max (4 * C_L * B) r₁⁻¹, le_max_of_le_right (inv_nonneg.2 hr0.le),
    fun f hf p hp q hq ↦ ?_⟩
  set N := (supNorm S.carrier φ f).toReal
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  set u : X → ℝ := fun x ↦ ‖f x‖ * Real.exp (-φ x)
  have hu0 : ∀ x, 0 ≤ u x := fun x ↦ by positivity
  have huN : ∀ x ∈ S.carrier, u x ≤ N := fun x hx ↦
    (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).1
      (le_iSup₂ (f := fun z (_ : z ∈ S.carrier) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx)
  have hd0 : 0 ≤ dS S p q := ENNReal.toReal_nonneg
  change |u p - u q| ≤ _
  rcases lt_or_ge (dS S p q) r₁ with hlt | hge
  swap
  · have h1 : |u p - u q| ≤ N :=
      abs_sub_le_of_nonneg_of_le (hu0 p) (huN p hp) (hu0 q) (huN q hq)
    refine h1.trans (le_mul_of_one_le_left hN0 ?_)
    calc (1 : ℝ) = r₁⁻¹ * r₁ := (inv_mul_cancel₀ hr0.ne').symm
      _ ≤ max (4 * C_L * B) r₁⁻¹ * dS S p q :=
          mul_le_mul (le_max_right _ _) hge hr0.le (le_max_of_le_right (inv_nonneg.2 hr0.le))
  obtain ⟨h, hh, hi, h0, hpre⟩ := hdiscs p hp
  obtain ⟨b, hbq, hb2, hbd⟩ := hpre q hq hlt
  obtain ⟨k, hk, hkt, hks⟩ := exists_chart_of_injective_disc hh hi
  have hdisc : IsDisc S.carrier k.symm := hks ▸ hh
  have hΩ : k.target ∩ k.symm ⁻¹' S.carrier = 𝔻 := by
    rw [hkt]
    exact inter_eq_left.2 hdisc.2
  have hweight := hw.of_mem_maximalAtlas S.isOpen_carrier hk
  rw [hΩ] at hweight
  have hDW : IsDW 0 C (φ ∘ k.symm) ((μ.restrict k.source).map k) :=
    ⟨hweight, by rw [zero_smul]; exact Measure.zero_le _,
      map_chart_le_areaDisc S hkt hdisc (hbounds k hk).2⟩
  have hgd : DifferentiableOn ℂ (f ∘ k.symm) 𝔻 :=
    mdifferentiableOn_iff_differentiableOn.1
      (hf.1.comp (hks ▸ hh.1) hdisc.2)
  have hnrm : nrm (φ ∘ k.symm) 𝔻 (f ∘ k.symm) ≤ supNorm S.carrier φ f := by
    rw [nrm_eq_supNorm]
    exact iSup₂_le fun z hz ↦ le_iSup₂
      (f := fun z (_ : z ∈ S.carrier) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z)))
      (k.symm z) (hdisc.2 hz)
  have hmem : MemP ∞ (φ ∘ k.symm) (f ∘ k.symm) :=
    (memP_top_iff hweight.continuousOn).2 ⟨hgd, hnrm.trans_lt hf.2⟩
  have h0D : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hbD : b ∈ 𝔻 := mem_ball_zero_iff.2 (hb2.trans_lt (by norm_num))
  have key := hL 0 _ _ hDW _ hmem 0 h0D b hbD
  rw [norm_wt, norm_wt] at key
  simp only [Function.comp_apply, hks, h0, hbq] at key
  have hdd : dd 0 b ≤ 4 * ‖b‖ := by
    have h1 : ‖b‖ < 1 := hb2.trans_lt (by norm_num)
    have h2 : 0 < 1 - ‖b‖ := by linarith
    have h3 : Real.artanh ‖b‖ ≤ 2 * ‖b‖ := by
      rw [Real.artanh_eq_half_log ⟨by linarith [norm_nonneg b], h1.le⟩]
      have h4 := Real.log_le_sub_one_of_pos
        (div_pos (by linarith [norm_nonneg b] : 0 < 1 + ‖b‖) h2)
      have h5 : (1 + ‖b‖) / (1 - ‖b‖) - 1 ≤ 4 * ‖b‖ := by
        rw [div_sub_one h2.ne', div_le_iff₀ h2]
        nlinarith [norm_nonneg b]
      linarith
    rw [dd_zero_left]
    linarith
  rw [← hks] at key
  refine key.trans ?_
  have hN' : (nrm (φ ∘ k.symm) 𝔻 (f ∘ k.symm)).toReal ≤ N := ENNReal.toReal_mono hf.2.ne hnrm
  have hCL0 : 0 ≤ C_L := zero_le_one.trans hC_L
  refine mul_le_mul ?_ (hks ▸ hN') ENNReal.toReal_nonneg
    (mul_nonneg (le_max_of_le_right (inv_nonneg.2 hr0.le)) hd0)
  calc C_L * dd 0 b ≤ C_L * (4 * (B * dS S p q)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCL0
    _ = 4 * C_L * B * dS S p q := by ring
    _ ≤ max (4 * C_L * B) r₁⁻¹ * dS S p q := mul_le_mul_of_nonneg_right (le_max_left _ _) hd0

omit hS hH [PreconnectedSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A weight is continuous on the surface. -/
private theorem continuousOn_of_weight (hw : IsWeight S.carrier φ μ) :
    ContinuousOn φ S.carrier := fun x hx ↦ by
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have ho : IsOpen (e.target ∩ e.symm ⁻¹' S.carrier) :=
    e.isOpen_inter_preimage_symm S.isOpen_carrier
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' S.carrier :=
    ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  have h := (hw.2 e (chart_mem_atlas ℂ x)).continuousOn.continuousAt (ho.mem_nhds hmem)
  refine ((h.comp (e.continuousAt hxe)).congr ?_).continuousWithinAt
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

omit [PreconnectedSpace X] in
/-- **L4.** An interpolating sequence is uniformly separated. -/
theorem IsInterpolating.isUniformlySeparated (hw : IsWeight S.carrier φ μ)
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (h : IsInterpolating S.carrier φ Λ) : IsUniformlySeparated S.carrier Λ := by
  obtain ⟨K, hK⟩ := IsInterpN.exists_const (Λ := Λ) (Λ₀ := Λ) S.isOpen_carrier
    (isWeightedNorm_supNorm (continuousOn_of_weight S hw)) (isDataNorm_supNorm Λ φ) subset_rfl hΛ
    (isInterpN_supNorm_iff.2 h)
  obtain ⟨C, -, hC⟩ := lipschitz_weighted S hS hH hw hb
  set M : ℝ := max C 1 * (K + 1)
  have hM : 0 < M :=
    mul_pos (lt_max_of_lt_right one_pos) (by positivity)
  refine (uniformlySeparated_iff S hΛ).2 ⟨M⁻¹, inv_pos.2 hM, fun a ha b hb' hab ↦ ?_⟩
  set v : X → ℂ := indicator {a} fun _ ↦ (Real.exp (φ a) : ℂ) with hv
  have hD : supNorm Λ φ (Λ.indicator v) ≤ 1 := iSup₂_le fun x hx ↦ by
    rw [indicator_of_mem hx, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hxa : x = a
    · rw [hxa, hv, indicator_of_mem (mem_singleton a), Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [hv, indicator_of_notMem (by simpa using hxa), norm_zero, zero_mul]
      exact zero_le_one
  obtain ⟨f, hfd, hfv, hfN⟩ := hK v (hD.trans_lt ENNReal.one_lt_top)
  have hsup : supNorm S.carrier φ f = supNorm S.carrier φ (S.carrier.indicator f) :=
    iSup_congr fun x ↦ iSup_congr fun hx ↦ by rw [indicator_of_mem hx]
  have hfK : supNorm S.carrier φ f ≤ K :=
    hsup ▸ hfN.trans ((mul_le_mul_right hD _).trans_eq (mul_one _))
  have hfA : MemA S.carrier φ f := ⟨hfd, hfK.trans_lt ENNReal.coe_lt_top⟩
  have hNK : (supNorm S.carrier φ f).toReal ≤ K := by
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hfK
  have key := hC f hfA a (hΛ ha) b (hΛ hb')
  have hfa : ‖f a‖ * Real.exp (-φ a) = 1 := by
    rw [hfv a ha, hv, indicator_of_mem (mem_singleton a), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfb : ‖f b‖ * Real.exp (-φ b) = 0 := by
    rw [hfv b hb', hv, indicator_of_notMem (by simpa using hab.symm), norm_zero, zero_mul]
  rw [hfa, hfb, sub_zero, abs_one] at key
  have hd0 : 0 ≤ dS S a b := ENNReal.toReal_nonneg
  have h1 : 1 ≤ M * dS S a b := by
    refine key.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) (by linarith)
      ENNReal.toReal_nonneg (le_max_of_le_right zero_le_one)) hd0
  refine ENNReal.ofReal_le_of_le_toReal ?_
  change M⁻¹ ≤ dS S a b
  rwa [inv_le_iff_one_le_mul₀' hM]

omit [PreconnectedSpace X] in
/-- **L5.** A sampling set contains a uniformly separated sampling sequence. -/
theorem IsSampling.exists_separated (hw : IsWeight S.carrier φ μ) (hb :
    HasBoundedLaplacian S.carrier μ)
    {E : Set X} (hE : E ⊆ S.carrier) (h : IsSampling S.carrier φ E) :
    ∃ Λ ⊆ E, IsUniformlySeparated S.carrier Λ ∧ IsSampling S.carrier φ Λ := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨C, hC0, hC⟩ := lipschitz_weighted S hS hH hw hb
  set δ : ℝ := (2 * (K + 1) * (C + 1))⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨Λ, hΛE, hsep, hcov⟩ := exists_subset_separated_cover (Γ := E) (d := dS S)
    (fun a _ b _ ↦ by rw [dS, dS, hypEDist_comm]) (fun a _ ↦ by simp [dS, hypEDist_self]) hδ0
  refine ⟨Λ, hΛE, (uniformlySeparated_iff S (hΛE.trans hE)).2 ⟨δ, hδ0, fun a ha b hb' hab ↦
    ENNReal.ofReal_le_of_le_toReal (hsep a ha b hb' hab)⟩, 2 * (K + 1), fun f hf ↦ ?_⟩
  have h2K : ((2 * (K + 1) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ≥0) < 2 * (K + 1) := by positivity
    exact_mod_cast this.ne'
  rcases eq_or_ne (supNorm Λ φ f) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top h2K]
    exact le_top
  set N := (supNorm S.carrier φ f).toReal with hN
  set a := (supNorm Λ φ f).toReal with ha
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hη : 0 ≤ a + C * δ * N := by positivity
  have hEb : supNorm E φ f ≤ ENNReal.ofReal (a + C * δ * N) := iSup₂_le fun x hx ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    have h1 := (abs_le.1 (hC f hf x (hE hx) y (hE (hΛE hy)))).2
    have h2 : ‖f y‖ * Real.exp (-φ y) ≤ a :=
      (ENNReal.ofReal_le_iff_le_toReal htop).1
        (le_iSup₂ (f := fun z (_ : z ∈ Λ) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) y hy)
    have h3 : C * dS S x y * N ≤ C * δ * N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy.le hC0) hN0
    linarith
  have hNK : N ≤ K * (a + C * δ * N) := by
    have h1 := (hK f hf).trans (mul_le_mul_right hEb (K : ℝ≥0∞))
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη, ENNReal.coe_toReal] at h2
  have hhalf : (K : ℝ) * C * δ ≤ 1 / 2 := by
    rw [hδ, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    have : (K : ℝ) * C ≤ (K + 1) * (C + 1) :=
      mul_le_mul (by linarith) (by linarith) hC0 (by positivity)
    linarith
  have hfinal : N ≤ 2 * (K + 1) * a := by
    have h1 := mul_le_mul_of_nonneg_right hhalf hN0
    linear_combination 2 * hNK + 2 * h1 + 2 * ha0
  rw [← ENNReal.ofReal_toReal hf.2.ne, ← ENNReal.ofReal_toReal htop, ← hN, ← ha,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  exact hfinal

end Lemmas

end FRS
