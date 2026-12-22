/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar
public import TauCeti.Analysis.Complex.Conformal.Laplacian

/-!
# Tools on subharmonic weights (blueprint M08, E1-E5)

Change of variables, localization, local Lipschitz continuity and a weak product rule for the
weights `AnalysisToolkit.IsSubharmonicWeight`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit InnerProductSpace
open scoped Manifold ENNReal NNReal Laplacian

namespace FRS

/-! ### Measures -/

/-- The preimage of a measurable set under a map continuous on a measurable set, cut with that
set, is measurable. -/
theorem measurableSet_inter_preimage_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {f : α → β} {t : Set α} {s : Set β} (hf : ContinuousOn f t)
    (ht : MeasurableSet t) (hs : MeasurableSet s) : MeasurableSet (t ∩ f ⁻¹' s) := by
  have h : MeasurableSet (t.domRestrict f ⁻¹' s) := hf.domRestrict.measurable hs
  have h' := ht.subtype_image h
  rwa [show t.domRestrict f = f ∘ Subtype.val from rfl, preimage_comp,
    Subtype.image_preimage_coe] at h'

/-- The push-forward by a partial homeomorphism of the restriction of a measure to its source. -/
theorem map_restrict_source_apply {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) (μ : Measure X) {s : Set Y} (hs : MeasurableSet s) :
    (μ.restrict e.source).map e s = μ (e.source ∩ e ⁻¹' s) := by
  have hm := e.open_source.measurableSet
  rw [Measure.map_apply_of_aemeasurable (e.continuousOn.aemeasurable hm) hs,
    Measure.restrict_apply' hm, inter_comm]

/-- An inequality of measures that holds on each set of a countable cover of a carrier. -/
theorem measure_le_of_restrict_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {U : ℕ → Set α} (hU : ∀ n, MeasurableSet (U n)) (h0 : μ (⋃ n, U n)ᶜ = 0)
    (h : ∀ n, μ.restrict (U n) ≤ ν.restrict (U n)) : μ ≤ ν := by
  have key : μ.restrict (⋃ n, U n) ≤ ν.restrict (⋃ n, U n) := by
    have hd : ∀ n, MeasurableSet (disjointed U n) := fun n ↦ MeasurableSet.disjointed hU n
    rw [← iUnion_disjointed,
      Measure.restrict_iUnion (disjoint_disjointed U) hd,
      Measure.restrict_iUnion (disjoint_disjointed U) hd]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    refine tsum_le_tsum fun n ↦ ?_
    have h' : μ.restrict (disjointed U n) ≤ ν.restrict (disjointed U n) := by
      have := Measure.restrict_mono (μ := μ.restrict (U n)) (ν := ν.restrict (U n))
        (Subset.refl (disjointed U n)) (h n)
      rwa [Measure.restrict_restrict_of_subset (disjointed_subset U n),
        Measure.restrict_restrict_of_subset (disjointed_subset U n)] at this
    exact Measure.le_iff'.1 h' s
  have hμ : μ.restrict (⋃ n, U n) = μ :=
    Measure.restrict_eq_self_of_ae_mem h0
  rw [← hμ]
  exact key.trans Measure.restrict_le_self

/-! ### E1. Change of variables -/

/-- **Conformal invariance** of weights: pull-back by a biholomorphism of plane open sets. -/
theorem isSubharmonicWeight_comp (e : OpenPartialHomeomorph ℂ ℂ)
    (he : DifferentiableOn ℂ e e.source) (he' : DifferentiableOn ℂ e.symm e.target)
    {φ : ℂ → ℝ} {ν : Measure ℂ} (h : IsSubharmonicWeight e.target φ ν) :
    IsSubharmonicWeight e.source (φ ∘ e) ((ν.restrict e.target).map e.symm) := by
  have happ : ∀ s, MeasurableSet s → (ν.restrict e.target).map e.symm s
      = ν (e.target ∩ e.symm ⁻¹' s) := fun s hs ↦ by
    have := map_restrict_source_apply e.symm ν hs
    rwa [e.symm_source] at this
  refine ⟨h.continuousOn.comp e.continuousOn e.mapsTo, fun K hK hKc ↦ ?_, ?_,
    fun χ hχ hc hs ↦ ?_⟩
  · rw [happ K hKc.measurableSet]
    refine (measure_mono (t := e '' K) ?_).trans_lt
      (h.measure_lt_top _ (e.mapsTo.mono_left hK).image_subset
        (hKc.image_of_continuousOn (e.continuousOn.mono hK)))
    rintro y ⟨hy, hyK⟩
    exact ⟨e.symm y, hyK, e.right_inv hy⟩
  · rw [happ _ e.open_source.measurableSet.compl]
    have : e.target ∩ e.symm ⁻¹' e.sourceᶜ = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ hy.2 (e.map_target hy.1)
    rw [this, measure_empty]
  classical
  set η : ℂ → ℝ := e.target.indicator (χ ∘ e.symm) with hη
  set L := e '' tsupport χ
  have hLc : IsCompact L := hc.isCompact.image_of_continuousOn (e.continuousOn.mono hs)
  have hLt : L ⊆ e.target := (e.mapsTo.mono_left hs).image_subset
  have hη0 : ∀ y ∉ L, η y = 0 := fun y hy ↦ by
    by_cases hyt : y ∈ e.target
    · rw [hη, indicator_of_mem hyt, Function.comp_apply]
      exact image_eq_zero_of_notMem_tsupport fun h' ↦ hy ⟨e.symm y, h', e.right_inv hyt⟩
    · exact indicator_of_notMem hyt _
  have hsη : tsupport η ⊆ L :=
    closure_minimal (fun y hy ↦ by_contra fun h' ↦ hy (hη0 y h')) hLc.isClosed
  have hcη : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact hLc
    ((subset_tsupport η).trans hsη)
  have hsymm : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target :=
    (he'.contDiffOn e.open_target).restrict_scalars ℝ
  have hηs : ContDiff ℝ (⊤ : ℕ∞) η := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ e.target
    · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (χ ∘ e.symm) y :=
        hχ.contDiffAt.comp y (hsymm.contDiffAt (e.open_target.mem_nhds hy))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hy] with w hw
      rw [hη, indicator_of_mem hw]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds fun h' ↦ hy (hLt h')] with w hw
      exact hη0 w hw
  have hηχ : ∀ z ∈ e.source, η (e z) = χ z := fun z hz ↦ by
    rw [hη, indicator_of_mem (e.map_source hz), Function.comp_apply,
      e.left_inv hz]
  have hΔ : ∀ z ∈ e.source, Δ χ z = ‖deriv e z‖ ^ 2 * Δ η (e z) := fun z hz ↦ by
    have h1 : χ =ᶠ[𝓝 z] η ∘ e := by
      filter_upwards [e.open_source.mem_nhds hz] with w hw
      exact (hηχ w hw).symm
    rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds,
      TauCeti.laplacian_comp_eq_norm_deriv_sq_smul
        (hηs.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
        ((he.contDiffOn e.open_source (n := 2)).contDiffAt (e.open_source.mem_nhds hz)),
        smul_eq_mul]
  have hd : ∀ z ∈ e.source, HasFDerivWithinAt e
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv e z)).restrictScalars ℝ) e.source z :=
    fun z hz ↦ (((he.differentiableAt (e.open_source.mem_nhds hz)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ)).hasFDerivWithinAt
  have hdet : ∀ c : ℂ,
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := fun c ↦ by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume e.open_source.measurableSet
    hd e.injOn (fun y ↦ φ y * Δ η y)
  rw [e.image_source_eq_target] at hcov
  have h1 : ∫ z, (φ ∘ e) z * Δ χ z = ∫ z in e.source, (φ ∘ e) z * Δ χ z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [TauCeti.laplacian_of_notMem_tsupport fun h' ↦ hz (hs h'), mul_zero]).symm
  have h2 : ∫ y in e.target, φ y * Δ η y = ∫ y, φ y * Δ η y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [TauCeti.laplacian_of_notMem_tsupport fun h' ↦ hy (hLt (hsη h')), mul_zero]
  have h3 : ∫ z in e.source, (φ ∘ e) z * Δ χ z = ∫ y in e.target, φ y * Δ η y := by
    rw [hcov]
    refine setIntegral_congr_fun e.open_source.measurableSet fun z hz ↦ ?_
    simp only [hdet, abs_pow, abs_norm, smul_eq_mul, Function.comp_apply, hΔ z hz]
    ring
  rw [h1, h3, h2, h.integral_mul_laplacian η hηs hcη (hsη.trans hLt),
    integral_map (show AEMeasurable e.symm (ν.restrict e.target) from
      e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
      hχ.continuous.aestronglyMeasurable, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := e.target) fun y hy ↦ hη0 y fun h' ↦ hy (hLt h')]
  refine setIntegral_congr_fun e.open_target.measurableSet fun y hy ↦ ?_
  simp only [hη, indicator_of_mem hy, Function.comp_apply]

/-! ### E2. Localization -/

/-- **Localization**: a pair which is a weight near each point of `Ω` is a weight on `Ω`. -/
theorem isSubharmonicWeight_of_local {Ω : Set ℂ} {φ : ℂ → ℝ} {ν : Measure ℂ} (hν : ν Ωᶜ = 0)
    (h : ∀ z ∈ Ω, ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧
      IsSubharmonicWeight U φ (ν.restrict U)) :
    IsSubharmonicWeight Ω φ ν := by
  choose! U hUo hzU hUΩ hU using h
  have hcont : ContinuousOn φ Ω := fun z hz ↦
    ((hU z hz).continuousOn.continuousAt ((hUo z hz).mem_nhds (hzU z hz))).continuousWithinAt
  have hfin : ∀ K ⊆ Ω, IsCompact K → ν K < ∞ := by
    intro K hK hKc
    refine hKc.measure_lt_top_of_nhdsWithin fun z hz ↦ ?_
    obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1
      ((hUo z (hK hz)).mem_nhds (hzU z (hK hz)))
    refine ⟨closedBall z r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr), ?_⟩
    have := (hU z (hK hz)).measure_lt_top _ hrU (isCompact_closedBall z r)
    rwa [Measure.restrict_eq_self _ hrU] at this
  refine ⟨hcont, hfin, hν, fun χ hχ hc hs ↦ ?_⟩
  obtain ⟨t, ht⟩ := hc.isCompact.elim_finite_subcover (fun z : Ω ↦ U z)
    (fun z ↦ hUo z z.property) (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hs hz⟩, hzU z (hs hz)⟩)
  obtain ⟨θ, hθ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    (isClosed_tsupport χ) (fun z : t ↦ U z.val.val) (fun z ↦ hUo _ z.val.property)
    (fun z hz ↦ by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩)
  set χ' : t → ℂ → ℝ := fun i z ↦ θ i z * χ z with hχ'
  have hsm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (χ' i) := fun i ↦ (θ i).contMDiff.contDiff.mul hχ
  have hcs : ∀ i, HasCompactSupport (χ' i) := fun i ↦ hc.mul_left
  have hsub : ∀ i, tsupport (χ' i) ⊆ U i.val.val := fun i ↦
    (tsupport_mul_subset_left (g := χ)).trans (hθ i)
  have hsubχ : ∀ i, tsupport (χ' i) ⊆ tsupport χ := fun i ↦
    tsupport_mul_subset_right (f := θ i)
  have hsum : χ = fun z ↦ ∑ i, χ' i z := by
    funext z
    by_cases hz : z ∈ tsupport χ
    · have h1 := θ.sum_eq_one hz
      rw [finsum_eq_sum_of_fintype] at h1
      rw [hχ', ← Finset.sum_mul, h1, one_mul]
    · simp [hχ', image_eq_zero_of_notMem_tsupport hz]
  have hΔ : ∀ z, Δ χ z = ∑ i, Δ (χ' i) z := by
    intro z
    have key : ∀ s : Finset t, Δ (fun z ↦ ∑ i ∈ s, χ' i z) z = ∑ i ∈ s, Δ (χ' i) z := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have h2 : ∀ g : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → ContDiffAt ℝ 2 g z := fun g hg ↦
          (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
        rw [← ih]
        exact (h2 _ (hsm a)).laplacian_add (h2 _ (ContDiff.sum fun i _ ↦ hsm i))
    conv_lhs => rw [hsum]
    exact key Finset.univ
  have hint : ∀ i, Integrable (fun z ↦ φ z * Δ (χ' i) z) := by
    intro i
    have hcΔ : Continuous (Δ (χ' i)) :=
      ((hsm i).of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
    have hsΔ : tsupport (Δ (χ' i)) ⊆ tsupport (χ' i) := TauCeti.tsupport_laplacian_subset _
    refine (ContinuousOn.continuous_of_tsupport_subset (f := fun z ↦ φ z * Δ (χ' i) z)
      (s := Ω) ?_ ?_ ?_).integrable_of_hasCompactSupport ((hcs i).laplacian.mul_left)
    · exact hcont.mul hcΔ.continuousOn
    · exact isOpen_iff_mem_nhds.2 fun z hz ↦
        mem_of_superset ((hUo z hz).mem_nhds (hzU z hz)) (hUΩ z hz)
    · exact ((tsupport_mul_subset_right (f := φ)).trans hsΔ).trans ((hsubχ i).trans hs)
  have hint' : ∀ i, Integrable (χ' i) ν := fun i ↦
    (hsm i).continuous.integrable_of_measure_tsupport_lt_top (hcs i)
      (hfin _ ((hsubχ i).trans hs) (hcs i).isCompact)
  have heach : ∀ i, ∫ z, φ z * Δ (χ' i) z = ∫ z, χ' i z ∂ν := by
    intro i
    rw [(hU _ i.val.property).integral_mul_laplacian _ (hsm i) (hcs i) (hsub i),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hsub i h')
  calc ∫ z, φ z * Δ χ z = ∫ z, ∑ i, φ z * Δ (χ' i) z := by
        simp_rw [hΔ, Finset.mul_sum]
    _ = ∑ i, ∫ z, χ' i z ∂ν := by
        rw [integral_finsetSum _ fun i _ ↦ hint i]
        exact Finset.sum_congr rfl fun i _ ↦ heach i
    _ = ∫ z, χ z ∂ν := by
        rw [← integral_finsetSum _ fun i _ ↦ hint' i]
        conv_rhs => rw [hsum]

/-! ### E4. Local Lipschitz continuity -/

/-- A weight whose measure is locally bounded by a multiple of the area is locally Lipschitz. -/
theorem locallyLipschitzOn_of_isSubharmonicWeight {Ω : Set ℂ} {φ : ℂ → ℝ}
    {ν : Measure ℂ} (h : IsSubharmonicWeight Ω φ ν)
    (hM : ∀ a ∈ Ω, ∃ R > 0, ∃ M : ℝ≥0, ball a R ⊆ Ω ∧ ν.restrict (ball a R) ≤ M • volume) :
    LocallyLipschitzOn Ω φ := by
  intro a ha
  obtain ⟨R, hR, M, hsub, hle⟩ := hM a ha
  obtain ⟨g, hg, -, hlip⟩ := h.exists_differentiableOn_re_approx_of_le_smul hsub hle
  have hsub' : closedBall a (R / 2) ⊆ ball a R := closedBall_subset_ball (by linarith)
  have hg1 : ContDiffOn ℝ 1 (fun z ↦ (g z).re) (ball a R) :=
    Complex.reCLM.contDiff.comp_contDiffOn
      ((hg.contDiffOn isOpen_ball (n := 1)).restrict_scalars ℝ)
  obtain ⟨K, hK⟩ := (hg1.mono hsub').exists_lipschitzOnWith one_ne_zero
    (convex_closedBall a (R / 2)) (isCompact_closedBall a (R / 2))
  refine ⟨4 * M * R.toNNReal + K, closedBall a (R / 2),
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a (half_pos hR)), ?_⟩
  have := (hlip.mono hsub').add hK
  simpa only [Pi.add_def, sub_add_cancel] using this

/-! ### E5. The weak product rule -/

/-- The second derivative of a product along a direction. -/
private theorem fderiv_fderiv_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v z : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (fun x ↦ f x * g x) w v) z v =
      f z * fderiv ℝ (fun w ↦ fderiv ℝ g w v) z v
        + 2 * (fderiv ℝ f z v * fderiv ℝ g z v)
        + g z * fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v := by
  have hd : ∀ h : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h → Differentiable ℝ h := fun h hh ↦
    hh.differentiable (by simp)
  have hD : ∀ h : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h →
      Differentiable ℝ (fun w ↦ fderiv ℝ h w v) := fun h hh ↦
    hd _ ((hh.fderiv_right (m := (⊤ : ℕ∞)) (mod_cast le_rfl)).clm_apply contDiff_const)
  have e1 : (fun w ↦ fderiv ℝ (fun x ↦ f x * g x) w v)
      = fun w ↦ f w * fderiv ℝ g w v + g w * fderiv ℝ f w v := by
    funext w
    rw [fderiv_fun_mul (hd f hf w) (hd g hg w)]
    simp
  have d1 : DifferentiableAt ℝ (fun w ↦ f w * fderiv ℝ g w v) z := (hd f hf z).mul (hD g hg z)
  have d2 : DifferentiableAt ℝ (fun w ↦ g w * fderiv ℝ f w v) z := (hd g hg z).mul (hD f hf z)
  rw [e1, fderiv_fun_add d1 d2, fderiv_fun_mul (hd f hf z) (hD g hg z),
    fderiv_fun_mul (hd g hg z) (hD f hf z)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The Laplacian in the plane with directional derivatives. -/
private theorem laplacian_eq_fderiv_fderiv {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    Δ f z = fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1
      + fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z Complex.I := by
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (mod_cast le_rfl)).differentiable (by simp)
  have h : ∀ v : ℂ, fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v = iteratedFDeriv ℝ 2 f z ![v, v] := by
    intro v
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply (hD z) (differentiableAt_const v)]
    simp
  rw [h, h, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]

/-- The directional derivative of a smooth function is smooth. -/
private theorem contDiff_fderiv_dir {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ fderiv ℝ f w v) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (mod_cast le_rfl)).clm_apply contDiff_const

/-- Integration by parts in one direction for a Lipschitz function against `η ∂ᵥχ`. -/
private theorem integral_lineDeriv_parts {f η χ : ℂ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (v : ℂ) :
    ∫ z, lineDeriv ℝ f z v * (η z * fderiv ℝ χ z v) =
      -∫ z, f z * (fderiv ℝ η z v * fderiv ℝ χ z v
        + η z * fderiv ℝ (fun w ↦ fderiv ℝ χ w v) z v) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ η z * fderiv ℝ χ z v) :=
    hη.mul (contDiff_fderiv_dir hχ v)
  have hgc : HasCompactSupport (fun z ↦ η z * fderiv ℝ χ z v) := hηc.mul_right
  obtain ⟨D, hD⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by simp)
  rw [hf.integral_lineDeriv_mul_eq hD hgc v, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have h1 : DifferentiableAt ℝ η z := hη.differentiable (by simp) z
  have h2 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ χ w v) z :=
    (contDiff_fderiv_dir hχ v).differentiable (by simp) z
  have h3 : DifferentiableAt ℝ (fun w ↦ η w * fderiv ℝ χ w v) z := h1.mul h2
  dsimp only
  rw [h3.lineDeriv_eq_fderiv, fderiv_fun_mul h1 h2]
  simp only [map_neg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- A locally Lipschitz function with compact support is Lipschitz. -/
private theorem exists_lipschitzWith_of_locallyLipschitz {f : ℂ → ℝ} (hf : LocallyLipschitz f)
    {R : ℝ} (h0 : ∀ z, R ≤ ‖z‖ → f z = 0) : ∃ K, LipschitzWith K f := by
  obtain ⟨K, hK⟩ := (hf.locallyLipschitzOn (s := closedBall (0 : ℂ) (R + 1)))
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have key : ∀ x y : ℂ, ‖x‖ ≤ R → R + 1 < ‖y‖ → |f x - f y| ≤ (max B 0) * dist x y := by
    intro x y hx hy
    have h1 : 1 ≤ dist x y := by
      rw [dist_comm, dist_eq_norm]
      linarith [norm_sub_norm_le y x]
    rw [h0 y (by linarith), sub_zero]
    calc |f x| ≤ B := hB x (mem_closedBall_zero_iff.2 (by linarith))
      _ ≤ max B 0 * 1 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  refine ⟨max K (max B 0).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hmax : max B 0 ≤ (max K (max B 0).toNNReal : ℝ≥0) := by
    rw [NNReal.coe_max, Real.coe_toNNReal _ (le_max_right _ _)]
    exact le_max_right _ _
  have hKm : (K : ℝ) ≤ (max K (max B 0).toNNReal : ℝ≥0) := mod_cast le_max_left _ _
  have hbig : ∀ x y : ℂ, ‖x‖ ≤ R → R + 1 < ‖y‖ →
      dist (f x) (f y) ≤ (max K (max B 0).toNNReal : ℝ≥0) * dist x y := fun x y hx hy ↦
    (key x y hx hy).trans (mul_le_mul_of_nonneg_right hmax dist_nonneg)
  have hin : x ∈ closedBall (0 : ℂ) (R + 1) → y ∈ closedBall (0 : ℂ) (R + 1) →
      dist (f x) (f y) ≤ (max K (max B 0).toNNReal : ℝ≥0) * dist x y := fun hx hy ↦
    (hK.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right hKm dist_nonneg)
  have hzero : R ≤ ‖x‖ → R ≤ ‖y‖ →
      dist (f x) (f y) ≤ (max K (max B 0).toNNReal : ℝ≥0) * dist x y := fun hx hy ↦ by
    rw [h0 x hx, h0 y hy, dist_self]
    positivity
  simp only [mem_closedBall_zero_iff] at hin
  rcases le_or_gt ‖x‖ (R + 1) with hx | hx <;> rcases le_or_gt ‖y‖ (R + 1) with hy | hy
  · exact hin hx hy
  · rcases le_or_gt ‖x‖ R with hx' | hx'
    · exact hbig x y hx' hy
    · exact hzero hx'.le (by linarith)
  · rcases le_or_gt ‖y‖ R with hy' | hy'
    · rw [dist_comm (f x), dist_comm x]
      exact hbig y x hy' hx
    · exact hzero (by linarith) hy'.le
  · exact hzero (by linarith) (by linarith)

/-- A function on an annulus, locally Lipschitz there, agrees near a smaller annulus with a
Lipschitz function supported in a disc of radius less than `1`. -/
private theorem exists_lipschitz_cutoff {r₀ r₁ r₂ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < r₁)
    (h₂ : r₁ < r₂) (h₃ : r₂ < 1) {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (hlip : LocallyLipschitzOn {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} φ) :
    ∃ b c : ℝ, ∃ f : ℂ → ℝ, ∃ K : ℝ≥0, b < r₁ ∧ r₂ < c ∧ LipschitzWith K f ∧
      (∀ z : ℂ, b ≤ ‖z‖ → ‖z‖ ≤ c → f z = φ z) ∧
      ∃ d < (1 : ℝ), ∀ z : ℂ, d ≤ ‖z‖ → f z = 0 := by
  set Ω : Set ℂ := {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hr₁ : 0 < r₁ := h₀.trans h₁
  have hr₂ : 0 < r₂ := hr₁.trans h₂
  -- a cut-off with compact support in the annulus, equal to `1` near the transition region
  obtain ⟨a, ha, ha'⟩ : ∃ a, r₀ < a ∧ a < r₁ := exists_between h₁
  obtain ⟨d, hd, hd'⟩ : ∃ d, r₂ < d ∧ d < 1 := exists_between h₃
  obtain ⟨b, hb, hb'⟩ : ∃ b, a < b ∧ b < r₁ := exists_between ha'
  obtain ⟨c, hc, hc'⟩ : ∃ c, r₂ < c ∧ c < d := exists_between hd
  have ha0 : 0 < a := h₀.trans ha
  have hb0 : 0 < b := ha0.trans hb
  have hc0 : 0 < c := hr₂.trans hc
  have hd0 : 0 < d := hr₂.trans hd
  have sq_lt : ∀ {x y : ℝ}, 0 ≤ x → x < y → x ^ 2 < y ^ 2 := fun hx hxy ↦
    pow_lt_pow_left₀ hxy hx two_ne_zero
  set κ : ℂ → ℝ := fun ζ ↦
    (1 - smoothCutoff (a ^ 2) (b ^ 2) (‖ζ‖ ^ 2)) * smoothCutoff (c ^ 2) (d ^ 2) (‖ζ‖ ^ 2)
    with hκdef
  have hκ : ContDiff ℝ (⊤ : ℕ∞) κ :=
    (contDiff_const.sub ((contDiff_smoothCutoff _ _).comp (contDiff_norm_sq ℝ))).mul
      ((contDiff_smoothCutoff _ _).comp (contDiff_norm_sq ℝ))
  have hκ0 : ∀ ζ : ℂ, ‖ζ‖ ≤ a ∨ d ≤ ‖ζ‖ → κ ζ = 0 := by
    rintro ζ (hζ | hζ)
    · simp only [hκdef]
      rw [smoothCutoff_of_le (sq_lt ha0.le hb) (pow_le_pow_left₀ (norm_nonneg _) hζ 2), sub_self,
        zero_mul]
    · simp only [hκdef]
      rw [smoothCutoff_of_ge (sq_lt hc0.le hc') (pow_le_pow_left₀ hd0.le hζ 2), mul_zero]
  have hκ1 : ∀ ζ : ℂ, b ≤ ‖ζ‖ → ‖ζ‖ ≤ c → κ ζ = 1 := by
    intro ζ hζ hζ'
    simp only [hκdef]
    rw [smoothCutoff_of_ge (sq_lt ha0.le hb) (pow_le_pow_left₀ hb0.le hζ 2),
      smoothCutoff_of_le (sq_lt hc0.le hc') (pow_le_pow_left₀ (norm_nonneg _) hζ' 2), sub_zero,
      one_mul]
  set f : ℂ → ℝ := fun ζ ↦ κ ζ * φ ζ with hfdef
  have hfloc : LocallyLipschitz f := by
    intro x
    by_cases hx : x ∈ Ω
    · have hκl : LocallyLipschitz κ := (hκ.of_le (WithTop.coe_le_coe.2 le_top)).locallyLipschitz
      obtain ⟨K₁, t₁, ht₁, hK₁⟩ := hlip hx
      rw [hΩ.nhdsWithin_eq hx] at ht₁
      obtain ⟨K₂, t₂, ht₂, hK₂⟩ := hκl x
      have hpair : LocallyLipschitz fun p : ℝ × ℝ ↦ p.1 * p.2 :=
        (contDiff_fst.mul contDiff_snd : ContDiff ℝ 1 _).locallyLipschitz
      obtain ⟨K₃, t₃, ht₃, hK₃⟩ := hpair (κ x, φ x)
      have hcont : ContinuousAt (fun ζ ↦ (κ ζ, φ ζ)) x :=
        hκ.continuous.continuousAt.prodMk (hφ.continuousAt (hΩ.mem_nhds hx))
      refine ⟨K₃ * max K₂ K₁, t₁ ∩ t₂ ∩ (fun ζ ↦ (κ ζ, φ ζ)) ⁻¹' t₃,
        inter_mem (inter_mem ht₁ ht₂) (hcont.preimage_mem_nhds ht₃), ?_⟩
      have hpr : LipschitzOnWith (max K₂ K₁) (fun ζ ↦ (κ ζ, φ ζ))
          (t₁ ∩ t₂ ∩ (fun ζ ↦ (κ ζ, φ ζ)) ⁻¹' t₃) := by
        intro y hy z hz
        rw [Prod.edist_eq, ENNReal.coe_max, max_mul_of_nonneg _ _ zero_le]
        exact max_le_max (hK₂ hy.1.2 hz.1.2) (hK₁ hy.1.1 hz.1.1)
      exact hK₃.comp hpr fun y hy ↦ hy.2
    · have hx' : ‖x‖ < a ∨ d < ‖x‖ := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hx ⟨ha.trans_le hcon.1, hcon.2.trans_lt hd'⟩
      have hev : ∀ᶠ y in 𝓝 x, f y = 0 := by
        rcases hx' with hx' | hx'
        · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx'] with y hy
          rw [hfdef]; dsimp only
          rw [hκ0 y (Or.inl (le_of_lt hy)), zero_mul]
        · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx'] with y hy
          rw [hfdef]; dsimp only
          rw [hκ0 y (Or.inr (le_of_lt hy)), zero_mul]
      refine ⟨0, {y | f y = 0}, hev, fun y hy z hz ↦ ?_⟩
      rw [mem_ofPred_eq] at hy hz
      simp [hy, hz]
  have hf0 : ∀ z : ℂ, d ≤ ‖z‖ → f z = 0 := fun z hz ↦ by
    rw [hfdef]; dsimp only
    rw [hκ0 z (Or.inr hz), zero_mul]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_locallyLipschitz hfloc hf0
  refine ⟨b, c, f, K, hb', hc, hK, fun z hz hz' ↦ ?_, d, hd', hf0⟩
  simp only [hfdef, hκ1 z hz hz', one_mul]

/-- **Weak product rule**: the product of a locally Lipschitz weight on an annulus with a cut-off
`χ` which vanishes inside and is `1` near the outer circle. -/
theorem exists_weak_product_rule {r₀ r₁ r₂ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ < r₂)
    (h₃ : r₂ < 1) {φ χ : ℂ → ℝ} {ν : Measure ℂ}
    (h : IsSubharmonicWeight {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} φ ν)
    (hlip : LocallyLipschitzOn {ζ : ℂ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} φ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : ∀ ζ : ℂ, ‖ζ‖ ≤ r₁ → χ ζ = 0)
    (hχ1 : ∀ ζ : ℂ, r₂ ≤ ‖ζ‖ → χ ζ = 1) :
    ∃ q : ℂ → ℝ, ∃ Q : ℝ, Measurable q ∧ (∀ ζ, |q ζ| ≤ Q) ∧
      (∀ ζ : ℂ, ‖ζ‖ < r₁ ∨ r₂ < ‖ζ‖ → q ζ = 0) ∧
      ∀ η : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ ball 0 1 →
        ∫ z, χ z * φ z * Δ η z = (∫ z, χ z * η z ∂ν) + ∫ z, q z * η z := by
  set Ω : Set ℂ := {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} 
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hr₁ : 0 < r₁ := h₀.trans h₁
  obtain ⟨b, c, f, K, hb', hc, hK, hffφ, -⟩ :=
    exists_lipschitz_cutoff h₀ h₁ h₂ h₃ h.continuousOn hlip
  set χ₁ : ℂ → ℝ := fun z ↦ fderiv ℝ χ z 1 with hχ₁
  set χ₂ : ℂ → ℝ := fun z ↦ fderiv ℝ χ z Complex.I with hχ₂
  set q : ℂ → ℝ := fun z ↦ f z * Δ χ z
    + 2 * (lineDeriv ℝ f z 1 * χ₁ z + lineDeriv ℝ f z Complex.I * χ₂ z) with hqdef
  -- the derivatives of `χ` vanish off the transition region
  have hconst : ∀ z : ℂ, ‖z‖ < r₁ ∨ r₂ < ‖z‖ → χ₁ z = 0 ∧ χ₂ z = 0 ∧ Δ χ z = 0 := by
    intro z hz
    have : ∃ k : ℝ, χ =ᶠ[𝓝 z] fun _ ↦ k := by
      rcases hz with hz | hz
      · refine ⟨0, ?_⟩
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
        exact hχ0 y (le_of_lt hy)
      · refine ⟨1, ?_⟩
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
        exact hχ1 y (le_of_lt hy)
    obtain ⟨k, hk⟩ := this
    have hfd : fderiv ℝ χ z = 0 := by rw [hk.fderiv_eq]; simp
    refine ⟨by simp [hχ₁, hfd], by simp [hχ₂, hfd], ?_⟩
    rw [(InnerProductSpace.laplacian_congr_nhds hk).eq_of_nhds,
      InnerProductSpace.laplacian_const]
    rfl
  have hχc : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hq0 : ∀ z : ℂ, ‖z‖ < r₁ ∨ r₂ < ‖z‖ → q z = 0 := fun z hz ↦ by
    obtain ⟨e1, e2, e3⟩ := hconst z hz
    simp [hqdef, e1, e2, e3]
  have hχ₁c : Continuous χ₁ := (contDiff_fderiv_dir hχ 1).continuous
  have hχ₂c : Continuous χ₂ := (contDiff_fderiv_dir hχ Complex.I).continuous
  have hfc : Continuous f := hK.continuous
  have hqm : Measurable q :=
    (hfc.measurable.mul hχc.continuous_laplacian.measurable).add
      (((measurable_lineDeriv hfc).mul hχ₁c.measurable).add
        ((measurable_lineDeriv hfc).mul hχ₂c.measurable) |>.const_mul 2)
  -- the bound of `q`
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, ∀ z, |q z| ≤ Q := by
    set g : ℂ → ℝ := fun z ↦ |f z * Δ χ z| + 2 * (K * ‖(1 : ℂ)‖ * |χ₁ z|
      + K * ‖Complex.I‖ * |χ₂ z|)
    have hgc : Continuous g :=
      (hfc.mul hχc.continuous_laplacian).abs.add
        (((continuous_const.mul hχ₁c.abs).add (continuous_const.mul hχ₂c.abs)).const_mul 2)
    obtain ⟨Q, hQ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hgc.continuousOn
    refine ⟨max Q 0, fun z ↦ ?_⟩
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · refine le_trans ?_ ((le_abs_self _).trans ((hQ z (mem_closedBall_zero_iff.2 hz)).trans
        (le_max_left _ _)))
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) zero_le_two <;>
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (norm_lineDeriv_le_of_lipschitz ℝ hK) (abs_nonneg _)
    · rw [hq0 z (Or.inr (h₃.trans hz)), abs_zero]
      exact le_max_right _ _
  refine ⟨q, Q, hqm, hQ, hq0, fun η hη hηc hηs ↦ ?_⟩
  -- the test function `χ η` on the annulus
  have hχη : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ χ z * η z) := hχ.mul hη
  have hχηc : HasCompactSupport (fun z ↦ χ z * η z) := hηc.mul_left
  have hχηs : tsupport (fun z ↦ χ z * η z) ⊆ Ω := by
    intro z hz
    have h1 : z ∈ ball (0 : ℂ) 1 := hηs (tsupport_mul_subset_right (f := χ) hz)
    have h2 : z ∈ {ζ : ℂ | r₁ ≤ ‖ζ‖} := by
      refine closure_minimal (t := {ζ : ℂ | r₁ ≤ ‖ζ‖}) (fun y hy ↦ ?_)
        (isClosed_le continuous_const continuous_norm) hz
      rw [mem_ofPred_eq]
      refine le_of_not_gt fun hlt ↦ hy ?_
      dsimp only
      rw [hχ0 y hlt.le, zero_mul]
    exact ⟨h₁.trans_le h2, mem_ball_zero_iff.1 h1⟩
  have hmain := h.integral_mul_laplacian _ hχη hχηc hχηs
  set η₁ : ℂ → ℝ := fun z ↦ fderiv ℝ η z 1 with hη₁
  set η₂ : ℂ → ℝ := fun z ↦ fderiv ℝ η z Complex.I with hη₂
  set χ₁₁ : ℂ → ℝ := fun z ↦ fderiv ℝ χ₁ z 1 with hχ₁₁
  set χ₂₂ : ℂ → ℝ := fun z ↦ fderiv ℝ χ₂ z Complex.I with hχ₂₂
  have hΔχ : ∀ z, Δ χ z = χ₁₁ z + χ₂₂ z := fun z ↦ laplacian_eq_fderiv_fderiv hχ z
  have hΔm : ∀ z, Δ (fun z ↦ χ z * η z) z
      = χ z * Δ η z + 2 * (χ₁ z * η₁ z + χ₂ z * η₂ z) + η z * Δ χ z := by
    intro z
    rw [laplacian_eq_fderiv_fderiv hχη, laplacian_eq_fderiv_fderiv hη,
      laplacian_eq_fderiv_fderiv hχ, fderiv_fderiv_mul hχ hη, fderiv_fderiv_mul hχ hη]
    simp only [hχ₁, hχ₂, hη₁, hη₂]
    ring
  -- `φ` may be replaced by `f` where the derivatives of `χ` live
  have hfφ : ∀ z : ℂ, φ z * (2 * (χ₁ z * η₁ z + χ₂ z * η₂ z) + η z * Δ χ z)
      = f z * (2 * (χ₁ z * η₁ z + χ₂ z * η₂ z) + η z * Δ χ z) := by
    intro z
    by_cases hz : b ≤ ‖z‖ ∧ ‖z‖ ≤ c
    · rw [hffφ z hz.1 hz.2]
    · have : ‖z‖ < r₁ ∨ r₂ < ‖z‖ := by
        rw [not_and_or, not_le, not_le] at hz
        rcases hz with hz | hz
        · exact Or.inl (hz.trans hb')
        · exact Or.inr (hc.trans hz)
      obtain ⟨e1, e2, e3⟩ := hconst z this
      simp [e1, e2, e3]
  have hη₁c : Continuous η₁ := (contDiff_fderiv_dir hη 1).continuous
  have hη₂c : Continuous η₂ := (contDiff_fderiv_dir hη Complex.I).continuous
  have hηd : Continuous η := hη.continuous
  have hΔηc : Continuous (Δ η) :=
    (hη.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  have hχ₁₁c : Continuous χ₁₁ :=
    (contDiff_fderiv_dir (contDiff_fderiv_dir hχ 1) 1).continuous
  have hχ₂₂c : Continuous χ₂₂ :=
    (contDiff_fderiv_dir (contDiff_fderiv_dir hχ Complex.I) Complex.I).continuous
  have hη₁s : HasCompactSupport η₁ := hηc.fderiv_apply ℝ 1
  have hη₂s : HasCompactSupport η₂ := hηc.fderiv_apply ℝ Complex.I
  have icc : ∀ g : ℂ → ℝ, Continuous g → HasCompactSupport g → Integrable g := fun g hg hgc ↦
    hg.integrable_of_hasCompactSupport hgc
  -- the four basic integrals
  have I1 : Integrable fun z ↦ f z * (η₁ z * χ₁ z + η z * χ₁₁ z) :=
    icc _ (hfc.mul ((hη₁c.mul hχ₁c).add (hηd.mul hχ₁₁c)))
      ((hη₁s.mul_right.add hηc.mul_right).mul_left)
  have I2 : Integrable fun z ↦ f z * (η₂ z * χ₂ z + η z * χ₂₂ z) :=
    icc _ (hfc.mul ((hη₂c.mul hχ₂c).add (hηd.mul hχ₂₂c)))
      ((hη₂s.mul_right.add hηc.mul_right).mul_left)
  have I3 : Integrable fun z ↦ f z * (η z * Δ χ z) :=
    icc _ (hfc.mul (hηd.mul hχc.continuous_laplacian)) (hηc.mul_right.mul_left)
  have I4 : Integrable fun z ↦ χ z * φ z * Δ η z := by
    have : Continuous fun z ↦ χ z * φ z * Δ η z := by
      refine continuous_iff_continuousAt.2 fun z ↦ ?_
      rcases lt_or_ge ‖z‖ r₁ with hz | hz
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
        rw [hχ0 y (le_of_lt hy), zero_mul, zero_mul]
      · rcases lt_or_ge ‖z‖ 1 with hz1 | hz1
        · exact (hχ.continuous.continuousAt.mul
            (h.continuousOn.continuousAt (hΩ.mem_nhds ⟨h₁.trans_le hz, hz1⟩))).mul
            hΔηc.continuousAt
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          have hz' : z ∉ tsupport η := fun h' ↦ by
            have := mem_ball_zero_iff.1 (hηs h')
            linarith
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hz'] with y hy
          rw [TauCeti.laplacian_of_notMem_tsupport hy, mul_zero]
    exact icc _ this hηc.laplacian.mul_left
  have I5 : ∀ v : ℂ, ∀ g : ℂ → ℝ, Continuous g →
      Integrable fun z ↦ lineDeriv ℝ f z v * (η z * g z) := fun v g hg ↦ by
    have h1 : Integrable fun z ↦ η z * g z := icc _ (hηd.mul hg) hηc.mul_right
    exact h1.bdd_mul (measurable_lineDeriv hfc).aestronglyMeasurable
      (.of_forall fun z ↦ norm_lineDeriv_le_of_lipschitz ℝ hK)
  have J1 := integral_lineDeriv_parts hK hη hηc hχ 1
  have J2 := integral_lineDeriv_parts hK hη hηc hχ Complex.I
  -- assembling
  have I6 : Integrable fun z ↦ f z * (2 * (χ₁ z * η₁ z + χ₂ z * η₂ z) + η z * Δ χ z) :=
    icc _ (hfc.mul ((((hχ₁c.mul hη₁c).add (hχ₂c.mul hη₂c)).const_mul 2).add
      (hηd.mul hχc.continuous_laplacian)))
      ((((hη₁s.mul_left.add hη₂s.mul_left).mul_left).add hηc.mul_right).mul_left)
  have E1 : ∫ z, φ z * Δ (fun z ↦ χ z * η z) z = (∫ z, χ z * φ z * Δ η z)
      + ∫ z, f z * (2 * (χ₁ z * η₁ z + χ₂ z * η₂ z) + η z * Δ χ z) := by
    rw [← integral_add I4 I6]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [hΔm, ← hfφ]
    ring
  have E2 : ∫ z, f z * (2 * (χ₁ z * η₁ z + χ₂ z * η₂ z) + η z * Δ χ z)
      = 2 * (∫ z, f z * (η₁ z * χ₁ z + η z * χ₁₁ z))
        + 2 * (∫ z, f z * (η₂ z * χ₂ z + η z * χ₂₂ z)) - ∫ z, f z * (η z * Δ χ z) := by
    have i12 : Integrable fun z ↦ 2 * (f z * (η₁ z * χ₁ z + η z * χ₁₁ z))
        + 2 * (f z * (η₂ z * χ₂ z + η z * χ₂₂ z)) := (I1.const_mul 2).add (I2.const_mul 2)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (I1.const_mul 2) (I2.const_mul 2), ← integral_sub i12 I3]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hΔχ]
    ring
  have E3 : ∫ z, q z * η z = (∫ z, f z * (η z * Δ χ z))
      + 2 * (∫ z, lineDeriv ℝ f z 1 * (η z * χ₁ z))
      + 2 * (∫ z, lineDeriv ℝ f z Complex.I * (η z * χ₂ z)) := by
    have i1 := (I5 1 χ₁ hχ₁c).const_mul 2
    have i2 := (I5 Complex.I χ₂ hχ₂c).const_mul 2
    have i12 : Integrable fun z ↦ f z * (η z * Δ χ z)
        + 2 * (lineDeriv ℝ f z 1 * (η z * χ₁ z)) := I3.add i1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add I3 i1, ← integral_add i12 i2]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hqdef]
    ring
  change ∫ z, lineDeriv ℝ f z 1 * (η z * χ₁ z) = _ at J1
  change ∫ z, lineDeriv ℝ f z Complex.I * (η z * χ₂ z) = _ at J2
  change ∫ z, lineDeriv ℝ f z 1 * (η z * χ₁ z)
    = -∫ z, f z * (η₁ z * χ₁ z + η z * χ₁₁ z) at J1
  change ∫ z, lineDeriv ℝ f z Complex.I * (η z * χ₂ z)
    = -∫ z, f z * (η₂ z * χ₂ z + η z * χ₂₂ z) at J2
  rw [E3, J1, J2]
  rw [E1, E2] at hmain
  linarith

end FRS
