/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
public import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
public import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
public import AnalysisToolkit.Complex.CauchyTransform
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise

/-!
# The local solution `Cf ∘ h` of the `∂̄` equation (Lemma 3, Steps 4-6)

If `h : X → ℂ ∪ {∞}` is a coordinate near a point `w` and takes small values on `S` only near
`w`, then the planar Cauchy transform composed with `h` solves the equation on all of `S`. The data
are bounded and measurable.
-/

@[expose] public section

open Set Metric Filter Topology OnePoint MeasureTheory
open scoped Manifold
open TauCeti TauCeti.RiemannSurface AnalysisToolkit

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [T2Space X] in
/-- Step 4. The coordinate `1/q`. -/
theorem exists_coordinate {S : Set X} (hS : IsOpen S) {w : X} (hw : w ∈ S)
    {q : MeromorphicFunction X} (hq : MeromorphicFunction.order w q = ((-1 : ℤ) : WithTop ℤ))
    (hqS : ∀ x ∈ closure S, x ≠ w → q x ≠ ∞) :
    ∃ h : MeromorphicFunction X, ∃ τ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∃ r > 0,
      w ∈ τ.source ∧ τ w = 0 ∧ τ.source ⊆ S ∧ (∀ y ∈ τ.source, h y = (τ y : OnePoint ℂ)) ∧
      closedBall 0 (2 * r) ⊆ τ.target ∧
      ∀ x ∈ S, ∀ z : ℂ, ‖z‖ ≤ r → h x = z → x ∈ τ.source := by
  have hqw : q w = ∞ := MeromorphicFunction.order_neg_iff.1 (by
    rw [hq]; exact_mod_cast (by norm_num))
  have hq0 : q ≠ 0 := by rintro rfl; simp at hqw
  set h := q⁻¹ with hh
  have hh0 : h ≠ 0 := inv_ne_zero hq0
  have hhw : h w = ((0 : ℂ) : OnePoint ℂ) := MeromorphicFunction.inv_apply_of_eq_infty hqw
  have hzero : ∀ x ∈ closure S, h x = ((0 : ℂ) : OnePoint ℂ) → x = w := by
    intro x hx hx0
    by_contra hne
    refine hqS x hx hne ?_
    have := (MeromorphicFunction.inv_apply_eq_infty_iff hh0 (x := x)).2 hx0
    rwa [hh, inv_inv] at this
  have hord : MeromorphicFunction.order w h = ((1 : ℤ) : WithTop ℤ) := by
    rw [hh, (MeromorphicFunction.order w).map_inv, hq]; rfl
  have hne : ∃ x₁, h x₁ ≠ h w := by
    by_contra! hc
    exact hh0 (MeromorphicFunction.ext fun x ↦ by rw [hc x, hhw, MeromorphicFunction.coe_zero])
  obtain ⟨x₁, hx₁⟩ := hne
  have hmult : localMultiplicity h w = 1 := by
    have := MeromorphicFunction.order_sub_algebraMap_eq_localMultiplicity ⟨x₁, w, hx₁⟩ hhw
    rw [map_zero, sub_zero, hord] at this
    exact_mod_cast this.symm
  have hmd : ∀ᶠ y in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h y := .of_forall h.mdifferentiable
  obtain ⟨τ, hτ, hwτ, hτw, hτS, hτh⟩ := exists_chart_eq_pow_localMultiplicity hmd
    (not_eventuallyConst_of_ne h.mdifferentiable hx₁ w)
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := 1)
      (Or.inl rfl : affineChart ∈ atlas ℂ (OnePoint ℂ)))
    (by simp [hhw]) (hS.mem_nhds hw)
  have hval : ∀ y ∈ τ.source, h y = (τ y : OnePoint ℂ) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hτh y hy
    rw [hmult, pow_one] at h2
    have h3 : h y ≠ ∞ := by simpa using h1
    have h4 : affineChart (h w) = 0 := by simp [hhw]
    rw [h4, sub_zero] at h2
    rw [← h2]
    have h5 := affineChart.left_inv (x := h y) (by simpa using h3)
    rw [affineChart_symm_apply] at h5
    exact h5.symm
  have hK : IsCompact (closure S \ τ.source) :=
    (isClosed_closure.inter τ.open_source.isClosed_compl).isCompact
  have hKc : IsClosed (h '' (closure S \ τ.source)) := (hK.image h.continuous).isClosed
  have h0 : ((0 : ℂ) : OnePoint ℂ) ∉ h '' (closure S \ τ.source) := by
    rintro ⟨x, hx, hx0⟩
    exact hx.2 (hzero x hx.1 hx0 ▸ hwτ)
  have hn1 : ∀ᶠ z : ℂ in 𝓝 0, (z : OnePoint ℂ) ∉ h '' (closure S \ τ.source) :=
    OnePoint.continuous_coe.continuousAt.eventually (hKc.isOpen_compl.mem_nhds h0)
  have hn2 : ∀ᶠ z : ℂ in 𝓝 0, z ∈ τ.target :=
    τ.open_target.mem_nhds (hτw ▸ τ.map_source hwτ)
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hn1.and hn2)
  refine ⟨h, τ, hτ, r / 2, by positivity, hwτ, hτw, hτS, hval, ?_, ?_⟩
  · intro z hz; exact (hrs (by simpa [mul_div_cancel₀] using hz)).2
  · intro x hx z hz hxz
    by_contra hxτ
    exact (hrs (by simp; linarith)).1 ⟨x, ⟨subset_closure hx, hxτ⟩, hxz⟩

/-- Bounded measurable data supported in a disc are integrable. -/
theorem integrable_of_norm_le_of_support {f : ℂ → ℂ} {r M : ℝ} (hf : Measurable f)
    (hs : Function.support f ⊆ closedBall 0 r) (hM : ∀ z, ‖f z‖ ≤ M) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset hs).1 <|
    .of_bound measure_closedBall_lt_top hf.aestronglyMeasurable M (.of_forall hM)

/-- Step 5a. Bound of the Cauchy transform on the whole plane. -/
theorem norm_cauchyTransform_le {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hf : Measurable f)
    (hs : Function.support f ⊆ closedBall 0 r) (hM : ∀ z, ‖f z‖ ≤ M) (w : ℂ) :
    ‖cauchyTransform f w‖ ≤ 6 * r * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hi := integrable_of_norm_le_of_support hf hs hM
  rcases le_total ‖w‖ (2 * r) with hw | hw
  · have := norm_cauchyTransform_le_of_support_subset hr.le (.of_forall hM) hs
      (w := w) (R := 2 * r) (by simpa using hw)
    linarith
  · have h1 := norm_mul_norm_cauchyTransform_le hs hi hw
    have h2 : ∫ z, ‖f z‖ ≤ M * (Real.pi * r ^ 2) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 r)
        (fun z hz ↦ by simp [Function.notMem_support.1 fun h ↦ hz (hs h)])]
      refine (setIntegral_mono_on hi.norm.integrableOn
        (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _))
        measurableSet_closedBall fun z _ ↦ hM z).trans (le_of_eq ?_)
      rw [setIntegral_const, Measure.real, Complex.volume_closedBall]
      simp [ENNReal.toReal_mul, hr.le]
      ring
    have h3 : 2 * Real.pi⁻¹ * ∫ z, ‖f z‖ ≤ 2 * M * r ^ 2 := by
      calc _ ≤ 2 * Real.pi⁻¹ * (M * (Real.pi * r ^ 2)) := by gcongr
        _ = _ := by field_simp
    have h4 : 2 * r * ‖cauchyTransform f w‖ ≤ 2 * M * r ^ 2 :=
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans (h1.trans h3)
    have : ‖cauchyTransform f w‖ ≤ M * r := by
      have h5 : r * ‖cauchyTransform f w‖ ≤ r * (M * r) := by nlinarith
      exact le_of_mul_le_mul_left h5 hr
    nlinarith [mul_nonneg hM0 hr.le]

/-- Step 5b. The Cauchy transform read at infinity. -/
theorem differentiableAt_cauchyTransform_inv {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hi : Integrable f) (hs : Function.support f ⊆ closedBall 0 r) :
    DifferentiableAt ℂ (fun t : ℂ ↦ if t = 0 then 0 else cauchyTransform f t⁻¹) 0 := by
  have htf : tsupport f ⊆ closedBall 0 r := closure_minimal hs isClosed_closedBall
  have hb : ball (0 : ℂ) (2 * r)⁻¹ ∈ 𝓝 0 := ball_mem_nhds _ (by positivity)
  have hbig : ∀ t ∈ ball (0 : ℂ) (2 * r)⁻¹, t ≠ 0 → 2 * r ≤ ‖t⁻¹‖ := fun t ht h0 ↦ by
    rw [norm_inv, le_inv_comm₀ (by positivity) (norm_pos_iff.2 h0)]
    exact (by simpa using ht : ‖t‖ < _).le
  refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hb).1
    ⟨?_, ?_⟩).differentiableAt hb
  · intro t ht
    have h0 : t ≠ 0 := ht.2
    have hd : DifferentiableAt ℂ (cauchyTransform f) t⁻¹ :=
      (hasDerivAt_cauchyTransform_of_notMem_tsupport hi fun h ↦ by
        have h1 := hbig t ht.1 h0
        have h2 : ‖t⁻¹‖ ≤ r := by simpa using htf h
        linarith).differentiableAt
    refine ((hd.comp t (differentiableAt_inv h0)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds h0] with s hs0
    simp [show s ≠ 0 from hs0]
  · rw [ContinuousAt, ite_eq_left rfl]
    refine squeeze_zero_norm' (a := fun t : ℂ ↦ ‖t‖ * (2 * Real.pi⁻¹ * ∫ z, ‖f z‖)) ?_ ?_
    · filter_upwards [hb] with t ht
      split_ifs with h0
      · simp [h0]
      · have := norm_mul_norm_cauchyTransform_le hs hi (hbig t ht h0)
        rw [norm_inv] at this
        have := norm_pos_iff.2 h0
        calc _ = ‖t‖ * (‖t‖⁻¹ * ‖cauchyTransform f t⁻¹‖) := by field_simp
          _ ≤ _ := by gcongr
    · have : Tendsto (fun t : ℂ ↦ ‖t‖ * (2 * Real.pi⁻¹ * ∫ z, ‖f z‖)) (𝓝 0) (𝓝 (‖(0:ℂ)‖ * _)) :=
        (continuous_norm.tendsto 0).mul_const _
      simpa using this

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The local solution: the Cauchy transform composed with `h : X → ℂ ∪ {∞}`. -/
noncomputable def localSol (h : MeromorphicFunction X) (f : ℂ → ℂ) (x : X) : ℂ :=
  (h x).elim 0 (cauchyTransform f)

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The local solution where `h` is finite. -/
theorem localSol_of_coe {h : MeromorphicFunction X} {f : ℂ → ℂ} {x : X} {z : ℂ} (hz : h x = z) :
    localSol h f x = cauchyTransform f z := by rw [localSol, hz]; rfl

omit [CompactSpace X] [T2Space X] in
/-- Step 6a. The local solution is holomorphic where `h` is not in the disc of the data. -/
theorem mdifferentiableAt_localSol {h : MeromorphicFunction X} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hi : Integrable f) (hs : Function.support f ⊆ closedBall 0 r) {x : X}
    (hx : ∀ z : ℂ, ‖z‖ ≤ r → h x ≠ z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (localSol h f) x := by
  have ht : tsupport f ⊆ closedBall 0 r := closure_minimal hs isClosed_closedBall
  by_cases hinf : h x = ∞
  · have hx0 : h⁻¹ x = ((0 : ℂ) : OnePoint ℂ) := MeromorphicFunction.inv_apply_of_eq_infty hinf
    have hfin : h⁻¹ x ≠ ∞ := by simp [hx0]
    have h1 := MeromorphicFunction.mdifferentiableAt_finitePart hfin
    have h2 : (h⁻¹).finitePart x = 0 := MeromorphicFunction.finitePart_of_eq_coe hx0
    have h3 := (differentiableAt_cauchyTransform_inv hr hi hs).mdifferentiableAt
    have h3' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun t : ℂ ↦ if t = 0 then 0 else cauchyTransform f t⁻¹) ((h⁻¹).finitePart x) := by
      rw [h2]; exact h3
    refine (h3'.comp x h1).congr_of_eventuallyEq ?_
    have h0 := hx 0 (by simpa using hr.le)
    filter_upwards [h.continuous.continuousAt.eventually (isOpen_ne.mem_nhds h0)] with y hy
    rcases eq_or_ne (h y) ∞ with hy' | hy'
    · have : (h⁻¹).finitePart y = 0 :=
        MeromorphicFunction.finitePart_of_eq_coe (MeromorphicFunction.inv_apply_of_eq_infty hy')
      simp [this, localSol, hy']
    · have h4 := MeromorphicFunction.inv_apply hy' hy
      have h5 : (h⁻¹).finitePart y = (h.finitePart y)⁻¹ :=
        MeromorphicFunction.finitePart_of_eq_coe h4
      have h6 : h.finitePart y ≠ 0 := fun h ↦ hy (by
        rw [← MeromorphicFunction.coe_finitePart hy', h])
      rw [localSol_of_coe (MeromorphicFunction.coe_finitePart hy').symm]
      simp [h5, h6]
  · have h1 := MeromorphicFunction.mdifferentiableAt_finitePart hinf
    have h2 : DifferentiableAt ℂ (cauchyTransform f) (h.finitePart x) :=
      (hasDerivAt_cauchyTransform_of_notMem_tsupport hi fun hmem ↦
        hx _ (by simpa using ht hmem)
          (MeromorphicFunction.coe_finitePart hinf).symm).differentiableAt
    refine (h2.mdifferentiableAt.comp x h1).congr_of_eventuallyEq ?_
    filter_upwards [h.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hinf)] with y hy
    exact localSol_of_coe (MeromorphicFunction.coe_finitePart hy).symm

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- Step 6c. The bound, on the whole of `X`. -/
theorem norm_localSol_le {h : MeromorphicFunction X} {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : Measurable f) (hs : Function.support f ⊆ closedBall 0 r) (hM : ∀ z, ‖f z‖ ≤ M) (x : X) :
    ‖localSol h f x‖ ≤ 6 * r * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rcases eq_or_ne (h x) ∞ with hx | hx
  · simp only [localSol, hx, OnePoint.elim_infty, norm_zero]; positivity
  · rw [localSol_of_coe (MeromorphicFunction.coe_finitePart hx).symm]
    exact norm_cauchyTransform_le hr hf hs hM _

end FRS
