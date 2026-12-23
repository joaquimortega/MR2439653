/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.LpNorm.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import OrtegaCerdaMultipliers.ModelKernelsBase

/-!
# Local solutions of `∂̄` in `L^p`, and gluing (blueprint M10, D6(b))

The local solutions are the Cauchy transforms of the data multiplied by a cut-off, which are
bounded in `L^p` by the Schur test. The second part estimates the error made when the local
solutions are glued with a partition of unity.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X]

/-! ### Local solutions of `∂̄` -/

/-- A solution of `∂̄u = g` on the disc of radius `3/4`, for `g` smooth near the closed unit disc,
bounded in `L^p` by the `L^p` norm of `g`: the Cauchy transform of `g` times a cut-off. -/
private theorem exists_cauchy_solution : ∃ A : ℝ≥0, ∀ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U →
    closedBall (0 : ℂ) 1 ⊆ U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
    ∃ u : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u ∧ (∀ z ∈ ball (0 : ℂ) (3 / 4), dbar u z = g z) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm u p (volume.restrict (ball 0 (3 / 4)))
        ≤ A * eLpNorm g p (volume.restrict (closedBall 0 1)) := by
  set κ := TauCeti.truncatedCauchyKernel 2 with hκ
  set M : ℝ≥0∞ := ∫⁻ z, ‖κ z‖ₑ
  have hMt : M ≠ ⊤ := (TauCeti.integrable_truncatedCauchyKernel 2).hasFiniteIntegral.ne
  have hκm : Measurable κ := TauCeti.measurable_truncatedCauchyKernel 2
  set c : ℝ≥0 := (Real.pi⁻¹).toNNReal
  refine ⟨c * M.toNNReal, fun g U hU h1U hg ↦ ?_⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  set G : ℂ → ℂ := fun z ↦ (χ z : ℂ) * g z with hG
  have hχ0 : ∀ z : ℂ, z ∉ closedBall (0 : ℂ) (7 / 8) → χ z = 0 := fun z hz ↦
    χ.zero_of_le_dist (by
      rw [mem_closedBall, not_le] at hz
      exact hz.le)
  have h78 : closedBall (0 : ℂ) (7 / 8) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by norm_num)
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z χ.contDiffAt).mul
        (hg.contDiffAt (hU.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have : z ∉ closedBall (0 : ℂ) (7 / 8) := fun h ↦ hz (h1U (h78 h))
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds this] with y hy
      simp [hG, hχ0 y hy]
  have hsupp : Function.support G ⊆ closedBall (0 : ℂ) 1 := fun z hz ↦ by
    by_contra h
    exact hz (by simp [hG, hχ0 z fun h' ↦ h (h78 h')])
  have hGc : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp
  have hus : ContDiff ℝ (⊤ : ℕ∞) (TauCeti.cauchyTransform G) := hGc.contDiff_cauchyTransform hGs
  refine ⟨TauCeti.cauchyTransform G, hus, fun z hz ↦ ?_, fun p hp ↦ ?_⟩
  · rw [dbar_cauchyTransform (hGs.of_le (by exact_mod_cast le_top)) hGc]
    have h1 : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [hG, h1]
  set T : ℂ → ℝ≥0∞ := fun z ↦ ∫⁻ y, ‖κ (z - y)‖ₑ * ‖G y‖ₑ
  have hpt : ∀ z ∈ ball (0 : ℂ) (3 / 4), ‖TauCeti.cauchyTransform G z‖ₑ ≤ c * ‖T z‖ₑ := by
    intro z hz
    rw [TauCeti.cauchyTransform_apply, eNorm_smul, eNorm_eq_self]
    have hc : ‖(Real.pi : ℂ)⁻¹‖ₑ = c := by
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rfl
    rw [hc]
    refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun y ↦ ?_)) _
    rw [eNorm_smul]
    by_cases hy : G y = 0
    · simp [hy]
    have hzy : z - y ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff]
      have h1 := mem_closedBall_zero_iff.1 (hsupp hy)
      have h2 := mem_ball_zero_iff.1 hz
      exact (norm_sub_le _ _).trans (by linarith)
    rw [hκ, TauCeti.truncatedCauchyKernel_def, indicator_of_mem hzy]
  have hum : AEStronglyMeasurable (TauCeti.cauchyTransform G)
      (volume.restrict (ball (0 : ℂ) (3 / 4))) := hus.continuous.aestronglyMeasurable
  have hschur : eLpNorm T p volume ≤ M * eLpNorm (fun y ↦ ‖G y‖ₑ) p volume := by
    refine OC.schur_test_le_max (ν := volume) (k := fun x y ↦ ‖κ (x - y)‖ₑ)
      ((hκm.comp (measurable_fst.sub measurable_snd)).eNorm)
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun y ↦ ?_)
      hGs.continuous.eNorm.aemeasurable hp
    · exact (lintegral_sub_left_eq_self (fun z ↦ ‖κ z‖ₑ) x).le
    · exact (lintegral_sub_right_eq_self (fun z ↦ ‖κ z‖ₑ) y).le
  have hGle : eLpNorm G p volume ≤ eLpNorm g p (volume.restrict (closedBall 0 1)) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hGs.continuous.aestronglyMeasurable hsupp]
    refine eLpNorm_mono hGs.continuous.aestronglyMeasurable fun z ↦ ?_
    rw [hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := T) (c := c) hum
    ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hpt)) p).trans ?_
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc, ENNReal.coe_toNNReal hMt]
  refine mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (hschur.trans (mul_le_mul_right ?_ _))) _
  rwa [eLpNorm_eNorm G hGs.continuous.aestronglyMeasurable]

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
/-- A solution of the rescaled equation on the disc of radius `3/4`, read in the chart, solves
`∂̄v = η` on the corresponding disc of the chart. -/
private theorem isDbarSol_rescaled {e : OpenPartialHomeomorph X ℂ} (heM : e ∈ charts X) {a : ℂ}
    {r : ℝ} (hr : 0 < r) {η : Form01 X} {u : ℂ → ℂ} (hus : ContDiff ℝ (⊤ : ℕ∞) u)
    (hud : ∀ z ∈ ball (0 : ℂ) (3 / 4), dbar u z = r * η.coeff e (e.symm (a + r * z))) :
    IsSmoothOn (e.source ∩ e ⁻¹' ball a (3 / 4 * r)) (fun y ↦ u ((e y - a) / r)) ∧
      IsDbarSol (e.source ∩ e ⁻¹' ball a (3 / 4 * r)) (fun y ↦ u ((e y - a) / r)) η := by
  set W := e.source ∩ e ⁻¹' ball a (3 / 4 * r)
  have hWo : IsOpen W := e.isOpen_inter_preimage isOpen_ball
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set v : X → ℂ := fun y ↦ u ((e y - a) / r) with hv
  have hζ : ∀ y ∈ W, (e y - a) / r ∈ ball (0 : ℂ) (3 / 4) := fun y hy ↦ by
    have h := mem_ball.1 hy.2
    rw [dist_eq_norm] at h
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr]
    exact h
  have hvs : IsSmoothOn W v := by
    have hzd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ (e y - a) / r) W := by
      have h1 : Differentiable ℂ fun z : ℂ ↦ (z - a) / r := by fun_prop
      exact (h1.differentiableOn (s := univ)).mdifferentiableOn.comp
        (((contMDiffOn_of_mem_maximalAtlas heM).mdifferentiableOn one_ne_zero).mono
          inter_subset_left) (fun _ _ ↦ mem_univ _) |>.congr fun _ _ ↦ rfl
    exact hus.contMDiff.comp_contMDiffOn (hzd.isSmoothOn hWo)
  -- the equation in the chart `e`
  have hchart : ∀ y ∈ W, (Form01.dbar v).coeff e y = η.coeff e y := by
    intro y hy
    set h : ℂ → ℂ := fun z ↦ (z - a) / r with hh
    have hhd : HasDerivAt h (1 / r) (e y) := ((hasDerivAt_id (e y)).sub_const a).div_const _
    have hev : v ∘ e.symm =ᶠ[𝓝 (e y)] u ∘ h := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hy.1)] with z hz
      simp only [hv, hh, Function.comp_apply, e.right_inv hz]
    change dbar (v ∘ e.symm) (e y) = _
    rw [dbar_congr hev]
    change dbar (fun z ↦ u (h z)) (e y) = _
    rw [dbar_comp_of_differentiableAt (hus.differentiable (by simp) _)
      hhd.differentiableAt, hhd.deriv, hud _ (hζ y hy)]
    have h1 : a + r * ((e y - a) / r) = e y := by
      rw [mul_div_cancel₀ _ hr', add_sub_cancel]
    rw [map_div₀, map_one, Complex.conj_ofReal]
    simp only [h1, e.left_inv hy.1]
    field_simp
  have hsol : IsDbarSol W v η := by
    intro e' he' x hx
    have h := IsSmoothOn.isDbarSol hWo hvs e' he' x hx
    refine ⟨h.1, h.2.trans ?_⟩
    have h1 := (Form01.dbar v).change e heM e' he' x hx.2.1 hx.1
    have h2 := η.change e heM e' he' x hx.2.1 hx.1
    rw [hchart x hx.2, h2] at h1
    exact (mul_right_cancel₀ (star_ne_zero.2 (deriv_transition_ne_zero heM he' hx.2.1 hx.1))
      h1).symm
  exact ⟨hvs, hsol⟩

/-- The rescaled coefficient of a form on the closed unit disc is bounded in `L^p` by the norm of
the form. -/
private theorem exists_eLpNorm_rescaled_coeff_le {V : Set X} (hV : IsOpen V)
    (hf : HasFunction (closure V)) (hc : IsCompact (closure V)) {w : X → ℝ}
    (hw : ContinuousOn w V) {σ : Measure X} (hσ : IsLocallyLebesgue V σ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall a r ⊆ e.target ∩ e.symm ⁻¹' V) :
    ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn V →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun ζ : ℂ ↦ (r : ℂ) * η.coeff e (e.symm (a + r * ζ)))
          ((fun ζ : ℂ ↦ a + r * ζ) ⁻¹' (e.target ∩ e.symm ⁻¹' V)) ∧
        eLpNorm (fun ζ : ℂ ↦ (r : ℂ) * η.coeff e (e.symm (a + r * ζ))) p
          (volume.restrict (closedBall 0 1)) ≤ C * lpNorm V w σ p (η.lengthC V) := by
  have heM : e ∈ charts X := IsManifold.subset_maximalAtlas he
  set L' := e.symm '' closedBall a r
  have hL'c : IsCompact L' := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono fun z hz ↦ (hsub hz).1)
  have hL'V : L' ⊆ V ∩ e.source := image_subset_iff.2 fun z hz ↦
    ⟨(hsub hz).2, e.map_target (hsub hz).1⟩
  obtain ⟨d, hd, D, hD, hdens⟩ := exists_hypDensity_bounds hV hf heM hL'c hL'V
  obtain ⟨E, hE, hEb⟩ := exists_exp_abs_le hw (hL'V.trans inter_subset_left) hL'c
  obtain ⟨-, k, hk⟩ := hσ.exists_eLpNorm_le he hsub (isCompact_closedBall _ _)
  obtain ⟨Ca, hCa⟩ := exists_eLpNorm_comp_affine_le a hr
  refine ⟨(r * D * E).toNNReal * Ca * k, fun η hη ↦ ?_⟩
  set N := lpNorm V w σ p (η.lengthC V)
  set g : ℂ → ℂ := fun ζ ↦ (r : ℂ) * η.coeff e (e.symm (a + r * ζ)) with hg
  set U := (fun ζ : ℂ ↦ a + r * ζ) ⁻¹' (e.target ∩ e.symm ⁻¹' V)
  have hAff : ∀ ζ ∈ closedBall (0 : ℂ) 1, a + r * ζ ∈ closedBall a r := fun ζ hζ ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hζ)
  have h1U : closedBall (0 : ℂ) 1 ⊆ U := fun ζ hζ ↦ hsub (hAff ζ hζ)
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g U := by
    have haff : ContDiff ℝ (⊤ : ℕ∞) fun ζ : ℂ ↦ a + r * ζ :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    exact contDiffOn_const.mul ((hη e heM).comp haff.contDiffOn fun ζ hζ ↦ hζ)
  refine ⟨hgs, ?_⟩
  set H₀ := V.indicator fun x ↦ η.lengthC V x * (Real.exp (-w x) : ℝ) with hH₀
  have hH₀m : Measurable H₀ := measurable_indicator_mul_exp hV hw
    (measOn_lengthC_of_isOpen hV hc hη)
  have hgle : eLpNorm g p (volume.restrict (closedBall 0 1))
      ≤ (r * D * E).toNNReal * (Ca * (k * N)) := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (closedBall (0 : ℂ) 1)) :=
      (hgs.continuousOn.mono h1U).aestronglyMeasurable measurableSet_closedBall
    have hpre : closedBall (0 : ℂ) 1 ⊆ (fun ζ : ℂ ↦ a + r * ζ) ⁻¹' closedBall a r := hAff
    have h1 : eLpNorm g p (volume.restrict (closedBall 0 1))
        ≤ (r * D * E).toNNReal * eLpNorm (fun ζ ↦ (H₀ ∘ e.symm) (a + r * ζ)) p
          (volume.restrict (closedBall 0 1)) := by
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hmeas ?_ p).trans_eq
        (by rw [ENNReal.smul_def, smul_eq_mul])
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ1
      set x := e.symm (a + r * ζ) with hx
      have hxL : x ∈ L' := mem_image_of_mem _ (hAff ζ hζ1)
      have hxV := (hL'V hxL).1
      have hco : ‖η.coeff e x‖ ≤ D * ‖η.lengthC V x‖ := by
        have hxe := (hL'V hxL).2
        have h0 : hypDensity V e x ≠ 0 := fun h ↦ by
          have := (hdens x hxL).1
          rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
          linarith
        have ht : hypDensity V e x ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdens x hxL).2
        have hmul : ENNReal.ofReal ‖η.coeff e x‖ = η.length V x * hypDensity V e x := by
          rw [Form01.length_eq heM hxe, ENNReal.div_mul_cancel h0 ht]
        have h2 := congrArg ENNReal.toReal hmul
        rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul] at h2
        rw [h2, Form01.lengthC, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          mul_comm (D : ℝ)]
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hD.le (hdens x hxL).2)
          ENNReal.toReal_nonneg
      have hH : ‖η.lengthC V x‖ ≤ E * ‖H₀ x‖ := by
        rw [hH₀, indicator_of_mem hxV]
        exact norm_le_mul_norm_mul_exp (hEb x hxL).1 _
      rw [Function.comp_apply, ← hx, hg]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), coe_nnNorm,
        coe_nnNorm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hco.trans (mul_le_mul_of_nonneg_left hH hD.le)) hr.le
    refine h1.trans (mul_le_mul_right ?_ _)
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hpre le_rfl)).trans
      ((hCa p hp _ _).trans (mul_le_mul_right ((hk p hp H₀ hH₀m).1.trans
        (mul_le_mul_right (le_of_eq ?_) _)) _))
    rfl
  refine hgle.trans_eq ?_
  push_cast
  ring

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A continuous function on the plane, read in the rescaled chart and restricted to the disc of
radius `3 r / 4`, has weighted `L^p` norm bounded by its `L^p` norm on the disc of radius `3/4`. -/
private theorem exists_lpNorm_rescaled_le {V : Set X} (hV : IsOpen V) {w : X → ℝ}
    (hw : ContinuousOn w V) {σ : Measure X} (hσ : IsLocallyLebesgue V σ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall a r ⊆ e.target ∩ e.symm ⁻¹' V) :
    ∃ C : ℝ≥0, ∀ u : ℂ → ℂ, Continuous u →
      lpNorm V w σ p ((e.source ∩ e ⁻¹' ball a (3 / 4 * r)).indicator
          fun y ↦ u ((e y - a) / r))
        ≤ C * eLpNorm u p (volume.restrict (ball 0 (3 / 4))) := by
  set W := e.source ∩ e ⁻¹' ball a (3 / 4 * r)
  have hWo : IsOpen W := e.isOpen_inter_preimage isOpen_ball
  have h34 : closedBall a (3 / 4 * r) ⊆ closedBall a r := closedBall_subset_closedBall (by linarith)
  have hWV : W ⊆ V := fun x hx ↦ by
    have h := (hsub (h34 (ball_subset_closedBall hx.2))).2
    rwa [mem_preimage, e.left_inv hx.1] at h
  set L' := e.symm '' closedBall a r
  have hL'c : IsCompact L' := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono fun z hz ↦ (hsub hz).1)
  have hL'V : L' ⊆ V := image_subset_iff.2 fun z hz ↦ (hsub hz).2
  obtain ⟨E, hE, hEb⟩ := exists_exp_abs_le hw hL'V hL'c
  obtain ⟨-, k₂, hk₂⟩ := hσ.exists_eLpNorm_le he (h34.trans hsub) (isCompact_closedBall _ _)
  set b : ℂ := -a / r with hb
  obtain ⟨Cb, hCb⟩ := exists_eLpNorm_comp_affine_le b (inv_pos.2 hr)
  have hBz : ∀ z : ℂ, b + ((r⁻¹ : ℝ) : ℂ) * z = (z - a) / r := fun z ↦ by
    rw [hb, Complex.ofReal_inv]
    ring
  refine ⟨E.toNNReal * Cb * k₂, fun u hu ↦ ?_⟩
  set v : X → ℂ := fun y ↦ u ((e y - a) / r) with hv
  have hvc : ContinuousOn v W := hu.comp_continuousOn
    (((e.continuousOn.mono inter_subset_left).sub continuousOn_const).div_const _)
  set H := V.indicator fun x ↦ W.indicator v x * (Real.exp (-w x) : ℝ) with hH
  have hHm : Measurable H := by
    refine measurable_indicator_mul_exp hV hw ?_
    unfold MeasOn
    rw [indicator_indicator, inter_eq_right.2 hWV]
    exact measOn_of_continuousOn hWo hvc
  set L₂ := closedBall a (3 / 4 * r)
  have hH2 : (e.source ∩ e ⁻¹' L₂).indicator H = H := by
    refine indicator_eq_self.2 fun x hx ↦ ?_
    by_contra hne
    refine hx ?_
    have : x ∉ W := fun h ↦ hne ⟨h.1, ball_subset_closedBall h.2⟩
    simp [hH, this]
  have h3 := (hk₂ p hp H hHm).2
  rw [hH2] at h3
  have h4 : eLpNorm (H ∘ e.symm) p (volume.restrict L₂)
      ≤ E.toNNReal * (Cb * eLpNorm u p (volume.restrict (ball 0 (3 / 4)))) := by
    set F : ℂ → ℂ := (ball a (3 / 4 * r)).indicator fun z ↦ u ((z - a) / r) with hF
    have h5 : eLpNorm (H ∘ e.symm) p (volume.restrict L₂)
        ≤ E.toNNReal * eLpNorm F p (volume.restrict L₂) := by
      have hm : AEStronglyMeasurable (H ∘ e.symm) (volume.restrict L₂) :=
        (hHm.comp_aemeasurable ((e.continuousOn_symm.mono fun z hz ↦
          (hsub (h34 hz)).1).aemeasurable measurableSet_closedBall)).aestronglyMeasurable
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := F) (c := E.toNNReal) hm ?_
        p).trans_eq (by rw [ENNReal.smul_def, smul_eq_mul])
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      have hzt := (hsub (h34 hz))
      have hxV : e.symm z ∈ V := hzt.2
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hE.le, coe_nnNorm, coe_nnNorm,
        Function.comp_apply, hH, indicator_of_mem hxV]
      by_cases hzb : z ∈ ball a (3 / 4 * r)
      · have hxW : e.symm z ∈ W := ⟨e.map_target hzt.1, by rwa [mem_preimage, e.right_inv hzt.1]⟩
        rw [indicator_of_mem hxW, hF, indicator_of_mem hzb, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
        have hxL : e.symm z ∈ L' := mem_image_of_mem _ (h34 hz)
        rw [hv]
        simp only [e.right_inv hzt.1]
        exact mul_le_mul_of_nonneg_right (hEb _ hxL).2 (norm_nonneg _)
      · have hxW : e.symm z ∉ W := fun h ↦ hzb (by
          have := h.2
          rwa [mem_preimage, e.right_inv hzt.1] at this)
        rw [indicator_of_notMem hxW, zero_mul, norm_zero]
        positivity
    refine h5.trans (mul_le_mul_right ?_ _)
    have h6 : eLpNorm F p (volume.restrict L₂) ≤ eLpNorm (fun z ↦ u ((z - a) / r)) p
        (volume.restrict (ball a (3 / 4 * r))) := by
      rw [hF, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
        Measure.restrict_restrict measurableSet_ball]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
    have hpre : (fun z : ℂ ↦ b + ((r⁻¹ : ℝ) : ℂ) * z) ⁻¹' ball 0 (3 / 4)
        = ball a (3 / 4 * r) := by
      ext z
      rw [mem_preimage, hBz, mem_ball_zero_iff, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr.le, div_lt_iff₀ hr, mem_ball, dist_eq_norm]
    have h7 := hCb p hp (ball 0 (3 / 4)) u
    rw [hpre] at h7
    simp only [hBz] at h7
    exact h6.trans h7
  have e1 : lpNorm V w σ p (W.indicator v) = eLpNorm H p σ := rfl
  rw [e1]
  refine h3.trans ((mul_le_mul_right h4 _).trans_eq ?_)
  push_cast
  ring

/-- Local solutions of `∂̄w = η` on a disc of a chart, bounded in the `L^p` norm by the norm of the
form. -/
theorem exists_chart_solution {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    (hc : IsCompact (closure V)) {w : X → ℝ} (hw : ContinuousOn w V)
    {σ : Measure X} (hσ : IsLocallyLebesgue V σ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall a r ⊆ e.target ∩ e.symm ⁻¹' V) :
    ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn V → lpNorm V w σ p (η.lengthC V) < ⊤ →
      ∃ v : X → ℂ, IsSmoothOn (e.source ∩ e ⁻¹' ball a (3 / 4 * r)) v ∧
        IsDbarSol (e.source ∩ e ⁻¹' ball a (3 / 4 * r)) v η ∧
        lpNorm V w σ p ((e.source ∩ e ⁻¹' ball a (3 / 4 * r)).indicator v)
          ≤ C * lpNorm V w σ p (η.lengthC V) := by
  obtain ⟨A, hA⟩ := exists_cauchy_solution
  obtain ⟨Cg, hCg⟩ := exists_eLpNorm_rescaled_coeff_le hV hf hc hw hσ hp he hr hsub
  obtain ⟨Cv, hCv⟩ := exists_lpNorm_rescaled_le hV hw hσ hp he hr hsub
  have heM : e ∈ charts X := IsManifold.subset_maximalAtlas he
  refine ⟨Cv * A * Cg, fun η hη _ ↦ ?_⟩
  obtain ⟨hgs, hgle⟩ := hCg η hη
  have hUo : IsOpen ((fun ζ : ℂ ↦ a + r * ζ) ⁻¹' (e.target ∩ e.symm ⁻¹' V)) :=
    (e.isOpen_inter_preimage_symm hV).preimage (by fun_prop)
  have h1U : closedBall (0 : ℂ) 1 ⊆ (fun ζ : ℂ ↦ a + r * ζ) ⁻¹' (e.target ∩ e.symm ⁻¹' V) :=
    fun ζ hζ ↦ hsub (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hζ))
  obtain ⟨u, hus, hud, hub⟩ := hA _ _ hUo h1U hgs
  obtain ⟨hvs, hsol⟩ := isDbarSol_rescaled heM hr hus hud
  refine ⟨_, hvs, hsol, (hCv u hus.continuous).trans ?_⟩
  refine (mul_le_mul_right ((hub p hp).trans (mul_le_mul_right hgle _)) _).trans_eq ?_
  push_cast
  ring

omit [MeasurableSpace X] [BorelSpace X] in
/-- Where the length of a form vanishes, so do its coefficients. -/
theorem Form01.coeff_eq_zero_of_length_eq_zero {V : Set X} (hV : IsOpen V)
    (hf : HasFunction (closure V))
    {η : Form01 X} {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {x : X} (hxV : x ∈ V)
    (hxe : x ∈ e.source) (h : η.length V x = 0) : η.coeff e x = 0 := by
  obtain ⟨d, -, D, -, hdens⟩ := exists_hypDensity_bounds hV hf he (isCompact_singleton (x := x))
    (singleton_subset_iff.2 ⟨hxV, hxe⟩)
  have ht : hypDensity V e x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdens x rfl).2
  rw [Form01.length_eq he hxe, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · rwa [ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h
  · exact (ht h).elim

/-! ### Gluing the local solutions -/

omit [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A smooth function times a function smooth on `W`, with the first one supported in `W`, is
smooth everywhere. -/
theorem isSmoothOn_mul_of_tsupport_subset {V W : Set X} (hW : IsOpen W) {χ : X → ℝ}
    (hχ : IsSmoothOn univ fun x ↦ (χ x : ℂ)) (hsub : tsupport χ ⊆ W) {v : X → ℂ}
    (hv : IsSmoothOn W v) : IsSmoothOn V fun y ↦ (χ y : ℂ) * v y := by
  intro y _
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hy : y ∈ W
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (fun x ↦ (χ x : ℂ)) y :=
      hχ.contMDiffAt univ_mem
    have h2 := hv.contMDiffAt (hW.mem_nhds hy)
    exact (contDiff_mul : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun q : ℂ × ℂ ↦ q.1 * q.2).contMDiff.contMDiffAt.comp y (h1.prodMk_space h2)
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have : y ∉ tsupport χ := fun h ↦ hy (hsub h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with z hz
    simp [hz]

omit [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A function which vanishes near `x`, read in a chart, vanishes near the image of `x`. -/
theorem comp_symm_eventuallyEq_zero {f : OpenPartialHomeomorph X ℂ} {x : X} (hx : x ∈ f.source)
    {g : X → ℂ} (hg : ∀ᶠ y in 𝓝 x, g y = 0) : g ∘ f.symm =ᶠ[𝓝 (f x)] fun _ ↦ 0 := by
  have hc : ContinuousAt f.symm (f x) := f.continuousAt_symm (f.map_source hx)
  have h : ∀ᶠ y in 𝓝 (f.symm (f x)), g y = 0 := by rwa [f.left_inv hx]
  exact hc.eventually h

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] [IsManifold 𝓘(ℂ) 1 X] in
/-- Off the supports of the cut-offs the correction of the form by the glued solution is zero. -/
theorem coeff_sub_dbar_sum_of_notMem {ι : Type} [Fintype ι] {χ : ι → X → ℝ} {v : ι → X → ℂ}
    (η : Form01 X) {f : OpenPartialHomeomorph X ℂ} {x : X} (hxf : x ∈ f.source)
    (hx : ∀ i, x ∉ tsupport (χ i)) :
    (η - Form01.dbar fun y ↦ ∑ i, (χ i y : ℂ) * v i y).coeff f x = η.coeff f x := by
  have h : ∀ᶠ y in 𝓝 x, ∑ i, (χ i y : ℂ) * v i y = 0 := by
    have : ∀ᶠ y in 𝓝 x, ∀ i, χ i y = 0 :=
      eventually_all.2 fun i ↦ notMem_tsupport_iff_eventuallyEq.1 (hx i)
    filter_upwards [this] with y hy
    simp [hy]
  change η.coeff f x - dbar ((fun y ↦ ∑ i, (χ i y : ℂ) * v i y) ∘ f.symm) (f x) = _
  rw [dbar_congr (comp_symm_eventuallyEq_zero hxf h), dbar_const, sub_zero]

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
/-- A smooth function on the surface is differentiable when read in a chart. -/
private theorem differentiableAt_cutoff_comp_symm {χ : X → ℝ}
    (hχ : IsSmoothOn univ fun x ↦ (χ x : ℂ)) {f : OpenPartialHomeomorph X ℂ} (hfc : f ∈ charts X)
    {x : X} (hxf : x ∈ f.source) :
    DifferentiableAt ℝ ((fun y ↦ (χ y : ℂ)) ∘ f.symm) (f x) := by
  have h := (isSmoothOn_iff isOpen_univ).1 hχ f hfc
  rw [preimage_univ, inter_univ] at h
  exact (h.contDiffAt (f.open_target.mem_nhds (f.map_source hxf))).differentiableAt (by simp)

/-- `∂̄` commutes with finite sums of differentiable functions. -/
private theorem dbar_finsetSum {ι : Type} [Fintype ι] {a : ι → ℂ → ℂ} {z : ℂ}
    (ha : ∀ j, DifferentiableAt ℝ (a j) z) :
    dbar (fun z ↦ ∑ j, a j z) z = ∑ j, dbar (a j) z := by
  simp only [dbar, fderiv_fun_sum fun j _ ↦ ha j, _root_.sum_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
/-- The formula for the correction of `η` by the glued solution, in a chart. -/
private theorem coeff_sub_dbar_sum {V : Set X} (hV : IsOpen V) {ι : Type} [Fintype ι]
    {η : Form01 X} {W : ι → Set X} (hWo : ∀ i, IsOpen (W i)) {χ : ι → X → ℝ}
    (hχs : ∀ i, IsSmoothOn univ fun x ↦ (χ i x : ℂ)) (hTW : ∀ i, tsupport (χ i) ⊆ W i)
    {v : ι → X → ℂ} (hvs : ∀ i, IsSmoothOn (W i) (v i)) (hvd : ∀ i, IsDbarSol (W i) (v i) η)
    {f : OpenPartialHomeomorph X ℂ} (hfc : f ∈ charts X) {x : X} (hxV : x ∈ V)
    (hxf : x ∈ f.source) :
    (η - Form01.dbar fun y ↦ ∑ i, (χ i y : ℂ) * v i y).coeff f x
      = η.coeff f x * (1 - ∑ j, (χ j x : ℂ))
        - ∑ j, v j x * dbar ((fun y ↦ (χ j y : ℂ)) ∘ f.symm) (f x) := by
  set D' : ι → ℂ := fun j ↦ dbar ((fun y ↦ (χ j y : ℂ)) ∘ f.symm) (f x)
  set g : ι → X → ℂ := fun i y ↦ (χ i y : ℂ) * v i y with hg
  have hgs : ∀ i, IsSmoothOn V (g i) := fun i ↦
    isSmoothOn_mul_of_tsupport_subset (hWo i) (hχs i) (hTW i) (hvs i)
  have hgdiff : ∀ j, DifferentiableAt ℝ (g j ∘ f.symm) (f x) := fun j ↦
    (IsSmoothOn.isDbarSol hV (hgs j) f hfc x ⟨hxf, hxV⟩).1
  have hterm : ∀ j, dbar (g j ∘ f.symm) (f x) = (χ j x : ℂ) * η.coeff f x + v j x * D' j := by
    intro j
    by_cases hxT : x ∈ tsupport (χ j)
    · have h1 := hvd j f hfc x ⟨hxf, hTW j hxT⟩
      change dbar (fun z ↦ ((fun y ↦ (χ j y : ℂ)) ∘ f.symm) z * (v j ∘ f.symm) z) (f x) = _
      rw [dbar_mul (differentiableAt_cutoff_comp_symm (hχs j) hfc hxf) h1.1, h1.2,
        Function.comp_apply, Function.comp_apply, f.left_inv hxf, add_comm, mul_comm (D' j)]
    · have hz : ∀ᶠ y in 𝓝 x, χ j y = 0 := notMem_tsupport_iff_eventuallyEq.1 hxT
      have e1 : g j ∘ f.symm =ᶠ[𝓝 (f x)] fun _ ↦ 0 :=
        comp_symm_eventuallyEq_zero hxf (hz.mono fun y hy ↦ by simp [hg, hy])
      have e2 : (fun y ↦ (χ j y : ℂ)) ∘ f.symm =ᶠ[𝓝 (f x)] fun _ ↦ 0 :=
        comp_symm_eventuallyEq_zero hxf (hz.mono fun y hy ↦ by simp [hy])
      have hD : D' j = 0 := by
        change dbar _ _ = 0
        rw [dbar_congr e2, dbar_const]
      rw [dbar_congr e1, dbar_const, hD, hz.self_of_nhds, Complex.ofReal_zero, zero_mul,
        mul_zero, add_zero]
  have h1 : dbar ((fun y ↦ ∑ i, g i y) ∘ f.symm) (f x) = ∑ j, dbar (g j ∘ f.symm) (f x) :=
    dbar_finsetSum hgdiff
  change η.coeff f x - dbar ((fun y ↦ ∑ i, g i y) ∘ f.symm) (f x) = _
  rw [h1, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
/-- Where the cut-offs sum to one, their `∂̄` derivatives sum to zero. -/
private theorem sum_dbar_cutoff_eq_zero {ι : Type} [Fintype ι] {χ : ι → X → ℝ}
    (hχs : ∀ i, IsSmoothOn univ fun x ↦ (χ i x : ℂ)) {O : Set X} (hOo : IsOpen O)
    (hO1 : ∀ x ∈ O, ∑ i, χ i x = 1) {f : OpenPartialHomeomorph X ℂ} (hfc : f ∈ charts X) {x : X}
    (hxf : x ∈ f.source) (hxO : x ∈ O) :
    ∑ j, dbar ((fun y ↦ (χ j y : ℂ)) ∘ f.symm) (f x) = 0 := by
  have e : (fun z ↦ ∑ j, ((fun y ↦ (χ j y : ℂ)) ∘ f.symm) z) =ᶠ[𝓝 (f x)] fun _ ↦ 1 := by
    have hc' : ContinuousAt f.symm (f x) := f.continuousAt_symm (f.map_source hxf)
    have h' : ∀ᶠ y in 𝓝 (f.symm (f x)), y ∈ O := by
      rw [f.left_inv hxf]
      exact hOo.mem_nhds hxO
    filter_upwards [hc'.eventually h'] with z hz
    simp only [Function.comp_apply, ← Complex.ofReal_sum, hO1 _ hz, Complex.ofReal_one]
  rw [← dbar_finsetSum fun j ↦ differentiableAt_cutoff_comp_symm (hχs j) hfc hxf,
    dbar_congr e, dbar_const]

/-- The correction of `η` by the glued solution is a combination of the derivatives of the
cut-offs, with coefficients bounded by the norm of the data. -/
theorem exists_coeff_sub_dbar_sum {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    {N : (X → ℂ) → ℝ≥0∞} (hN : IsWeightedNorm V N) {ι : Type} [Fintype ι] {η : Form01 X}
    {K O : Set X} (hK : IsCompact K) (hOo : IsOpen O) (hKO : K ⊆ O)
    (h0 : ∀ x ∈ V, x ∉ K → η.length V x = 0) {W : ι → Set X} (hWo : ∀ i, IsOpen (W i))
    (hWV : ∀ i, W i ⊆ V) {χ : ι → X → ℝ} (hχs : ∀ i, IsSmoothOn univ fun x ↦ (χ i x : ℂ))
    (hO1 : ∀ x ∈ O, ∑ i, χ i x = 1) (hTW : ∀ i, tsupport (χ i) ⊆ W i) {v : ι → X → ℂ}
    (hvs : ∀ i, IsSmoothOn (W i) (v i)) (hvd : ∀ i, IsDbarSol (W i) (v i) η) {B : ℝ≥0∞}
    {C : ι → ℝ≥0} (hvN : ∀ i, N ((W i).indicator (v i)) ≤ C i * B) {E : ι → ι → ℝ≥0}
    (hE : ∀ i j g, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (W i ∩ W j) →
      ∀ x ∈ tsupport (χ i) ∩ tsupport (χ j), ‖g x‖ₑ ≤ E i j * N ((W i ∩ W j).indicator g))
    {F : ι → ℝ≥0} (hF : ∀ i g, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (W i \ K) →
      ∀ x ∈ tsupport (χ i) \ O, ‖g x‖ₑ ≤ F i * N ((W i \ K).indicator g))
    {f : OpenPartialHomeomorph X ℂ} (hfc : f ∈ charts X) {x : X} (hxV : x ∈ V)
    (hxf : x ∈ f.source) :
    ∃ a : ι → ℂ, (η - Form01.dbar fun y ↦ ∑ i, (χ i y : ℂ) * v i y).coeff f x
        = -∑ j, a j * dbar ((fun y ↦ (χ j y : ℂ)) ∘ f.symm) (f x) ∧
      ∀ j, x ∈ tsupport (χ j) →
        ‖a j‖ₑ ≤ ((∑ i, ∑ j, E i j * (C i + C j)) + ∑ i, F i * C i : ℝ≥0) * B := by
  have hco := coeff_sub_dbar_sum hV (χ := χ) hWo hχs hTW hvs hvd hfc hxV hxf
  set D' : ι → ℂ := fun j ↦ dbar ((fun y ↦ (χ j y : ℂ)) ∘ f.symm) (f x)
  have hvm : ∀ i, MeasOn V ((W i).indicator (v i)) := fun i ↦ by
    unfold MeasOn
    rw [indicator_indicator, inter_eq_right.2 (hWV i)]
    exact measOn_of_continuousOn (hWo i) (hvs i).continuousOn
  by_cases hxO : x ∈ O
  · have h1 : ∑ j, (χ j x : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hO1 x hxO, Complex.ofReal_one]
    have h2 : ∑ j, D' j = 0 := sum_dbar_cutoff_eq_zero hχs hOo hO1 hfc hxf hxO
    obtain ⟨k, hk⟩ : ∃ k, χ k x ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at h1
    have hxk : x ∈ tsupport (χ k) := subset_tsupport _ hk
    refine ⟨fun j ↦ v j x - v k x, ?_, fun j hxj ↦ ?_⟩
    · rw [hco, h1, sub_self, mul_zero, zero_sub]
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, D'] at h2 ⊢
      rw [h2, mul_zero, sub_zero]
    have hhol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v j - v k) (W j ∩ W k) := by
      refine (isDbarSol_zero_iff ((hWo j).inter (hWo k))).1 ?_
      have h3 : IsDbarSol (W j ∩ W k) (v j) η := fun f' hf' y hy ↦
        hvd j f' hf' y ⟨hy.1, hy.2.1⟩
      have h4 : IsDbarSol (W j ∩ W k) (v k) η := fun f' hf' y hy ↦
        hvd k f' hf' y ⟨hy.1, hy.2.2⟩
      have := h3.sub h4
      rwa [sub_self] at this
    refine (hE j k _ hhol x ⟨hxj, hxk⟩).trans ?_
    have hle : N ((W j ∩ W k).indicator (v j - v k)) ≤ (C j + C k) * B := by
      have hm : MeasOn V ((W j ∩ W k).indicator (v j - v k)) := by
        unfold MeasOn
        rw [indicator_indicator, inter_eq_right.2 (inter_subset_left.trans (hWV j))]
        exact measOn_of_holo ((hWo j).inter (hWo k)) hhol
      have h5 : N ((W j ∩ W k).indicator (v j - v k))
          ≤ ∑ m : Fin 2, N (![(W j).indicator (v j), (W k).indicator (v k)] m) := by
        refine hN.le_sum _ hm (fun m _ ↦ ?_) fun y _ ↦ ?_
        · fin_cases m
          exacts [hvm j, hvm k]
        rw [Fin.sum_univ_two]
        by_cases hy : y ∈ W j ∩ W k
        · rw [indicator_of_mem hy]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, indicator_of_mem hy.1,
            indicator_of_mem hy.2]
          exact norm_sub_le _ _
        · rw [indicator_of_notMem hy, norm_zero]
          positivity
      rw [Fin.sum_univ_two] at h5
      rw [add_mul]
      exact h5.trans (add_le_add (hvN j) (hvN k))
    refine (mul_le_mul_right hle _).trans ?_
    rw [← ENNReal.coe_add, ← mul_assoc, ← ENNReal.coe_mul]
    refine mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _
    refine le_trans ?_ le_self_add
    exact (Finset.single_le_sum (f := fun m ↦ E j m * (C j + C m)) (fun _ _ ↦ zero_le)
      (Finset.mem_univ k)).trans (Finset.single_le_sum
        (f := fun n ↦ ∑ m, E n m * (C n + C m)) (fun _ _ ↦ zero_le) (Finset.mem_univ j))
  · have hxK : x ∉ K := fun h ↦ hxO (hKO h)
    have hηc : η.coeff f x = 0 :=
      Form01.coeff_eq_zero_of_length_eq_zero hV hf hfc hxV hxf (h0 x hxV hxK)
    refine ⟨fun j ↦ v j x, by rw [hco, hηc, zero_mul, zero_sub], fun j hxj ↦ ?_⟩
    have hhol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v j) (W j \ K) := by
      refine (isDbarSol_zero_iff ((hWo j).sdiff hK.isClosed)).1 fun f' hf' y hy ↦ ?_
      have h3 := hvd j f' hf' y ⟨hy.1, hy.2.1⟩
      refine ⟨h3.1, h3.2.trans ?_⟩
      exact Form01.coeff_eq_zero_of_length_eq_zero hV hf hf' (hWV j hy.2.1) hy.1
        (h0 y (hWV j hy.2.1) hy.2.2)
    refine (hF j _ hhol x ⟨hxj, hxO⟩).trans ?_
    have hle : N ((W j \ K).indicator (v j)) ≤ C j * B := by
      have hm : MeasOn V ((W j \ K).indicator (v j)) := by
        unfold MeasOn
        rw [indicator_indicator, inter_eq_right.2 (sdiff_subset.trans (hWV j))]
        exact measOn_of_holo ((hWo j).sdiff hK.isClosed) hhol
      refine (hN.mono _ _ hm fun y _ ↦ ?_).trans (hvN j)
      exact norm_indicator_le_of_subset sdiff_subset _ _
    refine (mul_le_mul_right hle _).trans ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
    refine mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _
    refine le_trans ?_ le_add_self
    exact Finset.single_le_sum (f := fun n ↦ F n * C n) (fun _ _ ↦ zero_le) (Finset.mem_univ j)

end FRS
