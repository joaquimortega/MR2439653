/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.Green
public import FiniteRiemannSurfaces.Disc.SamplingAux

/-!
# The mean value property of the kernel, and the setting of the averaging (blueprint M14, C1, C2)

The kernel `kap R` averages harmonic functions of the disc exactly. On a finite surface, C2 fixes
the radii near the ends where this can be used for the Green function of a large hyperbolic disc,
and locates the places where it cannot (the bad set of part B).
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

/-! ### The kernel -/

/-- The bound `-log tanh (1/4)` of the kernel `kap`. -/
noncomputable def kapBound : ℝ := -Real.log (Real.tanh (1 / 4))

/-- The hyperbolic tangent of a positive number is positive. -/
private theorem tanh_pos_of_pos {x : ℝ} (h : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 h) (Real.cosh_pos _)

/-- The kernel is nonnegative. -/
theorem kap_nonneg' (R : ℝ) (z w : ℂ) : 0 ≤ kap R z w := by
  unfold kap gR
  split_ifs
  exacts [le_max_left _ _, le_rfl]

/-- The kernel is at most the truncated Green function. -/
theorem kap_le_gR' (R : ℝ) (z w : ℂ) : kap R z w ≤ gR R (dd z w) := by
  unfold kap
  split_ifs
  exacts [le_rfl, le_max_left _ _]

/-- The kernel is symmetric. -/
theorem kap_symm (R : ℝ) (z w : ℂ) : kap R z w = kap R w z := by
  unfold kap
  rw [dd_symm]

/-- The kernel is bounded, uniformly in the radius. -/
theorem kap_le_kapBound {R : ℝ} (hR : 0 < R) (z w : ℂ) : kap R z w ≤ kapBound := by
  have h4 : 0 < Real.tanh (1 / 4) := tanh_pos_of_pos (by norm_num)
  have hB : 0 ≤ kapBound :=
    neg_nonneg.2 (Real.log_nonpos h4.le (Real.tanh_lt_one _).le)
  unfold kap
  split_ifs with h
  swap
  · exact hB
  refine max_le hB ?_
  have h1 : Real.log (Real.tanh (R / 2)) ≤ 0 :=
    Real.log_nonpos (tanh_pos_of_pos (by positivity)).le (Real.tanh_lt_one _).le
  have h2 : Real.log (Real.tanh (1 / 4)) ≤ Real.log (Real.tanh (dd z w / 2)) :=
    Real.log_le_log h4 (Real.tanh_strictMono.monotone (by linarith))
  unfold kapBound
  linarith

/-- The kernel vanishes at distance at least `R`. -/
theorem kap_eq_zero_of_le {R : ℝ} (hR : 0 < R) {z w : ℂ} (h : R ≤ dd z w) : kap R z w = 0 := by
  have h1 : Real.tanh (R / 2) ≤ Real.tanh (dd z w / 2) :=
    Real.tanh_strictMono.monotone (by linarith)
  have h2 : gR R (dd z w) = 0 :=
    max_eq_left (sub_nonpos.2 (Real.log_le_log (tanh_pos_of_pos (by positivity)) h1))
  exact le_antisymm (h2 ▸ kap_le_gR' R z w) (kap_nonneg' R z w)

/-- The kernel is measurable in both variables. -/
theorem measurable_kap_uncurry (R : ℝ) : Measurable fun p : ℂ × ℂ ↦ kap R p.1 p.2 := by
  have ha : Measurable Real.artanh := by
    unfold Real.artanh
    fun_prop
  have hd : Measurable fun p : ℂ × ℂ ↦ dd p.1 p.2 := by
    unfold dd
    simp only [TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
    exact (ha.comp (by fun_prop)).const_mul 2
  have hg : Measurable fun d ↦ gR R d := by
    unfold gR
    simp only [Real.tanh_eq_sinh_div_cosh]
    fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hd) (hg.comp hd) measurable_const

/-- The kernel with a fixed second point is measurable. -/
private theorem measurable_kap_left (R : ℝ) (l : ℂ) : Measurable fun w ↦ kap R w l :=
  (measurable_kap_uncurry R).comp (measurable_id.prodMk measurable_const)

/-- `areaDisc` is carried by the disc. -/
theorem ae_mem_disc_areaDisc : ∀ᵐ w ∂areaDisc, w ∈ 𝔻 :=
  Measure.ae_smul_measure ae_mem_ball_hyperbolicArea _

/-- The kernel is integrable. -/
private theorem integrable_kap_left {R : ℝ} (hR : 0 < R) {l : ℂ} (hl : l ∈ 𝔻) :
    Integrable (fun w ↦ kap R w l) areaDisc := by
  have hg : Integrable (fun w ↦ gR R (dd l w)) areaDisc := by
    refine Integrable.of_integral_ne_zero ?_
    rw [Disc.integral_gR hR hl]
    have : 0 < Real.log (Real.cosh (R / 2)) :=
      Real.log_pos (Real.one_lt_cosh.2 (by positivity))
    positivity
  refine hg.mono' (measurable_kap_left R l).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (kap_nonneg' _ _ _), kap_symm]
  exact kap_le_gR' _ _ _

/-- The average of the kernel is positive. -/
theorem integral_kap_pos {R : ℝ} (hR : 1 ≤ R) : 0 < ∫ w, kap R 0 w ∂areaDisc := by
  have h0 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hint : Integrable (fun w ↦ kap R 0 w) areaDisc := by
    simpa only [kap_symm R _ (0 : ℂ)] using integrable_kap_left (by linarith : 0 < R) h0
  refine (integral_pos_iff_support_of_nonneg (fun w ↦ kap_nonneg' R 0 w) hint).2 ?_
  -- the kernel is positive on an annulus, which has positive area
  set a := Real.tanh (1 / 4)
  set b := Real.tanh (1 / 2)
  have hab : a < b := Real.tanh_strictMono (by norm_num)
  have ha0 : 0 < a := tanh_pos_of_pos (by norm_num)
  set W : Set ℂ := {w | a < ‖w‖ ∧ ‖w‖ < b}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hWne : W.Nonempty := by
    refine ⟨(((a + b) / 2 : ℝ) : ℂ), ?_⟩
    have : ‖(((a + b) / 2 : ℝ) : ℂ)‖ = (a + b) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  have hWD : W ⊆ 𝔻 := fun w hw ↦ mem_ball_zero_iff.2 (hw.2.trans (Real.tanh_lt_one _))
  have hsub : W ⊆ Function.support fun w ↦ kap R 0 w := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hWD hw)
    have hmem : ‖w‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg w], hw1⟩
    have h1 : 1 / 4 < Real.artanh ‖w‖ := by
      have := (Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩ hmem).2 hw.1
      rwa [Real.artanh_tanh] at this
    have h2 : Real.artanh ‖w‖ < 1 / 2 := by
      have := (Real.artanh_lt_artanh_iff hmem ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).2 hw.2
      rwa [Real.artanh_tanh] at this
    have hd : dd 0 w / 2 = Real.artanh ‖w‖ := by rw [dd_zero_left]; ring
    have hlt : Real.tanh (dd 0 w / 2) < Real.tanh (R / 2) :=
      Real.tanh_strictMono (by rw [hd]; linarith)
    have hpos : 0 < Real.tanh (dd 0 w / 2) := tanh_pos_of_pos (by rw [hd]; linarith)
    have hk : 0 < kap R 0 w := by
      rw [kap, ite_eq_left (by linarith : 1 / 2 < dd 0 w)]
      exact lt_max_of_lt_right (sub_pos.2 (Real.log_lt_log hpos hlt))
    exact hk.ne'
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h ↦ ?_) (measure_mono hsub)
  rw [areaDisc, smul_apply, smul_eq_zero] at h
  rcases h with h | h
  · norm_num at h
  rw [hyperbolicArea, withDensity_apply_eq_zero (by fun_prop),
    Measure.restrict_apply' measurableSet_ball] at h
  refine (hW.measure_pos volume hWne).ne' (measure_mono_null ?_ h)
  intro w hw
  refine ⟨⟨?_, hw⟩, hWD hw⟩
  have h1 : 0 < 1 - ‖w‖ ^ 2 := one_sub_sq_pos (hWD hw)
  rw [mem_ofPred_eq, Ne, ENNReal.ofReal_eq_zero, not_le]
  positivity

/-! ### C1: the mean value property -/

/-- The hyperbolic area is invariant under the rotations. -/
private theorem integral_hyperbolicArea_rotation (a : Circle) (f : ℂ → ℝ) :
    ∫ w, f (rotation a w) ∂hyperbolicArea = ∫ w, f w ∂hyperbolicArea := by
  have hd : ∀ g : ℂ → ℝ, ∫ w, g w ∂hyperbolicArea
      = ∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2)⁻¹ ^ 2 * g w := by
    intro g
    rw [hyperbolicArea, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  have h := (rotation a).measurePreserving.setIntegral_preimage_emb
    (rotation a).toHomeomorph.measurableEmbedding
    (fun w ↦ (1 - ‖w‖ ^ 2)⁻¹ ^ 2 * f w) (ball (0 : ℂ) 1)
  have hpre : rotation a ⁻¹' ball (0 : ℂ) 1 = ball 0 1 := by
    ext w
    rw [mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  rw [hpre] at h
  simp only [LinearIsometryEquiv.norm_map] at h
  rw [hd, hd]
  exact h

/-- The integral of a harmonic function over all the rotations of a point is its value at the
centre. -/
private theorem intervalIntegral_rotation {v : ℂ → ℝ} {t : ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v (closedBall 0 t)) {w : ℂ} (hw : ‖w‖ ≤ t) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, v (rotation (Circle.exp θ) w) = 2 * Real.pi * v 0 := by
  have hrot : ∀ θ, rotation (Circle.exp θ) w = circleMap 0 ‖w‖ (θ + w.arg) := by
    intro θ
    rw [rotation_apply, Circle.coe_exp, circleMap_zero]
    push_cast
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [add_mul, Complex.exp_add]
    ring
  have hper : Function.Periodic (fun θ ↦ v (circleMap 0 ‖w‖ θ)) (2 * Real.pi) := fun θ ↦ by
    simp only [periodic_circleMap 0 ‖w‖ θ]
  have hmean : Real.circleAverage v 0 ‖w‖ = v 0 := by
    refine InnerProductSpace.HarmonicOnNhd.circleAverage_eq (hv.mono ?_)
    rw [abs_norm]
    exact closedBall_subset_closedBall hw
  have h := hper.intervalIntegral_add_eq w.arg 0
  rw [zero_add] at h
  simp_rw [hrot]
  rw [intervalIntegral.integral_comp_add_right (fun θ ↦ v (circleMap 0 ‖w‖ θ)), zero_add,
    add_comm (2 * Real.pi), h, ← hmean, Real.circleAverage_def, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]

/-- The mean value property at the origin, for the kernel. -/
private theorem integral_mul_kap_zero {R : ℝ} (hR : 0 < R) {v : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v (closedBall 0 (Real.tanh (R / 2)))) :
    ∫ w, v w * kap R 0 w ∂hyperbolicArea = v 0 * ∫ w, kap R 0 w ∂hyperbolicArea := by
  set t := Real.tanh (R / 2) with ht
  have : 0 < t := tanh_pos_of_pos (by positivity)
  have hcont : ContinuousOn v (closedBall 0 t) := fun w hw ↦
    (hv w hw).1.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) t).exists_bound_of_continuousOn hcont
  classical
  set v' : ℂ → ℝ := (closedBall (0 : ℂ) t).piecewise v 0 with hv'
  have hv'm : Measurable v' :=
    hcont.measurable_piecewise continuousOn_const measurableSet_closedBall
  have hv'M : ∀ w, ‖v' w‖ ≤ max M 0 := fun w ↦ by
    by_cases h : w ∈ closedBall (0 : ℂ) t
    · rw [hv', piecewise_eq_of_mem _ _ _ h]
      exact (hM w h).trans (le_max_left _ _)
    · rw [hv', piecewise_eq_of_notMem _ _ _ h]
      simp
  -- the kernel vanishes outside the disc of radius `t`
  have hsupp : ∀ w ∈ 𝔻, kap R 0 w ≠ 0 → ‖w‖ ≤ t := by
    intro w hw h
    have hd : dd 0 w < R := lt_of_not_ge fun h' ↦ h (kap_eq_zero_of_le hR h')
    have hw1 := mem_ball_zero_iff.1 hw
    have h2 : Real.tanh (dd 0 w / 2) = ‖w‖ := by
      rw [dd_zero_left, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
        Real.tanh_artanh ⟨by linarith [norm_nonneg w], hw1⟩]
    rw [← h2, ht]
    exact Real.tanh_strictMono.monotone (by linarith)
  have hk : Integrable (fun w ↦ kap R 0 w) hyperbolicArea := by
    have h := integrable_kap_left hR (mem_ball_self one_pos : (0 : ℂ) ∈ 𝔻)
    simp only [kap_symm R _ (0 : ℂ)] at h
    have h4 : areaDisc = (4 : ℝ≥0∞) • hyperbolicArea := rfl
    rwa [h4, integrable_smul_measure (by norm_num) (by norm_num)] at h
  have hI : ∫ w, v w * kap R 0 w ∂hyperbolicArea = ∫ w, v' w * kap R 0 w ∂hyperbolicArea := by
    refine integral_congr_ae (ae_mem_ball_hyperbolicArea.mono fun w hw ↦ ?_)
    rcases eq_or_ne (kap R 0 w) 0 with h | h
    · simp only [h, mul_zero]
    · simp only [hv', piecewise_eq_of_mem _ _ _ (mem_closedBall_zero_iff.2 (hsupp w hw h))]
  have hrad : ∀ θ w, kap R 0 (rotation (Circle.exp θ) w) = kap R 0 w := fun θ w ↦ by
    unfold kap
    simp only [dd_zero_left, LinearIsometryEquiv.norm_map]
  have hθ : ∀ θ, ∫ w, v' w * kap R 0 w ∂hyperbolicArea
      = ∫ w, v' (rotation (Circle.exp θ) w) * kap R 0 w ∂hyperbolicArea := by
    intro θ
    rw [← integral_hyperbolicArea_rotation (Circle.exp θ) fun w ↦ v' w * kap R 0 w]
    simp only [hrad]
  have hm : Measurable fun p : ℝ × ℂ ↦ v' (rotation (Circle.exp p.1) p.2) := by
    refine hv'm.comp (Continuous.measurable ?_)
    simp only [rotation_apply]
    fun_prop
  have hprod : Integrable (Function.uncurry fun θ w ↦ v' (rotation (Circle.exp θ) w) * kap R 0 w)
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod hyperbolicArea) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) := by
      rw [uIoc_of_le Real.two_pi_pos.le]
      infer_instance
    exact (hk.comp_snd _).bdd_mul hm.aestronglyMeasurable (.of_forall fun p ↦ hv'M _)
  have hswap := intervalIntegral_integral_swap hprod
  have hL : ∫ θ in (0 : ℝ)..2 * Real.pi,
        (∫ w, v' (rotation (Circle.exp θ) w) * kap R 0 w ∂hyperbolicArea)
      = 2 * Real.pi * ∫ w, v' w * kap R 0 w ∂hyperbolicArea := by
    simp_rw [← hθ]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hR' : ∫ w, (∫ θ in (0 : ℝ)..2 * Real.pi, v' (rotation (Circle.exp θ) w) * kap R 0 w)
        ∂hyperbolicArea = 2 * Real.pi * (v 0 * ∫ w, kap R 0 w ∂hyperbolicArea) := by
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_mem_ball_hyperbolicArea.mono fun w hw ↦ ?_)
    simp only [intervalIntegral.integral_mul_const]
    rcases eq_or_ne (kap R 0 w) 0 with h | h
    · simp only [h, mul_zero]
    have hwt := hsupp w hw h
    have h1 : ∀ θ, v' (rotation (Circle.exp θ) w) = v (rotation (Circle.exp θ) w) := fun θ ↦ by
      rw [hv', piecewise_eq_of_mem]
      rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    simp only [h1, intervalIntegral_rotation hv hwt]
  rw [hL, hR'] at hswap
  rw [hI]
  exact mul_left_cancel₀ (by positivity) hswap

/-- The closed hyperbolic disc of radius `R` around `l` is the image of a closed Euclidean disc. -/
private theorem dd_discInvolution_le {R : ℝ} {l w : ℂ} (hl : l ∈ 𝔻)
    (hw : w ∈ closedBall (0 : ℂ) (Real.tanh (R / 2))) :
    discInvolution l w ∈ 𝔻 ∧ dd (discInvolution l w) l ≤ R := by
  have hw1 : w ∈ 𝔻 := mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hw).trans_lt (Real.tanh_lt_one _))
  have h1 := discInvolution_maps hl hw1
  refine ⟨h1, ?_⟩
  rw [dd_symm, ← dd_zero_map hl h1, discInvolution_twice hl hw1, dd_zero_left]
  have hmem : ‖w‖ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg w], mem_ball_zero_iff.1 hw1⟩
  have h2 := (Real.artanh_le_artanh_iff hmem
    ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).2 (mem_closedBall_zero_iff.1 hw)
  rw [Real.artanh_tanh] at h2
  linarith

/-- A harmonic function times the kernel is integrable. -/
theorem integrable_harmonic_mul_kap {R : ℝ} (hR : 0 < R) {l : ℂ} (hl : l ∈ 𝔻) {u : ℂ → ℝ}
    {U : Set ℂ} (hsub : ∀ w ∈ 𝔻, dd w l ≤ R → w ∈ U)
    (hu : InnerProductSpace.HarmonicOnNhd u U) :
    Integrable (fun w ↦ u w * kap R w l) areaDisc := by
  set K := discInvolution l '' closedBall (0 : ℂ) (Real.tanh (R / 2))
  have hcb : closedBall (0 : ℂ) (Real.tanh (R / 2)) ⊆ 𝔻 :=
    closedBall_subset_ball (Real.tanh_lt_one _)
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    ((differentiableOn_discInvolution (mem_ball_zero_iff.1 hl)).continuousOn.mono hcb)
  have hKU : K ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := dd_discInvolution_le hl hw
    exact hsub _ h1 h2
  have hcont : ContinuousOn u K := fun w hw ↦ (hu w (hKU hw)).1.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  classical
  have hm : Measurable (K.piecewise u 0) :=
    hcont.measurable_piecewise continuousOn_const hKc.measurableSet
  have hae : ∀ᵐ w ∂areaDisc, K.piecewise u 0 w * kap R w l = u w * kap R w l := by
    refine ae_mem_disc_areaDisc.mono fun w hw ↦ ?_
    rcases eq_or_ne (kap R w l) 0 with h | h
    · simp only [h, mul_zero]
    have hd : dd w l < R := lt_of_not_ge fun h' ↦ h (kap_eq_zero_of_le hR h')
    have hwK : w ∈ K := by
      refine ⟨discInvolution l w, ?_, discInvolution_twice hl hw⟩
      rw [mem_closedBall_zero_iff]
      refine ((Disc.dd_lt_iff hw hl R).1 hd).le
    rw [piecewise_eq_of_mem _ _ _ hwK]
  refine Integrable.congr ?_ hae
  refine (integrable_kap_left hR hl).bdd_mul (c := max M 0) hm.aestronglyMeasurable
    (.of_forall fun w ↦ ?_)
  by_cases h : w ∈ K
  · rw [piecewise_eq_of_mem _ _ _ h]
    exact (hM w h).trans (le_max_left _ _)
  · rw [piecewise_eq_of_notMem _ _ _ h]
    simp

/-- The kernel around `l` averages the functions harmonic near the hyperbolic
disc of radius `R` around `l`. -/
theorem integral_harmonic_mul_kap {R : ℝ} (hR : 1 ≤ R) {l : ℂ} (hl : l ∈ 𝔻) {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hsub : ∀ w ∈ 𝔻, dd w l ≤ R → w ∈ U)
    (hu : InnerProductSpace.HarmonicOnNhd u U) :
    ∫ w, u w * kap R w l ∂areaDisc = (∫ w, kap R 0 w ∂areaDisc) * u l := by
  have hl1 := mem_ball_zero_iff.1 hl
  set v : ℂ → ℝ := fun w ↦ u (discInvolution l w)
  have hv : InnerProductSpace.HarmonicOnNhd v (closedBall 0 (Real.tanh (R / 2))) := by
    intro w hw
    have hw1 : w ∈ 𝔻 := closedBall_subset_ball (Real.tanh_lt_one _) hw
    obtain ⟨h1, h2⟩ := dd_discInvolution_le hl hw
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU _ (hsub _ h1 h2)
    obtain ⟨F, hF, heq⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
      (hu.mono hball)
    have han : AnalyticAt ℂ (discInvolution l) w :=
      (differentiableOn_discInvolution hl1).analyticAt (isOpen_ball.mem_nhds hw1)
    have hcomp : AnalyticAt ℂ (F ∘ discInvolution l) w :=
      (hF _ (mem_ball_self hρ)).comp han
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hcomp.harmonicAt_re
    filter_upwards [han.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hρ)] with x hx
    exact heq hx
  have hv0 : v 0 = u l := by simp only [v, discInvolution_zero_right]
  have key := integral_mul_kap_zero (by linarith : 0 < R) hv
  rw [hv0] at key
  have h1 : ∫ w, u w * kap R w l ∂hyperbolicArea = ∫ w, v w * kap R 0 w ∂hyperbolicArea := by
    rw [← integral_hyperbolicArea_comp_discInvolution hl1 fun w ↦ u w * kap R w l]
    refine integral_congr_ae (ae_mem_ball_hyperbolicArea.mono fun w hw ↦ ?_)
    have h2 := dd_zero_map hl (discInvolution_maps hl hw)
    rw [discInvolution_twice hl hw, dd_symm l] at h2
    simp only [v, kap, ← h2]
  rw [areaDisc, integral_smul_nnreal_measure, integral_smul_nnreal_measure, h1, key,
    smul_mul_assoc, mul_comm (u l)]

/-! ### C2: the setting -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hH : HasFunction (closure S.carrier))

/-- The points where the averaging is exact: deep in an end, away from the centre `z` and from the
boundary of the disc of radius `r`. -/
def goodSet (S : FiniteSurface X) (t D r : ℝ) (z : X) : Set X :=
  (⋃ i, S.funnel i t) ∩ {w | D < dS S z w ∧ dS S z w < r - D}

/-- A point of the disc `|ζ| < 1` is at distance at most `c` from `0` if and only if its modulus is
at most `tanh (c / 2)`. -/
private theorem dd_zero_le_iff {w : ℂ} (hw : ‖w‖ < 1) (c : ℝ) :
    dd 0 w ≤ c ↔ ‖w‖ ≤ Real.tanh (c / 2) := by
  rw [dd_zero_left, ← Real.artanh_le_artanh_iff (x := ‖w‖) (y := Real.tanh (c / 2))
    ⟨by linarith [norm_nonneg w], hw⟩ ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩,
    Real.artanh_tanh]
  constructor <;> intro h <;> linarith

include hH

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Beyond a radius `s₁` the hyperbolic disc of radius `R` of a collar stays
beyond `s` and within distance `D` of its centre; and where the centre is not good, such a disc
meets the hyperbolic disc of `S` only in the bad set. -/
theorem exists_averaging_setting {s₀ R s : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (hR : 1 ≤ R)
    (hs : s < 1) :
    ∃ s₁ s₂ D : ℝ, s₀ ≤ s₁ ∧ s ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ < 1 ∧ 1 / 2 < D ∧
      (∀ i, ∀ w : ℂ, s₁ < ‖w‖ → ‖w‖ < 1 → ∀ ζ ∈ 𝔻, dd ζ w ≤ R → s < ‖ζ‖ ∧ s₀ < ‖ζ‖ ∧
        dS S ((S.collar i).symm w) ((S.collar i).symm ζ) < D) ∧
      ∀ i, ∀ w : ℂ, s₀ < ‖w‖ → ‖w‖ < 1 → ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 → dd ζ w < R →
        ∀ z ∈ S.carrier, ∀ r, (S.collar i).symm ζ ∈ hypDisc S.carrier z r →
          (S.collar i).symm w ∉ goodSet S s₁ D r z →
          (S.collar i).symm ζ ∈ bad S s₂ (2 * D) r z := by
  obtain ⟨sA, hsA, hA⟩ := exists_hypDisc_dd_comparison S hH (R := 2 * R + 2) (η := 1) (by linarith)
    one_pos
  set s' := max (max s s₀) (max sA 0)
  have hs'1 : s' < 1 := max_lt (max_lt hs h₁) (max_lt hsA one_pos)
  have hs'0 : 0 ≤ s' := le_max_of_le_right (le_max_right _ _)
  have hs's : s ≤ s' := le_max_of_le_left (le_max_left _ _)
  have hs's₀ : s₀ ≤ s' := le_max_of_le_left (le_max_right _ _)
  have hs'A : sA ≤ s' := le_max_of_le_right (le_max_left _ _)
  set c := 2 * Real.artanh s' with hc
  have : 0 ≤ c := mul_nonneg zero_le_two (Real.artanh_nonneg hs'0)
  have htc : Real.tanh (c / 2) = s' := by
    rw [hc, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
      Real.tanh_artanh ⟨by linarith, hs'1⟩]
  set s₁ := Real.tanh ((c + R) / 2) with hs₁
  set s₂ := Real.tanh ((c + 2 * R) / 2) with hs₂
  have hs'₁ : s' ≤ s₁ := htc ▸ Real.tanh_strictMono.monotone (by linarith)
  have h12 : s₁ ≤ s₂ := Real.tanh_strictMono.monotone (by linarith)
  -- the collar coordinate beyond the radius `s₀`
  have hcollar : ∀ i, ∀ w : ℂ, s₀ < ‖w‖ → ‖w‖ < 1 → w ∈ (S.collar i).target ∧
      (S.collar i).symm w ∈ (S.collar i).source ∧ S.collar i ((S.collar i).symm w) = w := by
    intro i w hw hw1
    have hi := S.inner_mem i
    have ht : w ∈ (S.collar i).target := by
      rw [S.collar_target i]
      exact ⟨(h₀ i).trans hw, hw1.trans ((one_lt_inv₀ hi.1).2 hi.2)⟩
    exact ⟨ht, (S.collar i).map_target ht, (S.collar i).right_inv ht⟩
  have hnear : ∀ i, ∀ w : ℂ, s₁ < ‖w‖ → ‖w‖ < 1 → ∀ ζ ∈ 𝔻, dd ζ w ≤ R →
      s < ‖ζ‖ ∧ s₀ < ‖ζ‖ ∧
        dS S ((S.collar i).symm w) ((S.collar i).symm ζ) < 2 * R + 2 := by
    intro i w hw hw1 ζ hζ hd
    have hζ1 := mem_ball_zero_iff.1 hζ
    have hw𝔻 : w ∈ 𝔻 := mem_ball_zero_iff.2 hw1
    have h0 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
    have hζs : s' < ‖ζ‖ := by
      refine lt_of_not_ge fun h ↦ hw.not_ge ?_
      rw [hs₁, ← dd_zero_le_iff hw1]
      have h1 : dd 0 ζ ≤ c := (dd_zero_le_iff hζ1 c).2 (by rwa [htc])
      exact (dd_triangle h0 hw𝔻 hζ).trans (add_le_add h1 hd)
    refine ⟨hs's.trans_lt hζs, hs's₀.trans_lt hζs, ?_⟩
    obtain ⟨-, hsrc, hinv⟩ := hcollar i w (hs's₀.trans_lt (hs'₁.trans_lt hw)) hw1
    have hp : (S.collar i).symm w ∈ S.funnel i sA :=
      ⟨hsrc, by rw [hinv]; exact ⟨hs'A.trans_lt (hs'₁.trans_lt hw), hw1⟩⟩
    obtain ⟨x, ⟨hx, hxV⟩, hxζ⟩ := (hA i _ hp).1 ζ hζ (by
      rw [hinv, dd_symm]
      linarith)
    rw [← hxζ, (S.collar i).left_inv hx]
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hxV.2
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  refine ⟨s₁, s₂, 2 * R + 2, hs's₀.trans hs'₁, hs's.trans hs'₁, h12, Real.tanh_lt_one _,
    by linarith, hnear, ?_⟩
  intro i w hw hw1 ζ hζ hζ1 hd z hz r hV hgood
  have hζ𝔻 : ζ ∈ 𝔻 := mem_ball_zero_iff.2 hζ1
  have hw𝔻 : w ∈ 𝔻 := mem_ball_zero_iff.2 hw1
  obtain ⟨-, hζsrc, hζinv⟩ := hcollar i ζ hζ hζ1
  obtain ⟨-, hwsrc, hwinv⟩ := hcollar i w hw hw1
  have hxS : (S.collar i).symm ζ ∈ S.carrier := hV.1
  refine ⟨hxS, ?_⟩
  by_cases hws : ‖w‖ ≤ s₁
  · -- the centre is in the core, so the disc is in a larger core
    refine Or.inl ⟨hxS, fun h ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases eq_or_ne j i with rfl | hne
    swap
    · exact (S.disjoint_collar hne).le_bot ⟨hj.1, hζsrc⟩
    have h2 := hj.2.1
    rw [hζinv] at h2
    refine h2.not_ge ?_
    rw [hs₂, ← dd_zero_le_iff hζ1]
    have h3 : dd 0 w ≤ c + R := (dd_zero_le_iff hw1 _).2 hws
    have h4 := dd_triangle (mem_ball_self one_pos) hζ𝔻 hw𝔻
    rw [dd_symm w] at h4
    linarith
  · rw [not_le] at hws
    refine Or.inr ?_
    have hfin := (dS_finite_continuous_triangle S hH).1
    have hwS : (S.collar i).symm w ∈ S.carrier := funnel_subset_carrier S i s₀
      ⟨hwsrc, by rw [hwinv]; exact ⟨hw, hw1⟩⟩
    have hdist := (hnear i w hws hw1 ζ hζ𝔻 hd.le).2.2
    have htri : ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, ∀ x ∈ S.carrier,
        dS S p x ≤ dS S p q + dS S q x := by
      intro p hp q hq x hx
      unfold dS
      rw [← ENNReal.toReal_add (hfin p hp q hq) (hfin q hq x hx)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin p hp q hq, hfin q hq x hx⟩)
        ((dS_finite_continuous_triangle S hH).2.2 p q x)
    have hcomm : dS S ((S.collar i).symm ζ) ((S.collar i).symm w)
        = dS S ((S.collar i).symm w) ((S.collar i).symm ζ) := by
      unfold dS
      rw [hypEDist_comm]
    have hr : dS S z ((S.collar i).symm ζ) < r := by
      have hpos : 0 < r := ENNReal.ofReal_pos.1 (zero_le.trans_lt hV.2)
      have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hV.2
      rwa [ENNReal.toReal_ofReal hpos.le] at h
    have hfun : (S.collar i).symm w ∈ ⋃ j, S.funnel j s₁ :=
      mem_iUnion.2 ⟨i, hwsrc, by rw [hwinv]; exact ⟨hws, hw1⟩⟩
    by_cases h1 : 2 * R + 2 < dS S z ((S.collar i).symm w)
    · have h2 : r - (2 * R + 2) ≤ dS S z ((S.collar i).symm w) :=
        not_lt.1 fun h2 ↦ hgood ⟨hfun, h1, h2⟩
      have h3 := htri z hz _ hxS _ hwS
      rw [hcomm] at h3
      exact Or.inr ⟨by linarith, hr⟩
    · rw [not_lt] at h1
      have h3 := htri z hz _ hwS _ hxS
      exact Or.inl (by linarith)

end FRS.Density
