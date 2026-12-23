/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.GreenTools

/-!
# The barrier for the shell estimate (blueprint M14, lemma B2)

A function `X · Θ (Y - y)`, with a fixed cut off `X` and `y` the radial function, gives the bound of
the integral of the Green function over a shell in one end.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex TauCeti
open scoped Manifold ENNReal NNReal ComplexConjugate RealInnerProductSpace Laplacian Gradient
open AnalysisToolkit

namespace FRS.Density

open Disc

/-! ### The profile `Θ` -/

/-- The derivative of the profile of the barrier. -/
noncomputable def barrierSlope (L u : ℝ) : ℝ :=
  Real.smoothTransition (2 * u) * (1 - Real.smoothTransition (u - 1 - L))

/-- The profile of the barrier: it vanishes on `(-∞, 0]`, has slope `1` on `[1, 1 + L]` and is
constant after `2 + L`. -/
noncomputable def barrier (L x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, barrierSlope L u

/-- The slope of the barrier is smooth. -/
theorem contDiff_barrierSlope (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (barrierSlope L) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).sub contDiff_const)))

/-- The barrier is smooth. -/
theorem contDiff_barrier (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (barrier L) :=
  contDiff_primitive (contDiff_barrierSlope L)

/-- The derivative of the barrier. -/
theorem deriv_barrier (L : ℝ) : deriv (barrier L) = barrierSlope L :=
  funext fun x ↦ (hasDerivAt_primitive (contDiff_barrierSlope L).continuous x).deriv

/-- The slope is nonnegative. -/
theorem barrierSlope_nonneg (L u : ℝ) : 0 ≤ barrierSlope L u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (Real.smoothTransition.le_one _))

/-- The slope is at most `1`. -/
theorem barrierSlope_le_one (L u : ℝ) : barrierSlope L u ≤ 1 :=
  (mul_le_of_le_one_left (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (Real.smoothTransition.le_one _)).trans
    (by linarith [Real.smoothTransition.nonneg (u - 1 - L)])

/-- The slope is `1` on `[1, 1 + L]`. -/
theorem barrierSlope_eq_one {L u : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 1 + L) : barrierSlope L u = 1 := by
  rw [barrierSlope, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The slope does not increase after `1`. -/
theorem deriv_barrierSlope_nonpos {L u : ℝ} (hu : 1 ≤ u) : deriv (barrierSlope L) u ≤ 0 := by
  have h : barrierSlope L =ᶠ[𝓝 u] fun v ↦ 1 - Real.smoothTransition (v - 1 - L) := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < u by linarith)] with v hv
    rw [mem_Ioi] at hv
    rw [barrierSlope, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  rw [h.deriv_eq]
  refine Antitone.deriv_nonpos fun a b hab ↦ ?_
  exact sub_le_sub_left (Real.smoothTransition.monotone
    (sub_le_sub_right (sub_le_sub_right hab 1) L)) 1

/-- The barrier is nonnegative. -/
theorem barrier_nonneg (L x : ℝ) : 0 ≤ barrier L x := by
  rcases le_total 0 x with h | h
  · exact intervalIntegral.integral_nonneg h fun u _ ↦ barrierSlope_nonneg L u
  refine le_of_eq (intervalIntegral.integral_zero_ae (ae_of_all _ fun u hu ↦ ?_)).symm
  rw [uIoc_of_ge h] at hu
  rw [barrierSlope, Real.smoothTransition.zero_of_nonpos (by linarith [hu.2]), zero_mul]

/-- The barrier is at most `L + 2`. -/
theorem barrier_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : barrier L x ≤ L + 2 := by
  have hc := (contDiff_barrierSlope L).continuous
  have h1 : ∀ y, 0 ≤ y → barrier L y ≤ y := fun y hy ↦ by
    have := intervalIntegral.integral_mono_on hy (hc.intervalIntegrable 0 y)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 y)
      fun u _ ↦ barrierSlope_le_one L u
    simpa [barrier] using this
  rcases le_total x (L + 2) with h | h
  · rcases le_total 0 x with h0 | h0
    · exact (h1 x h0).trans h
    · have : barrier L x ≤ 0 := by
        refine le_of_eq (intervalIntegral.integral_zero_ae (ae_of_all _ fun u hu ↦ ?_))
        rw [uIoc_of_ge h0] at hu
        rw [barrierSlope, Real.smoothTransition.zero_of_nonpos (by linarith [hu.2]), zero_mul]
      linarith
  have h2 : barrier L x = barrier L (L + 2) + ∫ u in (L + 2)..x, barrierSlope L u :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have h3 : ∫ u in (L + 2)..x, barrierSlope L u = 0 := by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [uIoc_of_le h] at hu
    rw [barrierSlope, Real.smoothTransition.one_of_one_le (x := u - 1 - L) (by linarith [hu.1]),
      sub_self, mul_zero]
  rw [h2, h3, add_zero]
  exact h1 _ (by linarith)

/-! ### The cut off -/

/-- A smooth radial cut off which vanishes for `|ζ| ≤ a` and is `1` for `|ζ| ≥ b`. -/
noncomputable def cutoff (a b : ℝ) (ζ : ℂ) : ℝ :=
  Real.smoothTransition ((‖ζ‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

/-- The cut off is smooth. -/
theorem contDiff_cutoff (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff a b) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

/-- The cut off is nonnegative. -/
theorem cutoff_nonneg (a b : ℝ) (ζ : ℂ) : 0 ≤ cutoff a b ζ := Real.smoothTransition.nonneg _

/-- The cut off is at most `1`. -/
theorem cutoff_le_one (a b : ℝ) (ζ : ℂ) : cutoff a b ζ ≤ 1 := Real.smoothTransition.le_one _

/-- The cut off vanishes inside the circle of radius `a`. -/
theorem cutoff_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {ζ : ℂ} (h : ‖ζ‖ ≤ a) :
    cutoff a b ζ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) h 2)) ?_)
  exact sub_nonneg.2 (pow_le_pow_left₀ ha hab.le 2)

/-- The cut off is `1` outside the circle of radius `b`. -/
theorem cutoff_eq_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {ζ : ℂ} (h : b ≤ ‖ζ‖) :
    cutoff a b ζ = 1 := by
  have h1 : 0 < b ^ 2 - a ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hab ha two_ne_zero)
  refine Real.smoothTransition.one_of_one_le ((one_le_div h1).2 (sub_le_sub_right ?_ _))
  exact pow_le_pow_left₀ (ha.trans hab.le) h 2

/-! ### The estimate of the Laplacian -/

/-- The Laplacian of the barrier composed with `Y - yfun a`, times the cut off. -/
theorem neg_laplacian_cutoff_barrier {s₁ s₂ : ℝ} {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1)
    (L Y : ℝ) :
    -Δ (fun w ↦ cutoff s₁ s₂ w * barrier L (Y - yfun a w)) ζ =
      cutoff s₁ s₂ ζ * (barrierSlope L (Y - yfun a ζ) * dens ζ
          - deriv (barrierSlope L) (Y - yfun a ζ) * ‖∇ (yfun a) ζ‖ ^ 2)
        + 2 * barrierSlope L (Y - yfun a ζ) * ⟪∇ (cutoff s₁ s₂) ζ, ∇ (yfun a) ζ⟫
        - barrier L (Y - yfun a ζ) * Δ (cutoff s₁ s₂) ζ := by
  have hy : ContDiffAt ℝ 2 (yfun a) ζ := contDiffAt_yfun ha hζ
  have hq : ContDiffAt ℝ 2 (fun w ↦ Y - yfun a w) ζ := contDiffAt_const.sub hy
  have hΘ : ContDiffAt ℝ 2 (barrier L) (Y - yfun a ζ) :=
    (contDiff_barrier L).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hcomp : ContDiffAt ℝ 2 (barrier L ∘ fun w ↦ Y - yfun a w) ζ := hΘ.comp ζ hq
  have hX : ContDiffAt ℝ 2 (cutoff s₁ s₂) ζ :=
    (contDiff_cutoff s₁ s₂).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hgq : ∇ (fun w ↦ Y - yfun a w) ζ = -∇ (yfun a) ζ := by
    have h1 : HasFDerivAt (fun w ↦ Y - yfun a w) (-fderiv ℝ (yfun a) ζ) ζ :=
      (hy.differentiableAt (by norm_num)).hasFDerivAt.const_sub Y
    rw [gradient, gradient, h1.fderiv, map_neg]
  have hΔq : Δ (fun w ↦ Y - yfun a w) ζ = -dens ζ := by
    have h : (fun w ↦ Y - yfun a w) = (fun _ ↦ Y) + (-1 : ℝ) • yfun a := by
      funext w
      simp [sub_eq_add_neg]
    have h' : ContDiffAt ℝ 2 ((-1 : ℝ) • yfun a) ζ := hy.const_smul (-1 : ℝ)
    rw [h, contDiffAt_const.laplacian_add h', InnerProductSpace.laplacian_const,
      InnerProductSpace.laplacian_smul _ hy, laplacian_yfun ha hζ]
    simp
  have hgc : ∇ (barrier L ∘ fun w ↦ Y - yfun a w) ζ
      = -(barrierSlope L (Y - yfun a ζ) • ∇ (yfun a) ζ) := by
    have h1 : HasDerivAt (barrier L) (barrierSlope L (Y - yfun a ζ)) (Y - yfun a ζ) :=
      hasDerivAt_primitive (contDiff_barrierSlope L).continuous _
    have h2 : HasFDerivAt (fun w ↦ Y - yfun a w) (-fderiv ℝ (yfun a) ζ) ζ :=
      (hy.differentiableAt (by norm_num)).hasFDerivAt.const_sub Y
    have h3 := h1.comp_hasFDerivAt ζ h2
    rw [gradient, gradient, h3.fderiv, smul_neg, map_neg, map_smul]
  have hΔc : Δ (barrier L ∘ fun w ↦ Y - yfun a w) ζ
      = deriv (barrierSlope L) (Y - yfun a ζ) * ‖∇ (yfun a) ζ‖ ^ 2
        - barrierSlope L (Y - yfun a ζ) * dens ζ := by
    rw [ContDiffAt.laplacian_comp (F := barrier L) (q := fun w ↦ Y - yfun a w) hΘ hq,
      deriv_barrier, hgq, norm_neg, hΔq]
    ring
  have h := hX.laplacian_fun_mul hcomp
  rw [hΔc, hgc, inner_neg_right, real_inner_smul_right] at h
  simp only [Function.comp_apply] at h
  rw [h]
  ring

/-- The cut off has bounded derivatives in the disc. -/
theorem exists_cutoff_bound (a b : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
    ‖fderiv ℝ (cutoff a b) ζ‖ ≤ M ∧ |Δ (cutoff a b) ζ| ≤ M := by
  have h1 : Continuous (fderiv ℝ (cutoff a b)) :=
    (contDiff_cutoff a b).continuous_fderiv (by simp)
  have h2' : ContDiff ℝ 2 (cutoff a b) :=
    (contDiff_cutoff a b).of_le (WithTop.coe_le_coe.2 le_top)
  have h2 : Continuous (Δ (cutoff a b)) := h2'.continuous_laplacian
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn h2.continuousOn
  refine ⟨max 0 (max M₁ M₂), le_max_left _ _, fun ζ hζ ↦ ?_⟩
  have h := mem_closedBall_zero_iff.2 hζ
  exact ⟨(hM₁ ζ h).trans (le_max_of_le_right (le_max_left _ _)),
    (Real.norm_eq_abs _ ▸ hM₂ ζ h).trans (le_max_of_le_right (le_max_right _ _))⟩

/-- Outside the cut off, only the profile contributes to the Laplacian of the barrier. -/
private theorem neg_laplacian_barrier_outer {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ < s₂) {a ζ : ℂ}
    (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) (h : s₂ < ‖ζ‖) (L Y : ℝ) :
    -Δ (fun w ↦ cutoff s₁ s₂ w * barrier L (Y - yfun a w)) ζ =
      barrierSlope L (Y - yfun a ζ) * dens ζ
        - deriv (barrierSlope L) (Y - yfun a ζ) * ‖∇ (yfun a) ζ‖ ^ 2 := by
  have h1 : cutoff s₁ s₂ =ᶠ[𝓝 ζ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
    exact cutoff_eq_one hs₁ hs (le_of_lt hw)
  have hg : ∇ (cutoff s₁ s₂) ζ = 0 := by
    rw [gradient, h1.fderiv_eq]
    simp
  have hΔ : Δ (cutoff s₁ s₂) ζ = 0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds h1).self_of_nhds,
      InnerProductSpace.laplacian_const]
    rfl
  rw [neg_laplacian_cutoff_barrier ha hζ L Y, hg, hΔ, cutoff_eq_one hs₁ hs h.le]
  simp only [inner_zero_left, mul_zero, add_zero, sub_zero, one_mul]

/-- On the support of the cut off the Laplacian of the barrier is bounded by a multiple of the
length `L + 3`. -/
private theorem le_neg_laplacian_barrier_band {s₁ s₂ M L Y : ℝ} (hs₂0 : 0 ≤ s₂) (hs₂ : s₂ < 1)
    (hL : 0 ≤ L) (hM0 : 0 ≤ M) {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) (hζs : ‖ζ‖ ≤ s₂)
    (hM1 : ‖fderiv ℝ (cutoff s₁ s₂) ζ‖ ≤ M) (hM2 : |Δ (cutoff s₁ s₂) ζ| ≤ M)
    (hq : 1 ≤ Y - yfun a ζ) :
    -((M + 4 * M / (1 - s₂ ^ 2)) * (L + 3)) ≤
      -Δ (fun w ↦ cutoff s₁ s₂ w * barrier L (Y - yfun a w)) ζ := by
  have hs₂2 : 0 < 1 - s₂ ^ 2 := by nlinarith
  rw [neg_laplacian_cutoff_barrier ha hζ L Y]
  have h0 : 0 ≤ cutoff s₁ s₂ ζ * (barrierSlope L (Y - yfun a ζ) * dens ζ
      - deriv (barrierSlope L) (Y - yfun a ζ) * ‖∇ (yfun a) ζ‖ ^ 2) := by
    refine mul_nonneg (cutoff_nonneg _ _ _) (sub_nonneg.2 ?_)
    exact (mul_nonpos_of_nonpos_of_nonneg (deriv_barrierSlope_nonpos hq) (sq_nonneg _)).trans
      (mul_nonneg (barrierSlope_nonneg _ _) (dens_nonneg _))
  have h4 : ‖∇ (yfun a) ζ‖ ≤ 2 / (1 - s₂ ^ 2) := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    refine (norm_fderiv_yfun_le ha hζ).trans (div_le_div_of_nonneg_left zero_le_two hs₂2 ?_)
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hζs 2) 1
  have h5 : ‖∇ (cutoff s₁ s₂) ζ‖ ≤ M := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact hM1
  have h6 : -(M * (2 / (1 - s₂ ^ 2))) ≤ ⟪∇ (cutoff s₁ s₂) ζ, ∇ (yfun a) ζ⟫ :=
    (neg_le_neg (mul_le_mul h5 h4 (norm_nonneg _) hM0)).trans
      (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
  have h7 : -(2 * (M * (2 / (1 - s₂ ^ 2)))) ≤
      2 * barrierSlope L (Y - yfun a ζ) * ⟪∇ (cutoff s₁ s₂) ζ, ∇ (yfun a) ζ⟫ := by
    have h8 := barrierSlope_nonneg L (Y - yfun a ζ)
    have h9 := barrierSlope_le_one L (Y - yfun a ζ)
    have h10 : 0 ≤ M * (2 / (1 - s₂ ^ 2)) := mul_nonneg hM0 (div_nonneg zero_le_two hs₂2.le)
    have h11 := mul_le_mul_of_nonneg_left h6 h8
    have h12 := mul_le_mul_of_nonneg_right h9 h10
    linarith
  have h13 : barrier L (Y - yfun a ζ) * Δ (cutoff s₁ s₂) ζ ≤ (L + 2) * M :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hM2) (barrier_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_right (barrier_le hL _) hM0)
  have h14 : 2 * (M * (2 / (1 - s₂ ^ 2))) + (L + 2) * M
      ≤ (M + 4 * M / (1 - s₂ ^ 2)) * (L + 3) := by
    have e : (M + 4 * M / (1 - s₂ ^ 2)) * (L + 3) = 2 * (M * (2 / (1 - s₂ ^ 2))) + (L + 2) * M
        + (M + 4 * M / (1 - s₂ ^ 2) * (L + 2)) := by ring
    have : 0 ≤ 4 * M / (1 - s₂ ^ 2) * (L + 2) :=
      mul_nonneg (div_nonneg (by linarith) hs₂2.le) (by linarith)
    linarith
  linarith

/-! ### The test function of the barrier estimate -/

/-- The barrier cut off near the circle of radius `s₁`, extended by zero outside the disc. -/
private noncomputable def shellTest (s₁ s₂ L Y : ℝ) (a : ℂ) : ℂ → ℝ :=
  (ball 0 1).indicator fun w ↦ cutoff s₁ s₂ w * barrier L (Y - yfun a w)

/-- In the disc the test function is the product of the cut off and the barrier. -/
private theorem shellTest_eventuallyEq (s₁ s₂ L Y : ℝ) (a : ℂ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    shellTest s₁ s₂ L Y a =ᶠ[𝓝 ζ] fun w ↦ cutoff s₁ s₂ w * barrier L (Y - yfun a w) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ)] with w hw
  exact indicator_of_mem hw _

/-- The test function vanishes inside the circle of radius `s₁`. -/
private theorem shellTest_eq_zero {s₁ s₂ L Y : ℝ} (hs₁0 : 0 ≤ s₁) (hs : s₁ < s₂) (a : ℂ)
    {ζ : ℂ} (h : ‖ζ‖ ≤ s₁) : shellTest s₁ s₂ L Y a ζ = 0 :=
  indicator_apply_eq_zero.2 fun _ ↦ by rw [cutoff_eq_zero hs₁0 hs h, zero_mul]

/-- The test function is at most `L + 2`. -/
private theorem shellTest_le {L : ℝ} (hL : 0 ≤ L) (s₁ s₂ Y : ℝ) (a ζ : ℂ) :
    shellTest s₁ s₂ L Y a ζ ≤ L + 2 := by
  refine indicator_apply_le' (fun _ ↦ ?_) fun _ ↦ by linarith
  have := mul_le_mul (cutoff_le_one s₁ s₂ ζ) (barrier_le hL (Y - yfun a ζ))
    (barrier_nonneg _ _) zero_le_one
  rwa [one_mul] at this

/-- The test function is smooth, with compact support in `s₁ ≤ |ζ| < 1`. -/
private theorem contDiff_shellTest {s₁ s₂ : ℝ} (L Y : ℝ) (hs₁0 : 0 ≤ s₁) (hs : s₁ < s₂) {a : ℂ}
    (ha : ‖a‖ < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (shellTest s₁ s₂ L Y a) ∧ HasCompactSupport (shellTest s₁ s₂ L Y a) ∧
      tsupport (shellTest s₁ s₂ L Y a) ⊆ {ζ | ‖ζ‖ < 1 ∧ s₁ ≤ ‖ζ‖} := by
  set E₀ : ℂ → ℝ := fun w ↦ cutoff s₁ s₂ w * barrier L (Y - yfun a w) with hE₀
  set E := shellTest s₁ s₂ L Y a with hEdef
  replace hEdef : E = (ball 0 1).indicator E₀ := hEdef
  set ρ := √(1 - Real.exp (-Y))
  have hρ1 : ρ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [Real.exp_pos (-Y)]
  set K : Set ℂ := {ζ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a ≤ ρ} ∩ {ζ | s₁ ≤ ‖ζ‖}
  have hK : IsCompact K :=
    (isCompact_pseudo_le ha hρ1).inter_right (isClosed_le continuous_const continuous_norm)
  have hE0 : ∀ ζ ∉ K, E ζ = 0 := fun ζ hζ ↦ by
    by_cases h : ζ ∈ ball (0 : ℂ) 1
    swap
    · rw [hEdef, indicator_of_notMem h]
    have h1 := mem_ball_zero_iff.1 h
    rw [hEdef, indicator_of_mem h, hE₀]
    by_cases h2 : ‖ζ‖ ≤ s₁
    · change cutoff s₁ s₂ ζ * _ = 0
      rw [cutoff_eq_zero hs₁0 hs h2, zero_mul]
    have h3 : ρ < pseudoHyperbolicExpr ζ a :=
      lt_of_not_ge fun h3 ↦ hζ ⟨⟨h1, h3⟩, (not_le.1 h2).le⟩
    have hp0 : 0 ≤ pseudoHyperbolicExpr ζ a := pseudoHyperbolicExpr_nonneg _ _
    have hp1 : pseudoHyperbolicExpr ζ a < 1 := pseudoHyperbolicExpr_lt_one_of_norm_lt_one h1 ha
    have h4 : 1 - Real.exp (-Y) < pseudoHyperbolicExpr ζ a ^ 2 :=
      (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h3)).1 h3
    have h5 : Y ≤ yfun a ζ := by
      have hp3 : 0 < 1 - pseudoHyperbolicExpr ζ a ^ 2 := by nlinarith
      have := Real.log_le_log hp3 (show 1 - pseudoHyperbolicExpr ζ a ^ 2 ≤ Real.exp (-Y) by
        linarith)
      rw [Real.log_exp] at this
      rw [yfun_eq_neg_log ha h1]
      linarith
    have h6 : barrier L (Y - yfun a ζ) = 0 := by
      refine le_antisymm ?_ (barrier_nonneg _ _)
      refine le_of_eq (intervalIntegral.integral_zero_ae (ae_of_all _ fun u hu ↦ ?_))
      rw [uIoc_of_ge (by linarith)] at hu
      rw [barrierSlope, Real.smoothTransition.zero_of_nonpos (by linarith [hu.2]), zero_mul]
    change cutoff s₁ s₂ ζ * barrier L (Y - yfun a ζ) = 0
    rw [h6, mul_zero]
  have hE₀s : ∀ ζ : ℂ, ‖ζ‖ < 1 → ContDiffAt ℝ (⊤ : ℕ∞) E₀ ζ := fun ζ hζ ↦
    (contDiff_cutoff s₁ s₂).contDiffAt.mul
      ((contDiff_barrier L).contDiffAt.comp ζ (contDiffAt_const.sub (contDiffAt_yfun ha hζ)))
  obtain ⟨hEc, hEs, hEt⟩ := contDiff_of_eq_zero (E := E) hK
    (show K ⊆ ball 0 1 from fun ζ hζ ↦ mem_ball_zero_iff.2 hζ.1.1)
    (fun ζ hζ ↦ (hE₀s ζ (mem_ball_zero_iff.1 hζ)).congr_of_eventuallyEq
      (shellTest_eventuallyEq s₁ s₂ L Y a (mem_ball_zero_iff.1 hζ))) hE0
  exact ⟨hEc, hEs, hEt.trans fun ζ hζ ↦ ⟨hζ.1.1, hζ.2⟩⟩

/-- Where the barrier is active, `-ΔE` is nonnegative up to an error in the band
`s₁ ≤ |ζ| ≤ s₂`. -/
private theorem neg_laplacian_shellTest_add_nonneg {s₁ s₂ M L Y : ℝ} (hs₁0 : 0 ≤ s₁)
    (hs : s₁ < s₂) (hs₂ : s₂ < 1) (hL : 0 ≤ L) (hM0 : 0 ≤ M)
    (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖fderiv ℝ (cutoff s₁ s₂) ζ‖ ≤ M ∧ |Δ (cutoff s₁ s₂) ζ| ≤ M)
    {a : ℂ} (ha : ‖a‖ < 1) {ζ : ℂ} (hζ1 : ‖ζ‖ < 1) (hup : s₁ ≤ ‖ζ‖ → yfun a ζ ≤ Y - 1) :
    0 ≤ -Δ (shellTest s₁ s₂ L Y a) ζ + (M + 4 * M / (1 - s₂ ^ 2)) * (L + 3) *
      {ζ : ℂ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂}.indicator (fun _ ↦ (1 : ℝ)) ζ := by
  have : 0 < s₂ := hs₁0.trans_lt hs
  have hs₂2 : 0 < 1 - s₂ ^ 2 := by nlinarith
  set C := M + 4 * M / (1 - s₂ ^ 2) with hC
  have hC0 : 0 ≤ C := add_nonneg hM0 (div_nonneg (by linarith) hs₂2.le)
  set B : Set ℂ := {ζ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂}
  set E := shellTest s₁ s₂ L Y a
  have hΔE : Δ E ζ = Δ (fun w ↦ cutoff s₁ s₂ w * barrier L (Y - yfun a w)) ζ :=
    (InnerProductSpace.laplacian_congr_nhds (shellTest_eventuallyEq s₁ s₂ L Y a hζ1)).self_of_nhds
  have hind : 0 ≤ C * (L + 3) * B.indicator (fun _ ↦ (1 : ℝ)) ζ :=
    mul_nonneg (mul_nonneg hC0 (by linarith))
      (indicator_nonneg (fun _ _ ↦ zero_le_one) ζ)
  rcases lt_or_ge ‖ζ‖ s₁ with h1 | h1
  · have h2 : E =ᶠ[𝓝 ζ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with w hw
      exact shellTest_eq_zero hs₁0 hs a (le_of_lt hw)
    rw [(InnerProductSpace.laplacian_congr_nhds h2).self_of_nhds,
      InnerProductSpace.laplacian_const]
    simpa using hind
  have h4 : 1 ≤ Y - yfun a ζ := by linarith [hup h1]
  rw [hΔE]
  rcases le_or_gt ‖ζ‖ s₂ with h3 | h3
  swap
  · rw [neg_laplacian_barrier_outer hs₁0 hs ha hζ1 h3]
    refine add_nonneg (sub_nonneg.2 ?_) hind
    exact (mul_nonpos_of_nonpos_of_nonneg (deriv_barrierSlope_nonpos h4) (sq_nonneg _)).trans
      (mul_nonneg (barrierSlope_nonneg _ _) (dens_nonneg _))
  obtain ⟨hM1, hM2⟩ := hM ζ hζ1.le
  have := le_neg_laplacian_barrier_band (this.le) hs₂ hL hM0 ha hζ1 h3 hM1 hM2 h4
  rw [indicator_of_mem (show ζ ∈ B from ⟨h1, h3⟩), mul_one]
  rw [hC]
  linarith

/-- Outside the band, where the barrier has slope `1`, `-ΔE` is at least the area of the
disc. -/
private theorem dens_le_neg_laplacian_shellTest {s₁ s₂ L Y : ℝ} (hs₁0 : 0 ≤ s₁) (hs : s₁ < s₂)
    {a : ℂ} (ha : ‖a‖ < 1) {ζ : ℂ} (h1 : s₂ < ‖ζ‖) (h2 : ‖ζ‖ < 1) (h3 : 1 ≤ Y - yfun a ζ)
    (h4 : Y - yfun a ζ ≤ 1 + L) : dens ζ ≤ -Δ (shellTest s₁ s₂ L Y a) ζ := by
  rw [(InnerProductSpace.laplacian_congr_nhds
      (shellTest_eventuallyEq s₁ s₂ L Y a h2)).self_of_nhds,
    neg_laplacian_barrier_outer hs₁0 hs ha h2 h1, barrierSlope_eq_one h3 h4, one_mul]
  have := mul_nonpos_of_nonpos_of_nonneg (deriv_barrierSlope_nonpos (L := L) h3)
    (sq_nonneg ‖∇ (yfun a) ζ‖)
  linarith

/-! ### The barrier in an end -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

include hH

omit [MeasurableSpace X] [BorelSpace X] in
/-- The Green function read in a collar is integrable on the compact bands of the annulus. -/
private theorem integrableOn_gcol_band {V : Set X} (hV : IsOpen V) (hVS : closure V ⊆ S.carrier)
    {z : X} (hz : z ∈ V) (i : Fin S.numEnds) {s₁ s₂ : ℝ} (hs₁ : S.inner i < s₁) (hs₂ : s₂ < 1) :
    IsCompact {ζ : ℂ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂} ∧
      IntegrableOn (gcol S V z i) {ζ : ℂ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂} := by
  set B : Set ℂ := {ζ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂}
  set g := gcol S V z i
  have hBc : IsCompact B :=
    (isCompact_closedBall (0 : ℂ) s₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun ζ hζ ↦ mem_closedBall_zero_iff.2 hζ.2
  have hBa : B ⊆ ann S i := fun ζ hζ ↦ ⟨hs₁.trans_le hζ.1, hζ.2.trans_lt hs₂⟩
  have hgB : IntegrableOn g B :=
    (locallyIntegrableOn_gcol S hH hV hVS hz i).integrableOn_compact_subset hBa hBc
  exact ⟨hBc, hgB⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- **The barrier estimate.** If `yfun a ≤ Y - 1` on the set and `Y - 1 - L ≤ yfun a` on the part
`F` outside the cut off, the integral of the Green function over `F` for the area of the disc is
bounded by `L + 3`. -/
theorem lintegral_gcol_shell_le {V : Set X} (hV : IsOpen V) (hVS : closure V ⊆ S.carrier)
    {z : X} (hz : z ∈ V) (i : Fin S.numEnds) {s₁ s₂ M G L Y : ℝ} (hs₁ : S.inner i < s₁)
    (hs : s₁ < s₂) (hs₂ : s₂ < 1) (hL : 0 ≤ L) (hM0 : 0 ≤ M) (hG0 : 0 ≤ G)
    (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖fderiv ℝ (cutoff s₁ s₂) ζ‖ ≤ M ∧ |Δ (cutoff s₁ s₂) ζ| ≤ M)
    (hG : ∫⁻ ζ in {ζ : ℂ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂}, ENNReal.ofReal (gcol S V z i ζ) ≤
      ENNReal.ofReal G)
    {a : ℂ} (ha : ‖a‖ < 1)
    (hup : ∀ ζ : ℂ, s₁ ≤ ‖ζ‖ → ‖ζ‖ < 1 → (S.collar i).symm ζ ∈ V → yfun a ζ ≤ Y - 1)
    {F : Set ℂ} (hF : MeasurableSet F) (hFs : F ⊆ {ζ | s₂ < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (hlow : ∀ ζ ∈ F, (S.collar i).symm ζ ∈ V → Y - 1 - L ≤ yfun a ζ) :
    ∫⁻ ζ in F, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc ≤
      ENNReal.ofReal ((2 * Real.pi + (M + 4 * M / (1 - s₂ ^ 2)) * G) * (L + 3)) := by
  have hVS' : V ⊆ S.carrier := subset_closure.trans hVS
  have hs₁0 : 0 < s₁ := (S.inner_mem i).1.trans hs₁
  have : 0 < s₂ := hs₁0.trans hs
  have hs₂2 : 0 < 1 - s₂ ^ 2 := by nlinarith
  set C := M + 4 * M / (1 - s₂ ^ 2)
  have hC0 : 0 ≤ C := add_nonneg hM0 (div_nonneg (by linarith) hs₂2.le)
  set E := shellTest s₁ s₂ L Y a with hEdef
  obtain ⟨hEc, hEs, hEt⟩ := contDiff_shellTest L Y hs₁0.le hs ha
  rw [← hEdef] at hEc hEs hEt
  have hta : tsupport E ⊆ ann S i := fun ζ hζ ↦ ⟨hs₁.trans_le (hEt hζ).2, (hEt hζ).1⟩
  have hEnn : ∀ ζ, 0 ≤ E ζ := indicator_nonneg fun ζ _ ↦
    mul_nonneg (cutoff_nonneg _ _ _) (barrier_nonneg _ _)
  have hweak := (integral_gcol_laplacian S hH hV hVS hz i hEc hEs hta).1 hEnn
  have hEz : (S.collar i).source.indicator (E ∘ S.collar i) z ≤ L + 2 :=
    indicator_apply_le' (fun _ ↦ shellTest_le hL _ _ _ _ _) fun _ ↦ by linarith
  have hint := (integrable_gcol_mul_laplacian S hH hV hVS hz i hEc hEs hta).neg
  set g := gcol S V z i
  have hg0 : ∀ ζ, 0 ≤ g ζ := gcol_nonneg S hH hV hVS' hz i
  have hgm : Measurable g := measurable_gcol S hH hV hVS' hz i
  set B : Set ℂ := {ζ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂}
  obtain ⟨hBc, hgB⟩ : IsCompact B ∧ IntegrableOn g B :=
    integrableOn_gcol_band S hH hV hVS hz i hs₁ hs₂
  set H : ℂ → ℝ := fun ζ ↦ -(g ζ * Δ E ζ) + C * (L + 3) * B.indicator g ζ with hHdef
  have hHi : Integrable H :=
    hint.add ((hgB.integrable_indicator hBc.measurableSet).const_mul _)
  have hHval : ∫ ζ, H ζ ≤ (2 * Real.pi + C * G) * (L + 3) := by
    have h1 : ∫ ζ, H ζ = -(∫ ζ, g ζ * Δ E ζ) + C * (L + 3) * ∫ ζ in B, g ζ := by
      rw [hHdef, integral_add (f := fun ζ ↦ -(g ζ * Δ E ζ)) hint
        ((hgB.integrable_indicator hBc.measurableSet).const_mul _), integral_neg,
        integral_const_mul, integral_indicator hBc.measurableSet]
    have h2 : ∫ ζ in B, g ζ ≤ G := by
      have h3 := ofReal_integral_eq_lintegral_ofReal hgB (ae_of_all _ hg0)
      exact (ENNReal.ofReal_le_ofReal_iff hG0).1 (h3.trans_le hG)
    have h4 : 2 * Real.pi * (S.collar i).source.indicator (E ∘ S.collar i) z
        ≤ 2 * Real.pi * (L + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 : C * (L + 3) * ∫ ζ in B, g ζ ≤ C * (L + 3) * G :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 (by linarith))
    rw [h1]
    linarith
  -- the pointwise inequalities
  have hHnn : ∀ ζ, 0 ≤ H ζ := by
    intro ζ
    have hBg : 0 ≤ C * (L + 3) * B.indicator g ζ :=
      mul_nonneg (mul_nonneg hC0 (by linarith)) (indicator_nonneg (fun w _ ↦ hg0 w) ζ)
    rcases eq_or_ne (g ζ) 0 with hg | hg
    · simp only [hHdef, hg, zero_mul, neg_zero, zero_add]
      exact hBg
    have hζV : (S.collar i).symm ζ ∈ V := by
      by_contra h
      exact hg (gcol_eq_zero S i h)
    have hζ1 : ‖ζ‖ < 1 := by
      by_contra h
      exact hg (indicator_of_notMem (fun h' : ζ ∈ ann S i ↦ h h'.2) _)
    have key : 0 ≤ -Δ E ζ + C * (L + 3) * B.indicator (fun _ ↦ (1 : ℝ)) ζ :=
      neg_laplacian_shellTest_add_nonneg hs₁0.le hs hs₂ hL hM0 hM ha hζ1
        fun h1 ↦ hup ζ h1 hζ1 hζV
    have e : H ζ = g ζ * (-Δ E ζ + C * (L + 3) * B.indicator (fun _ ↦ (1 : ℝ)) ζ) := by
      simp only [hHdef]
      by_cases h : ζ ∈ B
      · rw [indicator_of_mem h, indicator_of_mem h]; ring
      · rw [indicator_of_notMem h, indicator_of_notMem h]; ring
    rw [e]
    exact mul_nonneg (hg0 ζ) key
  have hFH : ∀ ζ ∈ F, dens ζ * g ζ ≤ H ζ := by
    intro ζ hζ
    obtain ⟨h1, h2⟩ := hFs hζ
    have hB : ζ ∉ B := fun h ↦ not_le.2 h1 h.2
    have e : H ζ = g ζ * -Δ E ζ := by
      simp only [hHdef]
      rw [indicator_of_notMem hB]
      ring
    rw [e, mul_comm]
    by_cases hζV : (S.collar i).symm ζ ∈ V
    swap
    · have h0 : g ζ = 0 := gcol_eq_zero S i hζV
      rw [h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hg0 ζ)
    have h3 : 1 ≤ Y - yfun a ζ := by linarith [hup ζ (hs.le.trans h1.le) h2 hζV]
    have h4 : Y - yfun a ζ ≤ 1 + L := by linarith [hlow ζ hζ hζV]
    exact dens_le_neg_laplacian_shellTest hs₁0.le hs ha h1 h2 h3 h4
  rw [setLIntegral_areaDisc hF (fun ζ hζ ↦ mem_ball_zero_iff.2 (hFs hζ).2) hgm.ennreal_ofReal]
  refine (setLIntegral_mono' hF fun ζ hζ ↦ ?_).trans ((setLIntegral_le_lintegral F
    fun ζ ↦ ENNReal.ofReal (H ζ)).trans ?_)
  · rw [← ENNReal.ofReal_mul (dens_nonneg ζ)]
    exact ENNReal.ofReal_le_ofReal (hFH ζ hζ)
  rw [← ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ hHnn)]
  exact ENNReal.ofReal_le_ofReal hHval

/-! ### The shell in one end -/

omit [PreconnectedSpace X] in
/-- The part of a disc at distance at least `ρ` from the centre is measurable. -/
theorem measurableSet_far {z : X} {r ρ : ℝ} :
    MeasurableSet {w ∈ hypDisc S.carrier z r | ENNReal.ofReal ρ ≤ hypEDist S.carrier z w} := by
  have h : {w ∈ hypDisc S.carrier z r | ENNReal.ofReal ρ ≤ hypEDist S.carrier z w}
      = hypDisc S.carrier z r \ hypDisc S.carrier z ρ := by
    ext w
    refine ⟨fun h ↦ ⟨h.1, fun h' ↦ not_lt.2 h.2 h'.2⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    exact not_lt.1 fun h' ↦ h.2 ⟨h.1.1, h'⟩
  rw [h]
  exact (isOpen_hypDisc S.isOpen_carrier hH z _).measurableSet.diff
    (isOpen_hypDisc S.isOpen_carrier hH z _).measurableSet

omit hH [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The width of the barrier for a shell of width `a`, when the distances of the surface and of the
disc are comparable with ratio `1 ± θ` up to the constant `CA`. -/
private theorem shell_width_le {θ CA a r Δr : ℝ} (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hCA0 : 0 ≤ CA)
    (ha : 0 < a) (hr : 0 < r) (hΔ : Δr ≤ r) :
    (Δr + CA) / (1 - θ) - ((Δr - a - CA) / (1 + θ) - 2 * Real.log 2) ≤
      4 * θ * r + (3 * CA + a + 2) := by
  have h1θ : 0 < 1 - θ := by linarith
  have h2θ : 0 < 1 + θ := by linarith
  have h3 : Δr / (1 - θ) - Δr / (1 + θ) ≤ 4 * θ * r := by
    have h4 : Δr / (1 - θ) - Δr / (1 + θ) = Δr * (2 * θ / ((1 - θ) * (1 + θ))) := by
      rw [div_sub_div _ _ h1θ.ne' h2θ.ne', mul_div_assoc']
      ring
    have h5 : 0 ≤ 2 * θ / ((1 - θ) * (1 + θ)) :=
      div_nonneg (by linarith) (mul_pos h1θ h2θ).le
    have h6 : 2 * θ / ((1 - θ) * (1 + θ)) ≤ 4 * θ := by
      rw [div_le_iff₀ (mul_pos h1θ h2θ)]
      have : θ * θ ≤ 1 / 4 * (1 / 4) := mul_le_mul hθ4 hθ4 hθ0.le (by norm_num)
      have h7 : 2 ≤ 4 * ((1 - θ) * (1 + θ)) := by linarith
      have := mul_le_mul_of_nonneg_left h7 hθ0.le
      linarith
    rw [h4]
    refine (mul_le_mul_of_nonneg_right hΔ h5).trans ?_
    exact (mul_le_mul_of_nonneg_left h6 hr.le).trans_eq (by ring)
  have h8 : CA / (1 - θ) ≤ 2 * CA := by
    rw [div_le_iff₀ h1θ]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - θ) by linarith) hCA0
    linarith
  have h9 : (a + CA) / (1 + θ) ≤ a + CA := div_le_self (by linarith) (by linarith)
  have e : (Δr + CA) / (1 - θ) - ((Δr - a - CA) / (1 + θ) - 2 * Real.log 2)
      = (Δr / (1 - θ) - Δr / (1 + θ)) + CA / (1 - θ) + (a + CA) / (1 + θ) + 2 * Real.log 2 := by
    ring
  have := Real.log_two_lt_d9
  rw [e]
  linarith

omit hH [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
/-- The part of a funnel in a measurable set, read in the collar, is measurable, and it is the
preimage of this set of the collar. -/
private theorem funnel_inter_eq_preimage (i : Fin S.numEnds) {t s : ℝ} (hts : t < s)
    (hi : S.inner i < s) {E : Set X} (hE : MeasurableSet E) :
    MeasurableSet ({ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩ (S.collar i).symm ⁻¹' E) ∧
      S.funnel i s ∩ E = S.funnel i t ∩
        S.collar i ⁻¹' ({ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩ (S.collar i).symm ⁻¹' E) := by
  set F : Set ℂ := {ζ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩ (S.collar i).symm ⁻¹' E
  have hfun : S.funnel i s ⊆ S.funnel i t := fun x hx ↦ ⟨hx.1, hts.trans hx.2.1, hx.2.2⟩
  have hAn : MeasurableSet {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hFm : MeasurableSet F := by
    have htar : {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ⊆ (S.collar i).target := fun ζ hζ ↦
      ann_subset_target S i ⟨hi.trans hζ.1, hζ.2⟩
    have h : F = {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩
        ((S.collar i).target ∩ (S.collar i).symm ⁻¹' E) := by
      ext ζ
      exact ⟨fun h ↦ ⟨h.1, htar h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    rw [h]
    exact hAn.inter (measurableSet_inter_preimage_of_continuousOn
      (S.collar i).continuousOn_symm (S.collar i).open_target.measurableSet hE)
  refine ⟨hFm, ?_⟩
  ext x
  constructor
  · intro h
    refine ⟨hfun h.1, ⟨h.1.2.1, h.1.2.2⟩, ?_⟩
    rw [mem_preimage, (S.collar i).left_inv h.1.1]
    exact h.2
  · rintro ⟨h3, h4, h5⟩
    refine ⟨⟨h3.1, h4.1, h4.2⟩, ?_⟩
    rwa [mem_preimage, (S.collar i).left_inv h3.1] at h5

/-- The integral of the Green function over the band `s₁ ≤ |ζ| ≤ s₂` of a collar is controlled by
its integral over the corresponding band of the surface. -/
private theorem lintegral_gcol_band_le {A : Measure X} {V : Set X} (hVo : IsOpen V)
    (hVS : V ⊆ S.carrier) {z : X} (hzV : z ∈ V) (i : Fin S.numEnds) {t s₁ s₂ : ℝ} {B Cb G : ℝ≥0}
    (hti : S.inner i < t) (h1 : t < s₁) (h21 : s₂ < 1) (hB0 : 0 < B)
    (hlo : B⁻¹ • areaDisc.restrict {ζ | t < ‖ζ‖} ≤ S.push i t A)
    (hCb : ∫⁻ x in collarBand S i s₁ s₂, ENNReal.ofReal (green S.carrier z x) ∂A ≤ Cb)
    (hG : B * Cb ≤ G) :
    ∫⁻ ζ in {ζ : ℂ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂}, ENNReal.ofReal (gcol S V z i ζ) ≤
      ENNReal.ofReal G := by
  set Bd := {ζ : ℂ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂}
  have hBm : MeasurableSet Bd :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  have hgm := measurable_gcol S hH hVo hVS hzV i
  have h3 : ∫⁻ ζ in Bd, ENNReal.ofReal (gcol S V z i ζ)
      ≤ ∫⁻ ζ in Bd, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc := by
    have hB1 : Bd ⊆ ball 0 1 := fun ζ hζ ↦ mem_ball_zero_iff.2 (hζ.2.trans_lt h21)
    rw [setLIntegral_areaDisc hBm hB1 hgm.ennreal_ofReal]
    refine setLIntegral_mono' hBm fun ζ hζ ↦ le_mul_of_one_le_left zero_le ?_
    exact ENNReal.one_le_ofReal.2 (one_le_dens (mem_ball_zero_iff.1 (hB1 hζ)))
  have h4 := setLIntegral_gcol_le S i hgm hti hB0 hlo hBm
    fun ζ hζ ↦ h1.trans_le hζ.1
  have h5 : ∫⁻ x in S.funnel i t ∩ S.collar i ⁻¹' Bd, ENNReal.ofReal (green V z x) ∂A
      ≤ (Cb : ℝ≥0∞) := by
    refine le_trans ?_ hCb
    refine le_trans (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (green_le_green_all S hH hVo S.isOpen_carrier hVS subset_rfl hzV x))
      (lintegral_mono_set fun x hx ↦ ?_)
    exact ⟨hx.1.1, hx.2.1, hx.2.2⟩
  refine h3.trans (h4.trans ?_)
  rw [ENNReal.ofReal_coe_nnreal]
  exact (mul_le_mul_right h5 _).trans (by exact_mod_cast hG)

include hS in
/-- The integral of the Green function of `D(z, r)` over the part of the shell of width `a` which
lies in one end. The constants of the error do not depend on the ratio `θ` of the distances. -/
theorem lintegral_shell_end {A : Measure X} {z : X} (hz : z ∈ S.carrier) {r a θ CA M t s₁ s₂ : ℝ}
    {B Cb G : ℝ≥0} (i : Fin S.numEnds) (hti : S.inner i < t) (h1 : t < s₁) (h2 : s₁ < s₂)
    (h21 : s₂ < 1) (hM0 : 0 ≤ M)
    (hM : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖fderiv ℝ (cutoff s₁ s₂) ζ‖ ≤ M ∧ |Δ (cutoff s₁ s₂) ζ| ≤ M)
    (hB0 : 0 < B) (hlo : B⁻¹ • areaDisc.restrict {ζ | t < ‖ζ‖} ≤ S.push i t A)
    (hup : S.push i t A ≤ B • areaDisc.restrict {ζ | t < ‖ζ‖})
    (hCb : ∫⁻ x in collarBand S i s₁ s₂, ENNReal.ofReal (green S.carrier z x) ∂A ≤ Cb)
    (hG : B * Cb ≤ G) (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hCA0 : 0 ≤ CA) (ha : 0 < a) (hr : 0 < r)
    (hdist : ∃ (a₀ : ℂ) (b : ℝ), ‖a₀‖ < 1 ∧ 0 ≤ b ∧
        ∀ x ∈ S.funnel i t, b + (1 - θ) * dd a₀ (S.collar i x) - CA ≤ dS S z x ∧
          dS S z x ≤ b + (1 + θ) * dd a₀ (S.collar i x) + CA) :
    ∫⁻ w in S.funnel i s₂ ∩
        {w ∈ hypDisc S.carrier z r | ENNReal.ofReal (r - a) ≤ hypEDist S.carrier z w},
        ENNReal.ofReal (green (hypDisc S.carrier z r) z w) ∂A
      ≤ ENNReal.ofReal (B * (2 * Real.pi + (M + 4 * M / (1 - s₂ ^ 2)) * G)
          * (4 * θ * r + (3 * CA + a + 2) + 3)) := by
  obtain ⟨hVo, hVS, hVc, hzV⟩ := disc_props S hS hH hz hr
  have h1i : S.inner i < s₁ := hti.trans h1
  have hs₂2 : 0 < 1 - s₂ ^ 2 := by
    have : 0 < s₂ := (S.inner_mem i).1.trans (h1i.trans h2)
    nlinarith
  set V := hypDisc S.carrier z r
  set Sh := {w ∈ V | ENNReal.ofReal (r - a) ≤ hypEDist S.carrier z w}
  have hShm : MeasurableSet Sh := measurableSet_far S hH
  set Cs := 2 * Real.pi + (M + 4 * M / (1 - s₂ ^ 2)) * G
  have hCs0 : 0 ≤ Cs :=
    add_nonneg Real.two_pi_pos.le (mul_nonneg
      (add_nonneg hM0 (div_nonneg (by linarith) hs₂2.le)) G.coe_nonneg)
  set C' := 3 * CA + a + 2 with hC'
  have hL0 : 0 ≤ 4 * θ * r + C' := by
    have := mul_nonneg hθ0.le hr.le
    rw [hC']
    linarith
  have h12 : t < s₂ := h1.trans h2
  have hfun : S.funnel i s₂ ⊆ S.funnel i t := fun x hx ↦ ⟨hx.1, h12.trans hx.2.1, hx.2.2⟩
  obtain ⟨a₀, b, ha₀, hb, hd⟩ := hdist
  have hVr : ∀ x ∈ S.funnel i t, x ∈ V → dS S z x < r := fun x _ hx ↦
    dS_lt_of_mem_hypDisc S hH hz hx
  rcases lt_or_ge (r + CA) b with hbr | _
  · have h0 : S.funnel i s₂ ∩ Sh = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      have h3 := hVr x (hfun hx.1) hx.2.1
      have h4 := (hd x (hfun hx.1)).1
      have h5 : 0 ≤ (1 - θ) * dd a₀ (S.collar i x) :=
        mul_nonneg (by linarith) (dD_nonneg _ _)
      linarith
    rw [h0, setLIntegral_empty]
    exact zero_le
  set Δr := r - b
  set Y₂ := (Δr + CA) / (1 - θ) with hY₂
  set Y₁ := (Δr - a - CA) / (1 + θ) - 2 * Real.log 2
  set L := max 0 (Y₂ - Y₁)
  have h1θ : 0 < 1 - θ := by linarith
  have h2θ : 0 < 1 + θ := by linarith
  have hL : L ≤ 4 * θ * r + C' :=
    max_le hL0 (shell_width_le hθ0 hθ4 hCA0 ha hr (show Δr ≤ r by linarith))
  set F : Set ℂ := {ζ | s₂ < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩ (S.collar i).symm ⁻¹' Sh
  obtain ⟨hFm, hset⟩ := funnel_inter_eq_preimage S i h12 (h1i.trans h2) hShm
  have hmem : ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      (S.collar i).symm ζ ∈ S.funnel i t ∧ S.collar i ((S.collar i).symm ζ) = ζ := by
    intro ζ h3 h4
    obtain ⟨h5, h6⟩ := collar_symm_mem S i (hti.trans h3) h4.le
    exact ⟨⟨h5, by rwa [h6], by rwa [h6]⟩, h6⟩
  have hband := lintegral_gcol_band_le S hH hVo hVS hzV i hti h1 h21 hB0 hlo hCb hG
  have hbar := lintegral_gcol_shell_le S hH hVo hVc hzV i (s₁ := s₁) (s₂ := s₂) (M := M)
    (G := G) (L := L) (Y := Y₂ + 1) h1i h2 h21 (le_max_left _ _) hM0 G.coe_nonneg hM hband
    ha₀ (fun ζ h3 h4 h5 ↦ by
      obtain ⟨h6, h7⟩ := hmem ζ (h1.trans_le h3) h4
      have h8 := hVr _ h6 h5
      have h9 := (hd _ h6).1
      rw [h7] at h9
      rw [add_sub_cancel_right, hY₂, le_div_iff₀ h1θ]
      have h10 := mul_le_mul_of_nonneg_left (yfun_bounds ha₀ h4).2 h1θ.le
      linarith) hFm inter_subset_left (fun ζ h3 _ ↦ by
      obtain ⟨⟨h4, h5⟩, h6⟩ := h3
      obtain ⟨h7, h8⟩ := hmem ζ (h12.trans h4) h5
      have h9 := (hd _ h7).2
      rw [h8] at h9
      have h10 : r - a ≤ dS S z ((S.collar i).symm ζ) := by
        have hfin := (dS_finite_continuous_triangle S hH).1 z hz _ (hVS h6.1)
        rcases le_total (r - a) 0 with h | _
        · exact h.trans ENNReal.toReal_nonneg
        exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h6.2
      have h11 : (Δr - a - CA) / (1 + θ) ≤ dd a₀ ζ := by
        rw [div_le_iff₀ h2θ]
        linarith
      have h13 := (yfun_bounds ha₀ h5).1
      have h14 : Y₂ - Y₁ ≤ L := le_max_right _ _
      linarith)
  rw [hset]
  refine (setLIntegral_funnel_le S i (measurable_gcol S hH hVo hVS hzV i) hti hup hFm
    fun ζ hζ ↦ h12.trans hζ.1.1).trans ?_
  refine (mul_le_mul_right hbar _).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul B.coe_nonneg, mul_assoc (B : ℝ)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ B.coe_nonneg)
  exact mul_le_mul_of_nonneg_left (by linarith) hCs0

end FRS.Density
