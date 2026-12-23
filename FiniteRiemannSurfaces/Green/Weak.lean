/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Green.Pole
public import AnalysisToolkit.Complex.LogPotential
public import AnalysisToolkit.Complex.WeakLaplacian
public import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# The weak equation of the Green function (blueprint M05, sections 11-12)

Measurability and local integrability, the submean inequality also across the boundary, and
`Δg ≥ -2πδ_z` in the sense of distributions, with equality inside the open set.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology TauCeti InnerProductSpace AnalysisToolkit
open scoped Manifold Real Laplacian

namespace FRS

/-! ### Submean functions on the plane are weakly subharmonic -/

/-- Taylor's formula of order two with a bound for the remainder. -/
private theorem abs_taylor_two_le {g g₁ g₂ g₃ : ℝ → ℝ} {C s : ℝ} (hs : 0 ≤ s)
    (h1 : ∀ t, HasDerivAt g (g₁ t) t) (h2 : ∀ t, HasDerivAt g₁ (g₂ t) t)
    (h3 : ∀ t, HasDerivAt g₂ (g₃ t) t) (hC : ∀ t, |g₃ t| ≤ C) :
    |g s - g 0 - s * g₁ 0 - s ^ 2 / 2 * g₂ 0| ≤ C * s ^ 3 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have step : ∀ {f f' : ℝ → ℝ} {B : ℝ}, (∀ t, HasDerivAt f (f' t) t) → 0 ≤ B →
      (∀ t ∈ Icc 0 s, |f' t| ≤ B) → ∀ t ∈ Icc 0 s, |f t - f 0| ≤ B * s := by
    intro f f' B hf hB hb t ht
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (C := B)
      (fun x _ ↦ (hf x).hasDerivWithinAt) (fun x hx ↦ hb x (Ico_subset_Icc_self hx)) t ht
    rw [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left ht.2 hB)
  have k2 : ∀ t ∈ Icc 0 s, |g₂ t - g₂ 0| ≤ C * s := step h3 hC0 fun t _ ↦ hC t
  have k1 : ∀ t ∈ Icc 0 s, |g₁ t - g₁ 0 - t * g₂ 0| ≤ C * s * s := by
    intro t ht
    have hd : ∀ x, HasDerivAt (fun x ↦ g₁ x - x * g₂ 0) (g₂ x - g₂ 0) x := fun x ↦
      (h2 x).sub (hasDerivAt_mul_const (g₂ 0))
    have := step hd (mul_nonneg hC0 hs) k2 t ht
    simp only [zero_mul, sub_zero] at this
    rwa [sub_right_comm]
  have hd : ∀ x, HasDerivAt (fun x ↦ g x - x * g₁ 0 - x ^ 2 / 2 * g₂ 0)
      (g₁ x - g₁ 0 - x * g₂ 0) x := fun x ↦ by
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 * g₂ 0) (x * g₂ 0) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).mul_const (g₂ 0)
      refine this.congr_deriv ?_
      push_cast
      ring
    exact ((h1 x).sub (hasDerivAt_mul_const (g₁ 0))).sub h4
  have := step hd (mul_nonneg (mul_nonneg hC0 hs) hs) k1 s (right_mem_Icc.2 hs)
  have e : g s - g 0 - s * g₁ 0 - s ^ 2 / 2 * g₂ 0
      = g s - s * g₁ 0 - s ^ 2 / 2 * g₂ 0 - g 0 := by ring
  rw [e, show C * s ^ 3 = C * s * s * s by ring]
  simpa using this

-- needed for the norm on the third derivative
set_option maxSynthPendingDepth 3 in
/-- The circle average of a smooth compactly supported function, up to order three. -/
private theorem exists_abs_circleAverage_sub_le {E : ℂ → ℝ} (hE : ContDiff ℝ (⊤ : ℕ∞) E)
    (hc : HasCompactSupport E) :
    ∃ C : ℝ, ∀ b : ℂ, ∀ s : ℝ, 0 ≤ s →
      |Real.circleAverage E b s - E b - s ^ 2 / 4 * Δ E b| ≤ C * s ^ 3 := by
  set D1 := fderiv ℝ E
  set D2 := fderiv ℝ D1
  set D3 := fderiv ℝ D2
  have c1 : ContDiff ℝ (⊤ : ℕ∞) D1 := hE.fderiv_right (by exact_mod_cast le_top)
  have c2 : ContDiff ℝ (⊤ : ℕ∞) D2 := c1.fderiv_right (by exact_mod_cast le_top)
  have c3 : ContDiff ℝ (⊤ : ℕ∞) D3 := c2.fderiv_right (by exact_mod_cast le_top)
  have h1le : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨M, hM⟩ := c3.continuous.bounded_above_of_compact_support
    (((hc.fderiv ℝ).fderiv ℝ).fderiv ℝ)
  refine ⟨M, fun b s hs ↦ ?_⟩
  set w : ℝ → ℂ := fun θ ↦ circleMap 0 1 θ
  have hwn : ∀ θ, ‖w θ‖ = 1 := fun θ ↦ by simp [w]
  have hcm : ∀ θ, circleMap b s θ = b + s • w θ := fun θ ↦ by
    simp [w, circleMap, Complex.real_smul]
  set P : ℝ → ℝ := fun θ ↦ E b + s * (Real.cos θ * D1 b 1 + Real.sin θ * D1 b Complex.I)
    + s ^ 2 / 2 * (Real.cos θ ^ 2 * D2 b 1 1
      + Real.sin θ * Real.cos θ * (D2 b 1 Complex.I + D2 b Complex.I 1)
      + Real.sin θ ^ 2 * D2 b Complex.I Complex.I)
  have hwθ : ∀ θ, w θ = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := fun θ ↦ by
    simp [w, circleMap, Complex.exp_mul_I, Complex.real_smul]
  have hbound : ∀ θ, |E (circleMap b s θ) - P θ| ≤ M * s ^ 3 := by
    intro θ
    have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ b + t • w θ) (w θ) t := fun t ↦ by
      simpa using ((hasDerivAt_id t).smul_const (w θ)).const_add b
    have g1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ E (b + t • w θ)) (D1 (b + t • w θ) (w θ)) t :=
      fun t ↦ ((hE.differentiable h1le _).hasFDerivAt).comp_hasDerivAt t (hline t)
    have g2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ D1 (b + t • w θ) (w θ))
        (D2 (b + t • w θ) (w θ) (w θ)) t := fun t ↦ by
      have := ((c1.differentiable h1le _).hasFDerivAt).comp_hasDerivAt t (hline t)
      simpa using this.clm_apply (hasDerivAt_const t (w θ))
    have g3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ D2 (b + t • w θ) (w θ) (w θ))
        (D3 (b + t • w θ) (w θ) (w θ) (w θ)) t := fun t ↦ by
      have := ((c2.differentiable h1le _).hasFDerivAt).comp_hasDerivAt t (hline t)
      have := (this.clm_apply (hasDerivAt_const t (w θ))).clm_apply (hasDerivAt_const t (w θ))
      simpa using this
    have hC : ∀ t : ℝ, |D3 (b + t • w θ) (w θ) (w θ) (w θ)| ≤ M := fun t ↦ by
      have h := (D3 (b + t • w θ) (w θ) (w θ)).le_opNorm (w θ)
      have h' := (D3 (b + t • w θ) (w θ)).le_opNorm (w θ)
      have h'' := (D3 (b + t • w θ)).le_opNorm (w θ)
      rw [hwn, mul_one] at h h' h''
      exact h.trans (h'.trans (h''.trans (hM _)))
    have := abs_taylor_two_le hs g1 g2 g3 hC
    simp only [zero_smul, add_zero] at this
    have e : E (circleMap b s θ) - P θ
        = E (b + s • w θ) - E b - s * D1 b (w θ) - s ^ 2 / 2 * D2 b (w θ) (w θ) := by
      rw [hcm, hwθ]
      simp only [P, map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul]
      ring
    rwa [e]
  have hPc : Continuous P := by
    simp only [P]
    fun_prop
  have hPi : ∫ θ in (0 : ℝ)..2 * π, P θ
      = 2 * π * (E b + s ^ 2 / 4 * (D2 b 1 1 + D2 b Complex.I Complex.I)) := by
    have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (2 * π) :=
      fun f hf ↦ hf.intervalIntegrable _ _
    simp only [P]
    rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
    simp only [intervalIntegral.integral_mul_const, integral_cos, integral_sin,
      integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁, intervalIntegral.integral_const,
      Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, smul_eq_mul]
    ring
  have hΔ : Δ E b = D2 b 1 1 + D2 b Complex.I Complex.I := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_two_apply, D2, D1]
  have hEc : Continuous fun θ ↦ E (circleMap b s θ) :=
    hE.continuous.comp (continuous_circleMap b s)
  have hdiff : Real.circleAverage E b s - E b - s ^ 2 / 4 * Δ E b
      = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (E (circleMap b s θ) - P θ) := by
    rw [intervalIntegral.integral_sub (hEc.intervalIntegrable _ _) (hPc.intervalIntegrable _ _),
      hPi, Real.circleAverage_def, smul_eq_mul, hΔ]
    field_simp
    ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (f := fun θ ↦ E (circleMap b s θ) - P θ) (C := M * s ^ 3) fun θ _ ↦ hbound θ
  rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at hnorm
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 Real.two_pi_pos), inv_mul_le_iff₀ Real.two_pi_pos]
  linarith

/-- Circle averaging of a fixed radius is symmetric for the pairing of a bounded integrable
function with a bounded continuous integrable function. -/
private theorem integral_mul_circleAverage_comm {N E : ℂ → ℝ} (hNm : Measurable N)
    (hNi : Integrable N) {BN : ℝ} (hNb : ∀ b, ‖N b‖ ≤ BN) (hEc : Continuous E)
    (hEi : Integrable E) {BE : ℝ} (hBE : ∀ b, ‖E b‖ ≤ BE) (s : ℝ) :
    (Integrable fun b ↦ N b * Real.circleAverage E b s) ∧
      (Integrable fun b ↦ Real.circleAverage N b s * E b) ∧
      ∫ b, N b * Real.circleAverage E b s = ∫ b, Real.circleAverage N b s * E b := by
  set ν := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hav : ∀ (f : ℂ → ℝ) (b : ℂ), Real.circleAverage f b s
      = (2 * π)⁻¹ * ∫ θ, f (circleMap b s θ) ∂ν := fun f b ↦ by
    rw [Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hcm : Continuous fun p : ℂ × ℝ ↦ circleMap p.1 s p.2 := by
    unfold circleMap; fun_prop
  have i1 : Integrable (fun p : ℂ × ℝ ↦ N p.1 * E (circleMap p.1 s p.2))
      (volume.prod ν) :=
    (hNi.comp_fst ν).mul_bdd (hEc.comp hcm).aestronglyMeasurable (.of_forall fun _ ↦ hBE _)
  have i2 : Integrable (fun p : ℂ × ℝ ↦ N (circleMap p.1 (-s) p.2) * E p.1)
      (volume.prod ν) := by
    have hcm' : Measurable fun p : ℂ × ℝ ↦ circleMap p.1 (-s) p.2 := by
      refine Continuous.measurable ?_
      unfold circleMap; fun_prop
    exact (hEi.comp_fst ν).bdd_mul (hNm.comp hcm').aestronglyMeasurable
      (.of_forall fun _ ↦ hNb _)
  have shift : ∀ θ : ℝ, ∫ b, N b * E (circleMap b s θ)
      = ∫ b, N (circleMap b (-s) θ) * E b := fun θ ↦ by
    set v : ℂ := circleMap 0 s θ
    have h1 : ∀ b, circleMap b s θ = b + v := fun b ↦ by simp [v, circleMap]
    have h2 : ∀ b, circleMap b (-s) θ = b - v := fun b ↦ by
      simp [v, circleMap, sub_eq_add_neg]
    simp only [h1, h2]
    rw [← integral_add_right_eq_self (fun b ↦ N (b - v) * E b) v]
    simp only [add_sub_cancel_right]
  have hN' : ∀ b, Real.circleAverage N b s
      = (2 * π)⁻¹ * ∫ θ, N (circleMap b (-s) θ) ∂ν := fun b ↦ by
    rw [← Real.circleAverage_neg_radius, Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have l1 : ∫ b, N b * Real.circleAverage E b s
      = (2 * π)⁻¹ * ∫ b, ∫ θ, N b * E (circleMap b s θ) ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun b ↦ ?_)
    simp only [hav, integral_const_mul]
    ring
  have l2 : ∫ b, Real.circleAverage N b s * E b
      = (2 * π)⁻¹ * ∫ b, ∫ θ, N (circleMap b (-s) θ) * E b ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun b ↦ ?_)
    simp only [integral_mul_const, hN', mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · refine (i1.integral_prod_left.const_mul (2 * π)⁻¹).congr (.of_forall fun b ↦ ?_)
    simp only [hav, integral_const_mul]
    ring
  · refine (i2.integral_prod_left.const_mul (2 * π)⁻¹).congr (.of_forall fun b ↦ ?_)
    simp only [integral_mul_const, hN', mul_assoc]
  · rw [l1, l2, integral_integral_swap i1,
      integral_integral_swap (f := fun b θ ↦ N (circleMap b (-s) θ) * E b) i2]
    simp only [shift]

/-- A continuous function with the submean property is weakly subharmonic. -/
private theorem integral_mul_laplacian_nonneg_of_submean {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {M : ℂ → ℝ} (hM : ContinuousOn M Ω)
    (hsub : ∀ b : ℂ, ∀ s : ℝ, 0 < s → closedBall b s ⊆ Ω → M b ≤ Real.circleAverage M b s)
    {E : ℂ → ℝ} (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hc : HasCompactSupport E)
    (hs : tsupport E ⊆ Ω) (h0 : ∀ ζ, 0 ≤ E ζ) : 0 ≤ ∫ ζ, M ζ * Δ E ζ := by
  classical
  set L := tsupport E
  have hLc : IsCompact L := hc
  obtain ⟨δ, hδ, hδΩ⟩ := hLc.exists_cthickening_subset_open hΩ hs
  set K := cthickening δ L
  have hKc : IsCompact K := hLc.cthickening
  have hLK : L ⊆ K := self_subset_cthickening L
  set N : ℂ → ℝ := K.piecewise M 0 with hN
  have hNm : Measurable N :=
    (hM.mono hδΩ).measurable_piecewise continuousOn_const hKc.measurableSet
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hM.mono hδΩ)
  have hNb : ∀ b, ‖N b‖ ≤ max B 0 := fun b ↦ by
    by_cases hb : b ∈ K
    · rw [hN, piecewise_eq_of_mem _ _ _ hb]; exact (hB b hb).trans (le_max_left _ _)
    · rw [hN, piecewise_eq_of_notMem _ _ _ hb]; simp
  have hNi : Integrable N :=
    ((hM.mono hδΩ).integrableOn_compact hKc).integrable_indicator hKc.measurableSet
      |>.congr (.of_forall fun b ↦ by
        by_cases hb : b ∈ K
        · simp [N, hb]
        · simp [N, hb])
  have hEc : Continuous E := hE.continuous
  have hEi : Integrable E := hEc.integrable_of_hasCompactSupport hc
  obtain ⟨BE, hBE⟩ := hEc.bounded_above_of_compact_support hc
  have hΔc : Continuous (Δ E) := (hE.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  have hΔ0 : ∀ b ∉ L, Δ E b = 0 := fun b hb ↦ by
    have : E =ᶠ[𝓝 b] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 hb
    rw [(laplacian_congr_nhds this).self_of_nhds]
    simp
  have hNΔ : ∫ b, N b * Δ E b = ∫ b, M b * Δ E b := by
    refine integral_congr_ae (.of_forall fun b ↦ ?_)
    by_cases hb : b ∈ L
    · simp only [N, piecewise_eq_of_mem _ _ _ (hLK hb)]
    · simp only [hΔ0 b hb, mul_zero]
  have hNΔi : Integrable fun b ↦ N b * Δ E b := by
    have hΔs : HasCompactSupport (Δ E) := HasCompactSupport.intro hLc hΔ0
    obtain ⟨BΔ, hBΔ⟩ := hΔc.bounded_above_of_compact_support hΔs
    exact hNi.mul_bdd hΔc.aestronglyMeasurable (.of_forall hBΔ)
  obtain ⟨C, hC⟩ := exists_abs_circleAverage_sub_le hE hc
  have key : ∀ s ∈ Ioo 0 δ,
      0 ≤ (∫ b, M b * Δ E b) + 4 * C * (∫ b, ‖N b‖) * s := by
    intro s hs'
    have hs0 : 0 < s := hs'.1
    obtain ⟨hav_i, hav_i', swap⟩ :=
      integral_mul_circleAverage_comm hNm hNi hNb hEc hEi hBE s
    have hNE : Integrable fun b ↦ N b * E b := hNi.mul_bdd hEc.aestronglyMeasurable
      (.of_forall hBE)
    have mono : ∫ b, N b * E b ≤ ∫ b, N b * Real.circleAverage E b s := by
      rw [swap]
      refine integral_mono hNE hav_i' fun b ↦ ?_
      by_cases hb : b ∈ L
      swap
      · simp [image_eq_zero_of_notMem_tsupport hb]
      refine mul_le_mul_of_nonneg_right ?_ (h0 b)
      have hbK : closedBall b s ⊆ K :=
        (closedBall_subset_closedBall hs'.2.le).trans (closedBall_subset_cthickening hb δ)
      have : Real.circleAverage N b s = Real.circleAverage M b s := by
        refine Real.circleAverage_congr_sphere fun y hy ↦ ?_
        rw [abs_of_pos hs0] at hy
        exact piecewise_eq_of_mem _ _ _ (hbK (sphere_subset_closedBall hy))
      rw [this, show N b = M b from piecewise_eq_of_mem _ _ _ (hLK hb)]
      exact hsub b s hs0 (hbK.trans hδΩ)
    have upper : (∫ b, N b * Real.circleAverage E b s) - ∫ b, N b * E b
        ≤ s ^ 2 / 4 * (∫ b, N b * Δ E b) + C * s ^ 3 * ∫ b, ‖N b‖ := by
      rw [← integral_sub hav_i hNE, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hNΔi.const_mul _) (hNi.norm.const_mul _)]
      refine integral_mono (hav_i.sub hNE) ((hNΔi.const_mul _).add (hNi.norm.const_mul _))
        fun b ↦ ?_
      have h1 := hC b s hs0.le
      have h2 : N b * (Real.circleAverage E b s - E b - s ^ 2 / 4 * Δ E b)
          ≤ ‖N b‖ * (C * s ^ 3) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, ← Real.norm_eq_abs (N b)]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      linarith
    rw [hNΔ] at upper
    have h3 : 0 ≤ s ^ 2 / 4 * ((∫ b, M b * Δ E b) + 4 * C * (∫ b, ‖N b‖) * s) := by
      have : s ^ 2 / 4 * ((∫ b, M b * Δ E b) + 4 * C * (∫ b, ‖N b‖) * s)
          = s ^ 2 / 4 * (∫ b, M b * Δ E b) + C * s ^ 3 * ∫ b, ‖N b‖ := by ring
      linarith
    exact nonneg_of_mul_nonneg_right h3 (by positivity)
  have hlim : Tendsto (fun s ↦ (∫ b, M b * Δ E b) + 4 * C * (∫ b, ‖N b‖) * s) (𝓝[>] 0)
      (𝓝 ((∫ b, M b * Δ E b) + 4 * C * (∫ b, ‖N b‖) * 0)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs using key s hs

/-- The truncation at `-N` of `f + (1 + δ) log ‖ζ - a‖` is subharmonic, if `f` has the submean
property away from `a` and `f + log ‖ζ - a‖` is bounded above near `a`. -/
private theorem isSubharmonicOn_max_add_log {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ} {f : ℂ → ℝ}
    (hf : ContinuousOn f (Ω \ {a}))
    (hsm : ∀ ζ : ℂ, ∀ r : ℝ, 0 < r → closedBall ζ r ⊆ Ω \ {a} → f ζ ≤ Real.circleAverage f ζ r)
    {C : ℝ} (hC : ∀ᶠ ζ in 𝓝[≠] a, f ζ + Real.log ‖ζ - a‖ ≤ C) {δ : ℝ} (hδ : 0 < δ) (N : ℝ) :
    IsSubharmonicOn
      (fun ζ ↦ if ζ = a then -N else max (f ζ + (1 + δ) * Real.log ‖ζ - a‖) (-N)) Ω := by
  set w : ℂ → ℝ := fun ζ ↦ f ζ + (1 + δ) * Real.log ‖ζ - a‖
  set M : ℂ → ℝ := fun ζ ↦ if ζ = a then -N else max (w ζ) (-N)
  have hSo : IsOpen (Ω \ {a}) := hΩ.sdiff isClosed_singleton
  have hMge : ∀ ζ, -N ≤ M ζ := fun ζ ↦ by
    simp only [M]
    split_ifs
    exacts [le_rfl, le_max_right _ _]
  have hMa : ∀ᶠ ζ in 𝓝 a, M ζ = -N := by
    have hlog : Tendsto (fun ζ ↦ Real.log ‖ζ - a‖) (𝓝[≠] a) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a)
    have : ∀ᶠ ζ in 𝓝[≠] a, w ζ ≤ -N := by
      filter_upwards [hC, hlog.eventually (eventually_le_atBot ((-N - C) / δ))] with ζ h1 h2
      have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h3
      simp only [w]
      linarith
    filter_upwards [eventually_nhdsWithin_iff.1 this] with ζ hζ
    simp only [M]
    split_ifs with h
    · rfl
    · exact max_eq_right (hζ h)
  have hMc : ContinuousOn M Ω := fun ζ hζ ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    rcases eq_or_ne ζ a with rfl | hζa
    · exact continuousAt_const.congr (f := fun _ ↦ -N) (hMa.mono fun _ h ↦ h.symm)
    have h1 : ContinuousAt (fun ζ ↦ max (w ζ) (-N)) ζ := by
      refine Filter.Tendsto.max (ContinuousAt.add ?_ ?_) tendsto_const_nhds
      · exact hf.continuousAt (hSo.mem_nhds ⟨hζ, hζa⟩)
      · exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.log
          (norm_ne_zero_iff.2 (sub_ne_zero.2 hζa)))
    refine h1.congr ?_
    filter_upwards [eventually_ne_nhds hζa] with y hy
    exact (ite_eq_right hy).symm
  refine ⟨hMc, fun ζ hζ ↦ ?_⟩
  have hsymm : M ∘ (chartAt ℂ ζ).symm = M := rfl
  have hself : chartAt ℂ ζ ζ = ζ := rfl
  rw [hsymm, hself]
  obtain ⟨R, hR, hRt⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hζ)
  have hMi : ∀ r ∈ Ioo 0 R, CircleIntegrable M ζ r := fun r hr ↦
    (hMc.mono (sphere_subset_closedBall.trans
      ((closedBall_subset_closedBall hr.2.le).trans hRt))).circleIntegrable hr.1.le
  have hlow : ∀ r ∈ Ioo 0 R, -N ≤ Real.circleAverage M ζ r := fun r hr ↦ by
    have := Real.circleAverage_mono (c := ζ) (R := r) (circleIntegrable_const (-N) ζ r)
      (hMi r hr) fun y _ ↦ hMge y
    rwa [Real.circleAverage_const] at this
  rcases eq_or_ne ζ a with rfl | hζa
  · filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact le_trans (le_of_eq (ite_eq_left rfl)) (hlow r hr)
  have hd : 0 < dist ζ a := dist_pos.2 hζa
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR hd)] with r hr
  have hrR : r ∈ Ioo 0 R := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hball : closedBall ζ r ⊆ Ω \ {a} := fun y hy ↦
    ⟨hRt (closedBall_subset_closedBall hrR.2.le hy), fun h ↦ by
      rw [mem_singleton_iff.1 h, mem_closedBall, dist_comm] at hy
      exact (hr.2.trans_le (min_le_right _ _)).not_ge hy⟩
  have hsp : sphere ζ r ⊆ Ω \ {a} := sphere_subset_closedBall.trans hball
  have hlh : HarmonicOnNhd (fun y ↦ Real.log ‖y - a‖) (closedBall ζ |r|) := by
    rw [abs_of_pos hr.1]
    exact fun y hy ↦ (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
      (sub_ne_zero.2 (hball hy).2)
  have hi1 : CircleIntegrable f ζ r := (hf.mono hsp).circleIntegrable hr.1.le
  have hi2 : CircleIntegrable (fun y ↦ Real.log ‖y - a‖) ζ r :=
    ContinuousOn.circleIntegrable hr.1.le fun y hy ↦
      ((continuousAt_id.sub continuousAt_const).norm.log
        (norm_ne_zero_iff.2 (sub_ne_zero.2 (hsp hy).2))).continuousWithinAt
  have hi3 : CircleIntegrable ((1 + δ) • fun y ↦ Real.log ‖y - a‖) ζ r :=
    hi2.const_smul (a := 1 + δ)
  have havg : Real.circleAverage w ζ r
      = Real.circleAverage f ζ r + (1 + δ) * Real.log ‖ζ - a‖ := by
    rw [show w = f + (1 + δ) • fun y ↦ Real.log ‖y - a‖ from rfl,
      Real.circleAverage_add hi1 hi3, Real.circleAverage_smul,
      InnerProductSpace.HarmonicOnNhd.circleAverage_eq hlh, smul_eq_mul]
  rw [show M ζ = max (w ζ) (-N) from ite_eq_right hζa]
  refine max_le ?_ (hlow r hrR)
  refine le_trans (b := Real.circleAverage w ζ r) ?_ ?_
  · rw [havg]
    have := hsm ζ r hr.1 hball
    simp only [w]
    linarith
  refine Real.circleAverage_mono (hi1.add hi3) (hMi r hrR) fun y hy ↦ ?_
  rw [abs_of_pos hr.1] at hy
  rw [show M y = max (w y) (-N) from ite_eq_right (hsp hy).2]
  exact le_max_left _ _

/-! ### The Green function in a chart -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {V : Set X} {z : X} {e : OpenPartialHomeomorph X ℂ}

omit [ChartedSpace ℂ X] in
/-- In a chart, the points away from the coordinate of the pole are not the pole. -/
private theorem symm_ne_of_mem {ζ : ℂ} (hζ : ζ ∈ e.target \ {e z}) : e.symm ζ ≠ z := fun h ↦
  hζ.2 (by rw [mem_singleton_iff, ← h, e.right_inv hζ.1])

/-- A member of the family is continuous in a chart away from the pole. -/
private theorem continuousOn_member [T2Space X] (hV : IsOpen V) {v : X → ℝ}
    (hv : v ∈ perronFamily V z) : ContinuousOn (v ∘ e.symm) (e.target \ {e z}) :=
  (isSubharmonicOn_compl_of_mem hV hv).1.comp (e.continuousOn_symm.mono sdiff_subset)
    fun _ hζ ↦ symm_ne_of_mem hζ

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]

/-- The Green function read in a chart is measurable on open sets which avoid the pole. -/
private theorem measurable_indicator_green (hV : IsOpen V) (hH : HasFunction V) (hz : z ∈ V)
    {S : Set ℂ} (hSo : IsOpen S) (hSt : S ⊆ e.target)
    (hSz : ∀ ζ ∈ S, e.symm ζ ≠ z) : Measurable (S.indicator (green V z ∘ e.symm)) := by
  classical
  refine measurable_of_Ioi fun q ↦ ?_
  have h1 : IsOpen (S ∩ (green V z ∘ e.symm) ⁻¹' Ioi q) := by
    have : S ∩ (green V z ∘ e.symm) ⁻¹' Ioi q
        = ⋃ v : perronFamily V z, S ∩ (v.val ∘ e.symm) ⁻¹' Ioi q := by
      ext ζ
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_iUnion, Function.comp_apply,
        exists_and_left, and_congr_right_iff]
      exact fun hζ ↦ lt_ciSup_iff (bddAbove_perronFamily hV hH hz (hSz ζ hζ))
    rw [this]
    refine isOpen_iUnion fun v ↦ ContinuousOn.isOpen_inter_preimage ?_ hSo isOpen_Ioi
    exact (isSubharmonicOn_compl_of_mem hV v.property).1.comp (e.continuousOn_symm.mono hSt) hSz
  have h2 : (S.indicator (green V z ∘ e.symm)) ⁻¹' Ioi q
      = S ∩ (green V z ∘ e.symm) ⁻¹' Ioi q ∪ (if q < 0 then Sᶜ else ∅) := by
    ext ζ
    by_cases hζ : ζ ∈ S
    · split_ifs <;> simp [hζ]
    · split_ifs with h <;> simp [hζ, h]
  rw [h2]
  refine h1.measurableSet.union ?_
  split_ifs
  exacts [hSo.measurableSet.compl, .empty]

/-- The Green function read in a chart is measurable. -/
theorem measurable_green (hV : IsOpen V) (hH : HasFunction V) (hz : z ∈ V) :
    Measurable ((e.target \ {e z}).indicator (green V z ∘ e.symm)) :=
  measurable_indicator_green hV hH hz (e.open_target.sdiff isClosed_singleton)
    sdiff_subset fun _ ↦ symm_ne_of_mem

/-- The Green function is bounded on compact sets of a chart, up to a logarithmic singularity at
the pole. -/
private theorem exists_green_symm_le (hV : IsOpen V) (hH : HasFunction (closure V)) (hz : z ∈ V)
    (he : e ∈ charts X) {L : Set ℂ}
    (hL : IsCompact L) (hLt : L ⊆ e.target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ ∈ L, ζ ≠ e z → green V z (e.symm ζ) ≤ B + |Real.log ‖ζ - e z‖| := by
  have hHV : HasFunction V := hH.mono subset_closure
  have far : ∀ L' ⊆ L, IsCompact L' → (∀ ζ ∈ L', e.symm ζ ≠ z) →
      ∃ C : ℝ, ∀ ζ ∈ L', green V z (e.symm ζ) ≤ C := fun L' hL' hL'c hzL ↦ by
    obtain ⟨C, hC⟩ := exists_forall_le_of_isCompact hV hH hz
      (hL'c.image_of_continuousOn (e.continuousOn_symm.mono (hL'.trans hLt)))
      (fun ⟨ζ, hζ, h⟩ ↦ hzL ζ hζ h)
    exact ⟨C, fun ζ hζ ↦ ciSup_le fun v ↦ hC v.val v.property _ (mem_image_of_mem _ hζ)⟩
  by_cases hzs : z ∈ e.source
  swap
  · obtain ⟨C, hC⟩ := far L subset_rfl hL fun ζ hζ h ↦ hzs (h ▸ e.map_target (hLt hζ))
    exact ⟨max C 0, le_max_right _ _, fun ζ hζ _ ↦
      (hC ζ hζ).trans (le_add_of_le_of_nonneg (le_max_left _ _) (abs_nonneg _))⟩
  -- near the pole
  obtain ⟨r, hr, U, hb, hU, hUeq⟩ := exists_harmonicOnNhd_green_add_log hV hHV hz
  set τ := chartAt ℂ z
  have hτz : z ∈ τ.source := mem_chart_source ℂ z
  obtain ⟨C₁, hC₁⟩ := exists_eventually_log_norm_le (chartAt_mem_charts z) he hτz hzs
  have hUc : ∀ᶠ x in 𝓝 z, U (τ x) < U (τ z) + 1 := by
    have h1 : ContinuousAt (fun x ↦ U (τ x)) z :=
      ContinuousAt.comp (g := U) (hU _ (mem_ball_self hr)).1.continuousAt (τ.continuousAt hτz)
    exact h1.eventually_lt continuousAt_const (lt_add_one _)
  have hnear : ∀ᶠ x in 𝓝[≠] z, green V z x ≤ U (τ z) + 1 + C₁ - Real.log ‖e x - e z‖ := by
    filter_upwards [hC₁, nhdsWithin_le_nhds hUc, nhdsWithin_le_nhds (τ.open_source.mem_nhds hτz),
      nhdsWithin_le_nhds ((τ.continuousAt hτz).preimage_mem_nhds (ball_mem_nhds _ hr)),
      self_mem_nhdsWithin] with x hx hxU hxs hxr hxz
    have h1 := hUeq (τ x) hxr fun h ↦ hxz (τ.injOn hxs hτz h)
    rw [τ.left_inv hxs] at h1
    linarith
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
  have hez : e z ∈ e.target := e.map_source hzs
  set O := e.target ∩ e.symm ⁻¹' N
  have hOo : IsOpen O := e.isOpen_inter_preimage_symm hNo
  have hzO : e z ∈ O := ⟨hez, by rwa [mem_preimage, e.left_inv hzs]⟩
  obtain ⟨C, hC⟩ := far (L \ O) sdiff_subset (hL.diff hOo) fun ζ hζ h ↦ hζ.2 <| by
    have : e z = ζ := by rw [← h, e.right_inv (hLt hζ.1)]
    exact this ▸ hzO
  refine ⟨max (max C (U (τ z) + 1 + C₁)) 0, le_max_right _ _, fun ζ hζ hζa ↦ ?_⟩
  by_cases hζO : ζ ∈ O
  · have h1 := hN _ hζO.2 (symm_ne_of_mem ⟨hLt hζ, hζa⟩)
    rw [e.right_inv (hLt hζ)] at h1
    have h2 := neg_le_abs (Real.log ‖ζ - e z‖)
    have h3 : U (τ z) + 1 + C₁ ≤ max (max C (U (τ z) + 1 + C₁)) 0 :=
      (le_max_right _ _).trans (le_max_left _ _)
    linarith
  · exact (hC ζ ⟨hζ, hζO⟩).trans (le_add_of_le_of_nonneg
      ((le_max_left _ _).trans (le_max_left _ _)) (abs_nonneg _))

/-- The function `log ‖ζ - a‖` is integrable on compact sets. -/
private theorem integrableOn_abs_log (a : ℂ) {L : Set ℂ} (hL : IsCompact L) :
    IntegrableOn (fun ζ ↦ |Real.log ‖ζ - a‖|) L := by
  have h : IntegrableOn (fun ζ ↦ Real.log ‖a - ζ‖) L :=
    (locallyIntegrable_log_norm_sub a).integrableOn_isCompact hL
  refine Integrable.congr h.abs (.of_forall fun ζ ↦ ?_)
  simp only [norm_sub_rev a ζ]

/-- The Green function is locally integrable in every chart. -/
theorem locallyIntegrableOn_green (hV : IsOpen V) (hH : HasFunction (closure V)) (hz : z ∈ V)
    (he : e ∈ charts X) :
    LocallyIntegrableOn (green V z ∘ e.symm) e.target := by
  have hHV : HasFunction V := hH.mono subset_closure
  refine (locallyIntegrableOn_iff e.open_target.isLocallyClosed).2 fun L hLt hL ↦ ?_
  obtain ⟨B, -, hB⟩ := exists_green_symm_le hV hH hz he hL hLt
  have hae : ∀ᵐ ζ ∂volume.restrict L,
      (e.target \ {e z}).indicator (green V z ∘ e.symm) ζ = (green V z ∘ e.symm) ζ ∧
      ‖(green V z ∘ e.symm) ζ‖ ≤ B + |Real.log ‖ζ - e z‖| := by
    filter_upwards [ae_restrict_mem hL.measurableSet, ae_restrict_of_ae (volume.ae_ne (e z))]
      with ζ hζ hζa
    refine ⟨indicator_of_mem (show ζ ∈ e.target \ {e z} from ⟨hLt hζ, hζa⟩) _, ?_⟩
    rw [Function.comp_apply, Real.norm_of_nonneg (green_nonneg hV hHV hz _)]
    exact hB ζ hζ hζa
  refine Integrable.mono' ((integrableOn_const (C := B) hL.measure_lt_top.ne).add
    (integrableOn_abs_log (e z) hL)) ?_ (hae.mono fun _ h ↦ h.2)
  exact (measurable_green hV hHV hz).aestronglyMeasurable.congr (hae.mono fun _ h ↦ h.1)

/-- The submean inequality for the Green function on discs which do not contain the pole, also
across the boundary of the open set. -/
theorem green_le_circleAverage (hV : IsOpen V) (hH : HasFunction (closure V)) (hz : z ∈ V)
    (he : e ∈ charts X) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hb : closedBall c r ⊆ e.target) (hz' : z ∉ e.symm '' closedBall c r) :
    green V z (e.symm c) ≤ Real.circleAverage (green V z ∘ e.symm) c r := by
  have hHV : HasFunction V := hH.mono subset_closure
  obtain ⟨C, hC⟩ := exists_forall_le_of_isCompact hV hH hz (isCompact_chart_closedBall hb) hz'
  set S := e.target ∩ e.symm ⁻¹' {z}ᶜ
  have hSo : IsOpen S := e.isOpen_inter_preimage_symm isOpen_compl_singleton
  have hbz : closedBall c r ⊆ S := fun ζ hζ ↦ ⟨hb hζ, fun h ↦ hz' ⟨ζ, hζ, h⟩⟩
  have hmem : ∀ θ, circleMap c r θ ∈ sphere c r := circleMap_mem_sphere c hr.le
  -- the Green function is integrable on the circle
  have hg : CircleIntegrable (green V z ∘ e.symm) c r := by
    have hm : Measurable fun θ ↦ S.indicator (green V z ∘ e.symm) (circleMap c r θ) :=
      (measurable_indicator_green hV hHV hz hSo inter_subset_left fun _ h ↦ h.2).comp
        (continuous_circleMap c r).measurable
    have he' : (fun θ ↦ S.indicator (green V z ∘ e.symm) (circleMap c r θ))
        = fun θ ↦ green V z (e.symm (circleMap c r θ)) := funext fun θ ↦
      indicator_of_mem (hbz (sphere_subset_closedBall (hmem θ))) _
    rw [he'] at hm
    refine intervalIntegrable_iff.2 (Measure.integrableOn_of_bounded (M := C)
      measure_Ioc_lt_top.ne hm.aestronglyMeasurable (.of_forall fun θ ↦ ?_))
    have hθ := sphere_subset_closedBall (hmem θ)
    rw [Function.comp_apply, Real.norm_of_nonneg (green_nonneg hV hHV hz _)]
    exact ciSup_le fun v ↦ hC v.val v.property _ (mem_image_of_mem _ hθ)
  refine ciSup_le fun v ↦ ?_
  have hsub := isSubharmonicOn_compl_of_mem hV v.property
  refine (hsub.le_circleAverage he hr fun ζ hζ ↦ ⟨hb hζ, (hbz hζ).2⟩).trans ?_
  refine Real.circleAverage_mono (circleIntegrable_chart hsub.1 hr.le
    fun ζ hζ ↦ ⟨hb hζ, (hbz hζ).2⟩) hg fun ζ hζ ↦ ?_
  rw [abs_of_pos hr] at hζ
  exact le_ciSup (bddAbove_perronFamily hV hHV hz (hbz (sphere_subset_closedBall hζ)).2) v

/-! ### The weak equation -/

variable {E : ℂ → ℝ}

/-- The Laplacian of a smooth function vanishes outside the support. -/
private theorem laplacian_eq_zero_of_notMem {E : ℂ → ℝ} {ζ : ℂ} (hζ : ζ ∉ tsupport E) :
    Δ E ζ = 0 := by
  have : E =ᶠ[𝓝 ζ] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 hζ
  rw [(laplacian_congr_nhds this).self_of_nhds]
  simp

/-- The dominating functions are integrable. -/
private theorem integrable_log_bound (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hc : HasCompactSupport E)
    (a : ℂ) (B k : ℝ) :
    Integrable fun ζ ↦ (B + k * |Real.log ‖ζ - a‖|) * |Δ E ζ| := by
  have hL : IsCompact (tsupport E) := hc
  have hΔc : Continuous (Δ E) := (hE.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  have h1 : IntegrableOn (fun ζ ↦ B + k * |Real.log ‖ζ - a‖|) (tsupport E) :=
    (integrableOn_const (C := B) hL.measure_lt_top.ne).add
      ((integrableOn_abs_log a hL).const_mul k)
  refine (integrableOn_iff_integrable_of_support_subset fun ζ hζ ↦ ?_).1
    (h1.mul_continuousOn hΔc.abs.continuousOn hL)
  by_contra h
  exact hζ (by simp only [laplacian_eq_zero_of_notMem h, abs_zero, mul_zero])

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
/-- A function which is measurable away from the pole and at most `B + |log|` there may be
integrated against the Laplacian of a test function. -/
private theorem integrable_mul_laplacian (hE : ContDiff ℝ (⊤ : ℕ∞) E)
    (hs : tsupport E ⊆ e.target) {u : X → ℝ}
    (hm : Measurable ((e.target \ {e z}).indicator (u ∘ e.symm))) (h0 : ∀ x, 0 ≤ u x) {B : ℝ}
    (hB : ∀ ζ ∈ tsupport E, ζ ≠ e z → u (e.symm ζ) ≤ B + |Real.log ‖ζ - e z‖|) :
    AEStronglyMeasurable (fun ζ ↦ u (e.symm ζ) * Δ E ζ) volume ∧
      ∀ᵐ ζ, ‖u (e.symm ζ) * Δ E ζ‖ ≤ (B + 1 * |Real.log ‖ζ - e z‖|) * |Δ E ζ| := by
  have hΔc : Continuous (Δ E) := (hE.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  constructor
  · refine (hm.mul hΔc.measurable).aestronglyMeasurable.congr ?_
    filter_upwards [volume.ae_ne (e z)] with ζ hζ
    by_cases h : ζ ∈ tsupport E
    · rw [Pi.mul_apply, indicator_of_mem (show ζ ∈ e.target \ {e z} from ⟨hs h, hζ⟩),
        Function.comp_apply]
    · simp only [Pi.mul_apply, laplacian_eq_zero_of_notMem h, mul_zero]
  · filter_upwards [volume.ae_ne (e z)] with ζ hζ
    by_cases h : ζ ∈ tsupport E
    · rw [norm_mul, Real.norm_of_nonneg (h0 _), one_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB ζ h hζ) (abs_nonneg _)
    · simp only [laplacian_eq_zero_of_notMem h, mul_zero, norm_zero, abs_zero, le_refl]

/-- The integrals of the truncated and perturbed functions against the Laplacian of a test
function converge to that of `u + log ‖ζ - a‖`. -/
private theorem tendsto_integral_truncation_mul_laplacian (hE : ContDiff ℝ (⊤ : ℕ∞) E)
    (hc : HasCompactSupport E) {T : Set ℂ} (hT : IsOpen T) (hs : tsupport E ⊆ T) {u : ℂ → ℝ}
    (hu0 : ∀ ζ, 0 ≤ u ζ) {a : ℂ} {B : ℝ}
    (hB : ∀ ζ ∈ tsupport E, ζ ≠ a → u ζ ≤ B + |Real.log ‖ζ - a‖|)
    (hMc : ∀ n : ℕ, ContinuousOn (fun ζ ↦ if ζ = a then -(n : ℝ)
      else max (u ζ + (1 + 1 / ((n : ℝ) + 1)) * Real.log ‖ζ - a‖) (-(n : ℝ))) T) :
    Tendsto (fun n : ℕ ↦ ∫ ζ, (if ζ = a then -(n : ℝ)
        else max (u ζ + (1 + 1 / ((n : ℝ) + 1)) * Real.log ‖ζ - a‖) (-(n : ℝ))) * Δ E ζ)
      atTop (𝓝 (∫ ζ, (u ζ + Real.log ‖ζ - a‖) * Δ E ζ)) := by
  classical
  set δ : ℕ → ℝ := fun n ↦ 1 / (n + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n ↦ Nat.one_div_pos_of_nat
  have hδ1 : ∀ n, δ n ≤ 1 := fun n ↦ by
    rw [hδ]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  set w : ℕ → ℂ → ℝ := fun n ζ ↦ u ζ + (1 + δ n) * Real.log ‖ζ - a‖
  set M : ℕ → ℂ → ℝ := fun n ζ ↦ if ζ = a then -(n : ℝ) else max (w n ζ) (-(n : ℝ))
  have hpert : ∀ n ζ, |(1 + δ n) * Real.log ‖ζ - a‖| ≤ 2 * |Real.log ‖ζ - a‖| := fun n ζ ↦ by
    rw [abs_mul, abs_of_pos (by linarith [hδ0 n])]
    exact mul_le_mul_of_nonneg_right (by linarith [hδ1 n]) (abs_nonneg _)
  have hΔc : Continuous (Δ E) := (hE.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  refine tendsto_integral_of_dominated_convergence
    (fun ζ ↦ (B + 3 * |Real.log ‖ζ - a‖|) * |Δ E ζ|) (fun n ↦ ?_)
    (integrable_log_bound hE hc a B 3) (fun n ↦ ?_) ?_
  · have h1 : Measurable (T.piecewise (M n) 0) :=
      (hMc n).measurable_piecewise continuousOn_const hT.measurableSet
    refine (h1.mul hΔc.measurable).aestronglyMeasurable.congr (.of_forall fun ζ ↦ ?_)
    by_cases h : ζ ∈ tsupport E
    · rw [Pi.mul_apply, piecewise_eq_of_mem _ _ _ (hs h)]
    · simp only [Pi.mul_apply, laplacian_eq_zero_of_notMem h, mul_zero]
  · filter_upwards [volume.ae_ne a] with ζ hζa
    by_cases h : ζ ∈ tsupport E
    swap
    · simp only [laplacian_eq_zero_of_notMem h, mul_zero, norm_zero, abs_zero, le_refl]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [ite_eq_right hζa]
    have h1 := hB ζ h hζa
    have h2 := hu0 ζ
    obtain ⟨h4, h5⟩ := abs_le.1 (hpert n ζ)
    have : 0 ≤ |Real.log ‖ζ - a‖| := abs_nonneg _
    rw [abs_le]
    refine ⟨le_trans ?_ (le_max_left _ _), max_le ?_ ?_⟩
    · linarith
    · linarith
    · linarith [Nat.cast_nonneg (α := ℝ) n]
  · filter_upwards [volume.ae_ne a] with ζ hζa
    have h1 : Tendsto (fun n ↦ w n ζ) atTop (𝓝 (u ζ + (1 + 0) * Real.log ‖ζ - a‖)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.add
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _)
    rw [add_zero, one_mul] at h1
    refine Tendsto.mul_const _ (h1.congr' ?_)
    have h2 : ∀ᶠ n : ℕ in atTop, -(n : ℝ) ≤ -(2 * |Real.log ‖ζ - a‖|) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (2 * |Real.log ‖ζ - a‖|))] with n hn
      linarith
    filter_upwards [h2] with n hn
    rw [ite_eq_right hζa, max_eq_left]
    refine hn.trans ?_
    linarith [(abs_le.1 (hpert n ζ)).1, hu0 ζ]

/-- The weak inequality for a nonnegative member of the family. -/
private theorem neg_integral_member_le (hV : IsOpen V) (he : e ∈ charts X)
    (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hc : HasCompactSupport E) (hs : tsupport E ⊆ e.target)
    (h0 : ∀ ζ, 0 ≤ E ζ) {v : X → ℝ} (hv : v ∈ perronFamily V z) (hv0 : ∀ x, 0 ≤ v x) {B : ℝ}
    (hB : ∀ ζ ∈ tsupport E, ζ ≠ e z → v (e.symm ζ) ≤ B + |Real.log ‖ζ - e z‖|)
    [Decidable (z ∈ e.source)] :
    -∫ ζ, v (e.symm ζ) * Δ E ζ ≤ 2 * π * (if z ∈ e.source then E (e z) else 0) := by
  classical
  have hsub := isSubharmonicOn_compl_of_mem hV hv
  split_ifs with hzs
  swap
  · have hz' : ∀ ζ ∈ e.target, e.symm ζ ≠ z := fun ζ hζ h ↦ hzs (h ▸ e.map_target hζ)
    have := integral_mul_laplacian_nonneg_of_submean e.open_target (M := v ∘ e.symm)
      (hsub.1.comp e.continuousOn_symm hz')
      (fun b s hs0 hbs ↦ hsub.le_circleAverage he hs0 fun ζ hζ ↦ ⟨hbs hζ, hz' ζ (hbs hζ)⟩)
      hE hc hs h0
    simp only [Function.comp_apply] at this
    linarith
  set a := e z with ha
  have hat : a ∈ e.target := e.map_source hzs
  have hvc : ContinuousOn (v ∘ e.symm) (e.target \ {a}) := continuousOn_member hV hv
  have hSo : IsOpen (e.target \ {a}) := e.open_target.sdiff isClosed_singleton
  -- near the pole, `v + log` is bounded above
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ ζ in 𝓝[≠] a, v (e.symm ζ) + Real.log ‖ζ - a‖ ≤ C := by
    have hτz := mem_chart_source ℂ z
    obtain ⟨-, -, C, hC⟩ := hv
    obtain ⟨C₁, hC₁⟩ := exists_eventually_log_norm_le (chartAt_mem_charts z) he hτz hzs
    have htend : Tendsto e.symm (𝓝[≠] a) (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (e.continuousAt_symm hat).tendsto
        rw [ha, e.left_inv hzs] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds hat), self_mem_nhdsWithin]
          with ζ hζ hζa
        exact symm_ne_of_mem ⟨hζ, hζa⟩
    refine ⟨C + C₁, ?_⟩
    filter_upwards [htend.eventually (hC.and hC₁),
      nhdsWithin_le_nhds (e.open_target.mem_nhds hat)] with ζ hζ hζt
    rw [e.right_inv hζt, ← ha] at hζ
    linarith [hζ.1, hζ.2]
  -- the truncated and perturbed functions
  set δ : ℕ → ℝ := fun n ↦ 1 / (n + 1)
  have hδ0 : ∀ n, 0 < δ n := fun n ↦ Nat.one_div_pos_of_nat
  set w : ℕ → ℂ → ℝ := fun n ζ ↦ v (e.symm ζ) + (1 + δ n) * Real.log ‖ζ - a‖ 
  set M : ℕ → ℂ → ℝ := fun n ζ ↦ if ζ = a then -(n : ℝ) else max (w n ζ) (-(n : ℝ))
  have hMsub : ∀ n, IsSubharmonicOn (M n) e.target := fun n ↦
    isSubharmonicOn_max_add_log e.open_target hvc
      (fun ζ r hr hb ↦ hsub.le_circleAverage he hr fun y hy ↦
        ⟨(hb hy).1, symm_ne_of_mem (hb hy)⟩) hC (hδ0 n) n
  have hMc : ∀ n, ContinuousOn (M n) e.target := fun n ↦ (hMsub n).1
  have hweak : ∀ n, 0 ≤ ∫ ζ, M n ζ * Δ E ζ := fun n ↦
    integral_mul_laplacian_nonneg_of_submean e.open_target (hMc n)
      (fun b s hs0 hbs ↦ (hMsub n).le_circleAverage (e := OpenPartialHomeomorph.refl ℂ)
        (chartAt_mem_charts (0 : ℂ)) hs0 fun y hy ↦ ⟨mem_univ _, hbs hy⟩) hE hc hs h0
  have hΔc : Continuous (Δ E) := (hE.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  set F : ℂ → ℝ := fun ζ ↦ (v (e.symm ζ) + Real.log ‖ζ - a‖) * Δ E ζ
  have hlim : Tendsto (fun n ↦ ∫ ζ, M n ζ * Δ E ζ) atTop (𝓝 (∫ ζ, F ζ)) :=
    tendsto_integral_truncation_mul_laplacian hE hc e.open_target hs
      (u := v ∘ e.symm) (fun ζ ↦ hv0 _) hB hMc
  have hF0 : 0 ≤ ∫ ζ, F ζ := ge_of_tendsto' hlim hweak
  have hlog : ∫ ζ, Real.log ‖ζ - a‖ * Δ E ζ = 2 * π * E a :=
    integral_log_norm_sub_mul_laplacian (hE.of_le (WithTop.coe_le_coe.2 le_top)) hc a
  have hlogi : Integrable fun ζ ↦ Real.log ‖ζ - a‖ * Δ E ζ := by
    refine (integrable_log_bound hE hc a 0 1).mono' ?_ (.of_forall fun ζ ↦ ?_)
    · exact ((Real.measurable_log.comp (measurable_id.sub_const a).norm).mul
        hΔc.measurable).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, zero_add, one_mul]
  have hvm : Measurable ((e.target \ {a}).indicator (v ∘ e.symm)) := by
    classical
    have := hvc.measurable_piecewise (g := 0) continuousOn_const hSo.measurableSet
    rwa [piecewise_eq_indicator] at this
  have hvi : Integrable fun ζ ↦ v (e.symm ζ) * Δ E ζ := by
    have h := integrable_mul_laplacian (z := z) hE hs hvm hv0 hB
    exact (integrable_log_bound hE hc (e z) B 1).mono' h.1 h.2
  have : ∫ ζ, F ζ = (∫ ζ, v (e.symm ζ) * Δ E ζ) + 2 * π * E a := by
    rw [← hlog, ← integral_add hvi hlogi]
    exact integral_congr_ae (.of_forall fun ζ ↦ add_mul _ _ _)
  linarith

open Classical in
/-- **The weak equation**: `Δg ≥ -2πδ_z` in every chart, in the sense of distributions. -/
theorem green_weak (hV : IsOpen V) (hH : HasFunction (closure V))
    (hz : z ∈ V) (he : e ∈ charts X) (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hcs : HasCompactSupport E)
    (hs : tsupport E ⊆ e.target) (h0 : ∀ ζ, 0 ≤ E ζ) :
    -∫ ζ, green V z (e.symm ζ) * Δ E ζ
      ≤ 2 * Real.pi * (if z ∈ e.source then E (e z) else 0) := by
  have hHV : HasFunction V := hH.mono subset_closure
  set S := e.target \ {e z}
  have hSo : IsOpen S := e.open_target.sdiff isClosed_singleton
  obtain ⟨B, -, hB⟩ := exists_green_symm_le hV hH hz he hcs hs
  -- countably many members have the same supremum in the chart
  set U : ℚ → perronFamily V z → Set ℂ := fun q v ↦ S ∩ (v.val ∘ e.symm) ⁻¹' Ioi (q : ℝ)
  have hUo : ∀ q v, IsOpen (U q v) := fun q v ↦
    (continuousOn_member hV v.property).isOpen_inter_preimage hSo isOpen_Ioi
  choose T hTc hT using fun q ↦ TopologicalSpace.isOpen_iUnion_countable (U q) (hUo q)
  set T' : Set (perronFamily V z) := insert ⟨_, zero_mem_perronFamily V z⟩ (⋃ q, T q)
  obtain ⟨p, hp⟩ := ((countable_iUnion hTc).insert _ : T'.Countable).exists_eq_range
    (insert_nonempty _ _)
  let q : ℕ → X → ℝ := fun n ↦ Nat.rec (fun x ↦ max 0 ((p 0).val x))
    (fun m f x ↦ max (f x) ((p (m + 1)).val x)) n
  have hq : ∀ n, q n ∈ perronFamily V z := fun n ↦ by
    induction n with
    | zero => exact max_mem_perronFamily hV (zero_mem_perronFamily V z) (p 0).property
    | succ m ih => exact max_mem_perronFamily hV ih (p (m + 1)).property
  have hmono : ∀ x, Monotone fun n ↦ q n x := fun x ↦
    monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  have hq0 : ∀ n x, 0 ≤ q n x := fun n x ↦
    (le_max_left (0 : ℝ) _).trans (hmono x (Nat.zero_le n))
  have hpq : ∀ n x, (p n).val x ≤ q n x := fun n x ↦ by
    cases n with
    | zero => exact le_max_right _ _
    | succ m => exact le_max_right _ _
  have hqg : ∀ n x, x ≠ z → q n x ≤ green V z x := fun n x hx ↦
    le_green hV hHV hz hx (hq n)
  have hqB : ∀ n, ∀ ζ ∈ tsupport E, ζ ≠ e z →
      q n (e.symm ζ) ≤ B + |Real.log ‖ζ - e z‖| := fun n ζ hζ hζa ↦
    (hqg n _ (symm_ne_of_mem ⟨hs hζ, hζa⟩)).trans (hB ζ hζ hζa)
  have hqm : ∀ n, Measurable (S.indicator (q n ∘ e.symm)) := fun n ↦ by
    classical
    have := (continuousOn_member (e := e) hV (hq n)).measurable_piecewise (g := 0)
      continuousOn_const hSo.measurableSet
    rwa [piecewise_eq_indicator] at this
  have hint := fun n ↦ integrable_mul_laplacian (z := z) hE hs (hqm n) (hq0 n) (hqB n)
  have hpt : ∀ ζ ∈ S, Tendsto (fun n ↦ q n (e.symm ζ)) atTop (𝓝 (green V z (e.symm ζ))) := by
    intro ζ hζ
    have hζz := symm_ne_of_mem hζ
    have hbdd : BddAbove (range fun n ↦ q n (e.symm ζ)) :=
      ⟨_, forall_mem_range.2 fun n ↦ hqg n _ hζz⟩
    have hsup : ⨆ n, q n (e.symm ζ) = green V z (e.symm ζ) := by
      refine le_antisymm (ciSup_le fun n ↦ hqg n _ hζz) (le_of_forall_lt fun y hy ↦ ?_)
      obtain ⟨t, hyt, htg⟩ := exists_rat_btwn hy
      obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup htg
      have hmem : ζ ∈ ⋃ v ∈ T t, U t v := by
        rw [hT t]
        exact mem_iUnion.2 ⟨v, hζ, hv⟩
      obtain ⟨v', hv'T, hv'⟩ := mem_iUnion₂.1 hmem
      obtain ⟨n, hn⟩ : v' ∈ range p :=
        hp ▸ mem_insert_of_mem _ (mem_iUnion.2 ⟨t, hv'T⟩)
      refine hyt.trans (lt_of_lt_of_le ?_ (le_ciSup hbdd n))
      exact (show (t : ℝ) < v'.val (e.symm ζ) from hv'.2).trans_le (hn ▸ hpq n _)
    exact hsup ▸ tendsto_atTop_ciSup (hmono _) hbdd
  have hlim : Tendsto (fun n ↦ -∫ ζ, q n (e.symm ζ) * Δ E ζ) atTop
      (𝓝 (-∫ ζ, green V z (e.symm ζ) * Δ E ζ)) := by
    refine (tendsto_integral_of_dominated_convergence
      (fun ζ ↦ (B + 1 * |Real.log ‖ζ - e z‖|) * |Δ E ζ|) (fun n ↦ (hint n).1)
      (integrable_log_bound hE hcs (e z) B 1) (fun n ↦ (hint n).2) ?_).neg
    filter_upwards [volume.ae_ne (e z)] with ζ hζ
    by_cases h : ζ ∈ tsupport E
    · exact (hpt ζ ⟨hs h, hζ⟩).mul_const _
    · simp only [laplacian_eq_zero_of_notMem h, mul_zero, tendsto_const_nhds_iff]
  exact le_of_tendsto' hlim fun n ↦
    neg_integral_member_le hV he hE hcs hs h0 (hq n) (hq0 n) (hqB n)

open Classical in
/-- **The weak equation** inside the open set: `Δg = -2πδ_z`. -/
theorem green_weak_eq (hV : IsOpen V) (hH : HasFunction (closure V))
    (hz : z ∈ V) (he : e ∈ charts X) (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hcs : HasCompactSupport E)
    (hs : tsupport E ⊆ e.target ∩ e.symm ⁻¹' V) :
    -∫ ζ, green V z (e.symm ζ) * Δ E ζ
      = 2 * Real.pi * (if z ∈ e.source then E (e z) else 0) := by
  have hHV : HasFunction V := hH.mono subset_closure
  set O := e.target ∩ e.symm ⁻¹' V
  have hOo : IsOpen O := e.isOpen_inter_preimage_symm hV
  have hg := isHarmonicOn_green hV hHV hz
  have hE2 : ContDiff ℝ 2 E := hE.of_le (WithTop.coe_le_coe.2 le_top)
  have harm : ∀ u : ℂ → ℝ, HarmonicOnNhd u O → ∫ ζ, u ζ * Δ E ζ = 0 := fun u hu ↦ by
    have := integral_laplacian_smul_eq_zero_of_harmonicOnNhd (μ := volume) hOo hu hE2 hcs hs
    simpa only [smul_eq_mul, mul_comm] using this
  have hgO : ∀ ζ ∈ O, e.symm ζ ≠ z → HarmonicAt (green V z ∘ e.symm) ζ := fun ζ hζ h ↦
    hg e he ζ ⟨hζ.1, hζ.2, h⟩
  split_ifs with hzs
  swap
  · rw [mul_zero, neg_eq_zero]
    exact harm _ fun ζ hζ ↦ hgO ζ hζ fun h ↦ hzs (h ▸ e.map_target hζ.1)
  set a := e z with ha
  have haO : a ∈ O := ⟨e.map_source hzs, by rwa [mem_preimage, ha, e.left_inv hzs]⟩
  set u : ℂ → ℝ := fun ζ ↦ green V z (e.symm ζ) + Real.log ‖ζ - a‖ with hu
  have huh : HarmonicOnNhd u (O \ {a}) := fun ζ hζ ↦
    (hgO ζ hζ.1 (symm_ne_of_mem ⟨hζ.1.1, hζ.2⟩)).add
      ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.2 hζ.2))
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] a) fun ζ ↦ |u ζ| := by
    obtain ⟨r, hr, U, -, hU, hUeq⟩ := exists_harmonicOnNhd_green_add_log hV hHV hz
    set τ := chartAt ℂ z
    have hτz : z ∈ τ.source := mem_chart_source ℂ z
    obtain ⟨C₁, hC₁⟩ := exists_eventually_log_norm_le (chartAt_mem_charts z) he hτz hzs
    obtain ⟨C₂, hC₂⟩ := exists_eventually_log_norm_le he (chartAt_mem_charts z) hzs hτz
    have hUc : ∀ᶠ x in 𝓝 z, |U (τ x)| < |U (τ z)| + 1 := by
      have h1 : ContinuousAt (fun x ↦ |U (τ x)|) z :=
        (ContinuousAt.comp (g := U) (hU _ (mem_ball_self hr)).1.continuousAt
          (τ.continuousAt hτz)).abs
      exact h1.eventually_lt continuousAt_const (lt_add_one _)
    have hnear : ∀ᶠ x in 𝓝[≠] z, |green V z x + Real.log ‖e x - a‖|
        ≤ |U (τ z)| + 1 + |C₁| + |C₂| := by
      filter_upwards [hC₁, hC₂, nhdsWithin_le_nhds hUc,
        nhdsWithin_le_nhds (τ.open_source.mem_nhds hτz),
        nhdsWithin_le_nhds ((τ.continuousAt hτz).preimage_mem_nhds (ball_mem_nhds _ hr)),
        self_mem_nhdsWithin] with x h1 h2 hxU hxs hxr hxz
      have h3 := hUeq (τ x) hxr fun h ↦ hxz (τ.injOn hxs hτz h)
      rw [τ.left_inv hxs] at h3
      rw [← ha] at h1 h2
      rw [abs_le]
      obtain ⟨h4, h5⟩ := abs_lt.1 hxU
      constructor <;> linarith [le_abs_self C₁, le_abs_self C₂, abs_nonneg C₁, abs_nonneg C₂]
    have htend : Tendsto e.symm (𝓝[≠] a) (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (e.continuousAt_symm haO.1).tendsto
        rw [ha, e.left_inv hzs] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds haO.1), self_mem_nhdsWithin]
          with ζ hζ hζa
        exact symm_ne_of_mem ⟨hζ, hζa⟩
    refine isBoundedUnder_of_eventually_le (a := |U (τ z)| + 1 + |C₁| + |C₂|) ?_
    filter_upwards [htend.eventually hnear,
      nhdsWithin_le_nhds (e.open_target.mem_nhds haO.1)] with ζ hζ hζt
    rwa [e.right_inv hζt] at hζ
  have hext := harmonicOnNhd_update_limUnder_of_isBoundedUnder (by simp) (hOo.mem_nhds haO) huh
    hbd
  set u' := Function.update u a (limUnder (𝓝[≠] a) u) with hu'
  have hu'i : Integrable fun ζ ↦ u' ζ * Δ E ζ := by
    have hΔc : Continuous (Δ E) := hE2.continuous_laplacian
    refine Continuous.integrable_of_hasCompactSupport ?_
      (HasCompactSupport.intro hcs fun ζ hζ ↦ by
        rw [laplacian_eq_zero_of_notMem hζ, mul_zero])
    refine ContinuousOn.continuous_of_tsupport_subset (s := O)
      (hext.contDiffOn.continuousOn.mul hΔc.continuousOn) hOo ?_
    refine (closure_minimal (fun ζ hζ ↦ ?_) (isClosed_tsupport E)).trans hs
    by_contra h
    exact hζ (by simp only [laplacian_eq_zero_of_notMem h, mul_zero])
  have hlogi : Integrable fun ζ ↦ Real.log ‖ζ - a‖ * Δ E ζ := by
    refine (integrable_log_bound hE hcs a 0 1).mono' ?_ (.of_forall fun ζ ↦ ?_)
    · exact ((Real.measurable_log.comp (measurable_id.sub_const a).norm).mul
        hE2.continuous_laplacian.measurable).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, zero_add, one_mul]
  have heq : ∫ ζ, green V z (e.symm ζ) * Δ E ζ
      = (∫ ζ, u' ζ * Δ E ζ) - ∫ ζ, Real.log ‖ζ - a‖ * Δ E ζ := by
    rw [← integral_sub hu'i hlogi]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne a] with ζ hζ
    rw [hu', Function.update_of_ne hζ, ← sub_mul, hu]
    simp only [add_sub_cancel_right]
  rw [heq, harm _ hext, integral_log_norm_sub_mul_laplacian hE2 hcs a]
  ring

end FRS
