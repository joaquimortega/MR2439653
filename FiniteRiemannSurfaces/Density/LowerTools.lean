/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.GreenTools

/-!
# The lower bound of the mass of the Green function (blueprint M14, lemma B1)

The three cases of the position of the pole: deep in an end, in an end at a small depth, and in the
core.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex TauCeti
open scoped Manifold ENNReal NNReal ComplexConjugate Laplacian Gradient
open AnalysisToolkit

namespace FRS.Density

open Disc

/-! ### Elementary facts -/

/-- A smooth convex function which vanishes on `(-∞, 1]` and has slope at most `1`. -/
noncomputable def theta (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, Real.smoothTransition (u - 1)

/-- The integrand of `theta`. -/
private theorem contDiff_step : ContDiff ℝ (⊤ : ℕ∞) fun u ↦ Real.smoothTransition (u - 1) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- `theta` is smooth. -/
theorem contDiff_theta : ContDiff ℝ (⊤ : ℕ∞) theta := contDiff_primitive contDiff_step

/-- The derivative of `theta`. -/
theorem deriv_theta : deriv theta = fun u ↦ Real.smoothTransition (u - 1) :=
  funext fun x ↦ (hasDerivAt_primitive contDiff_step.continuous x).deriv

/-- `theta` vanishes on `(-∞, 1]`. -/
theorem theta_of_le {x : ℝ} (hx : x ≤ 1) : theta x = 0 := by
  refine intervalIntegral.integral_zero_ae (ae_of_all _ fun u hu ↦ ?_)
  refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
  exact (mem_uIoc.1 hu).elim (fun h ↦ h.2.trans hx) fun h ↦ h.2.trans zero_le_one

/-- `theta x` is at least `x - 2`. -/
theorem sub_two_le_theta (x : ℝ) : x - 2 ≤ theta x := by
  have hc := contDiff_step.continuous
  have h0 : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ u in a..b, Real.smoothTransition (u - 1) := fun a b h ↦
    intervalIntegral.integral_nonneg h fun _ _ ↦ Real.smoothTransition.nonneg _
  have hnn : 0 ≤ theta x := by
    rcases le_total x 1 with h | h
    · rw [theta_of_le h]
    · exact h0 0 x (zero_le_one.trans h)
  rcases le_total x 2 with h | h
  · linarith
  have h1 : theta x = theta 2 + ∫ u in (2 : ℝ)..x, Real.smoothTransition (u - 1) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have h2 : ∫ u in (2 : ℝ)..x, Real.smoothTransition (u - 1) = x - 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun u hu ↦ ?_]
    · simp
    rw [uIcc_of_le h] at hu
    exact Real.smoothTransition.one_of_one_le (by linarith [hu.1])
  have h3 : 0 ≤ theta 2 := h0 0 2 zero_le_two
  linarith

/-- The Laplacian of `c - f`. -/
theorem laplacian_const_sub {f : ℂ → ℝ} {z : ℂ} (c : ℝ) (hf : ContDiffAt ℝ 2 f z) :
    Δ (fun w ↦ c - f w) z = -Δ f z := by
  have h : (fun w ↦ c - f w) = (fun _ ↦ c) + (-1 : ℝ) • f := by
    funext w
    simp [sub_eq_add_neg]
  have h' : ContDiffAt ℝ 2 ((-1 : ℝ) • f) z := hf.const_smul (-1 : ℝ)
  rw [h, contDiffAt_const.laplacian_add h', InnerProductSpace.laplacian_const,
    InnerProductSpace.laplacian_smul _ hf]
  simp

/-- The integral of a function is at most the lower integral of its positive part. -/
theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h1 : ∫ x, f x ∂μ ≤ ∫ x, max (f x) 0 ∂μ :=
    integral_mono hf hf.pos_part fun x ↦ le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun x ↦ le_max_right _ _)]
  exact lintegral_congr fun x ↦ by simp

/-- `1 - tanh x` decays exponentially. -/
theorem one_sub_tanh_le (x : ℝ) : 1 - Real.tanh x ≤ 2 * Real.exp (-(2 * x)) := by
  have h : Real.exp (-(2 * x)) = Real.exp (-x) * (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg x, ← Real.exp_add]
    ring_nf
  have h1 := Real.exp_pos x
  have h2 := Real.exp_pos (-x)
  have h3 : 1 - Real.tanh x = 2 * Real.exp (-x) / (Real.exp x + Real.exp (-x)) := by
    rw [Real.tanh_eq]
    field_simp
    ring
  rw [h3, h, ← mul_assoc, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) h1 (by linarith)

/-- `-log (1 - tanh² x)` is at least `2 (x - log 2)`. -/
theorem le_neg_log_one_sub_tanh_sq (x : ℝ) :
    2 * x - 2 * Real.log 2 ≤ -Real.log (1 - Real.tanh x ^ 2) := by
  have := Real.cosh_pos x
  have h : 1 - Real.tanh x ^ 2 = (Real.cosh x ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    rw [Real.cosh_sq_sub_sinh_sq]
  rw [h, Real.log_inv, neg_neg, Real.log_pow]
  have h1 : Real.exp x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_div (Real.exp_pos x).ne' two_ne_zero, Real.log_exp] at h2
  push_cast
  linarith

/-- `artanh a < x` is `a < tanh x`. -/
theorem artanh_lt_iff {a x : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Real.artanh a < x ↔ a < Real.tanh x := by
  conv_lhs => rw [← Real.artanh_tanh x]
  exact Real.artanh_lt_artanh_iff ha ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- The distance of the disc is less than `x` when the pseudo-hyperbolic distance is less than
`tanh (x / 2)`. -/
theorem dd_lt_iff {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) (x : ℝ) :
    dd a ζ < x ↔ pseudoHyperbolicExpr ζ a < Real.tanh (x / 2) := by
  have h0 : 0 ≤ pseudoHyperbolicExpr ζ a := pseudoHyperbolicExpr_nonneg _ _
  have h1 : pseudoHyperbolicExpr ζ a < 1 := pseudoHyperbolicExpr_lt_one_of_norm_lt_one hζ ha
  rw [dd, TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_def,
    ← artanh_lt_iff ⟨by linarith, h1⟩]
  constructor <;> intro h <;> linarith

/-- The distance from the origin is less than `x` in the disc of radius `tanh (x / 2)`. -/
theorem dd_zero_lt_iff {ζ : ℂ} (hζ : ‖ζ‖ < 1) (x : ℝ) : dd 0 ζ < x ↔ ‖ζ‖ < Real.tanh (x / 2) := by
  rw [dD_zero_left, ← artanh_lt_iff ⟨by linarith [norm_nonneg ζ], hζ⟩]
  constructor <;> intro h <;> linarith

/-! ### The integral of the logarithm on an annulus -/

/-- The integral of `(t - x) / (1 - x)²`. -/
private theorem le_integral_sub_div {s t : ℝ} (hst : s ≤ t) (ht : t < 1) :
    Real.log (1 - s) - Real.log (1 - t) - 1 ≤ ∫ x in s..t, (t - x) / (1 - x) ^ 2 := by
  have hpos : ∀ x ∈ uIcc s t, 0 < 1 - x := fun x hx ↦ by
    rw [uIcc_of_le hst] at hx
    linarith [hx.2]
  have hd : ∀ x ∈ uIcc s t, HasDerivAt (fun x ↦ -Real.log (1 - x) - (1 - t) * (1 - x)⁻¹)
      ((t - x) / (1 - x) ^ 2) x := fun x hx ↦ by
    have h0 := (hpos x hx).ne'
    have h1 := ((hasDerivAt_id x).const_sub 1)
    have h2 := ((h1.log h0).neg).sub ((h1.inv h0).const_mul (1 - t))
    refine h2.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hc : ContinuousOn (fun x : ℝ ↦ (t - x) / (1 - x) ^ 2) (uIcc s t) :=
    (continuousOn_const.sub continuousOn_id).div
      ((continuousOn_const.sub continuousOn_id).pow 2) fun x hx ↦ pow_ne_zero _ (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have h1 : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : (1 - t) ≠ 0)
  have h2 : 0 ≤ (1 - t) * (1 - s)⁻¹ :=
    mul_nonneg (by linarith) (inv_nonneg.2 (by linarith))
  linarith

/-- The area integral of `log (t / |ζ|)` on the annulus `s < |ζ| < t` grows as `-log (1 - t)`. -/
theorem le_lintegral_log_annulus {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    ENNReal.ofReal (2 * Real.pi * s * (Real.log (1 - s) - Real.log (1 - t) - 1)) ≤
      ∫⁻ ζ in {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < t},
        ENNReal.ofReal (Real.log t - Real.log ‖ζ‖) ∂areaDisc := by
  set W := {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < t}
  have hW : MeasurableSet W :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hW1 : W ⊆ ball 0 1 := fun ζ hζ ↦ mem_ball_zero_iff.2 (hζ.2.trans ht)
  have hm : Measurable fun ζ : ℂ ↦ ENNReal.ofReal (Real.log t - Real.log ‖ζ‖) :=
    (measurable_const.sub (Real.measurable_log.comp measurable_norm)).ennreal_ofReal
  have hdm : Measurable dens := by unfold dens; fun_prop
  have hfm : Measurable fun ζ ↦ ENNReal.ofReal (dens ζ) *
      ENNReal.ofReal (Real.log t - Real.log ‖ζ‖) := hdm.ennreal_ofReal.mul hm
  rw [setLIntegral_areaDisc hW hW1 hm, ← lintegral_indicator hW,
    lintegral_eq_lintegral_circleMap 0 (hfm.indicator hW)]
  set g : ℝ → ℝ := fun x ↦ 2 * Real.pi * s * ((t - x) / (1 - x) ^ 2) with hg
  have hgc : ContinuousOn g (Icc s t) := by
    refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
      ((continuousOn_const.sub continuousOn_id).pow 2) fun x hx ↦ pow_ne_zero _ ?_)
    have := hx.2
    linarith
  have hg0 : ∀ x ∈ Ioc s t, 0 ≤ g x := fun x hx ↦
    mul_nonneg (by positivity) (div_nonneg (by linarith [hx.2]) (sq_nonneg _))
  have h1 : ENNReal.ofReal (2 * Real.pi * s * (Real.log (1 - s) - Real.log (1 - t) - 1)) ≤
      ∫⁻ x in Ioo s t, ENNReal.ofReal (g x) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((hgc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc hg0), ← intervalIntegral.integral_of_le hst,
      hg, intervalIntegral.integral_const_mul]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_integral_sub_div hst ht) (by positivity))
  refine h1.trans (le_trans ?_ (lintegral_mono_set (show Ioo s t ⊆ Ioi 0 from
    fun x hx ↦ hs.trans hx.1)))
  refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
  have hx0 : 0 < x := hs.trans hx.1
  have hx1 : x < 1 := hx.2.trans ht
  have hn : ∀ θ, ‖circleMap 0 x θ‖ = x := fun θ ↦ by
    rw [norm_circleMap_zero, abs_of_pos hx0]
  have h2 : ∀ θ, W.indicator (fun ζ ↦ ENNReal.ofReal (dens ζ) *
      ENNReal.ofReal (Real.log t - Real.log ‖ζ‖)) (circleMap 0 x θ)
        = ENNReal.ofReal (4 * (1 - x ^ 2)⁻¹ ^ 2 * (Real.log t - Real.log x)) := fun θ ↦ by
    rw [indicator_of_mem (show circleMap 0 x θ ∈ W from ⟨(hn θ).symm ▸ hx.1, (hn θ).symm ▸ hx.2⟩),
      ← ENNReal.ofReal_mul (dens_nonneg _), dens, hn θ]
  simp only [h2, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero]
  have h3 : (t - x) / (1 - x) ^ 2 ≤ 4 * (1 - x ^ 2)⁻¹ ^ 2 * (Real.log t - Real.log x) := by
    have h4 : t - x ≤ Real.log t - Real.log x := by
      have ht0 : 0 < t := hx0.trans hx.2
      have h5 := Real.log_le_sub_one_of_pos (div_pos hx0 ht0)
      rw [Real.log_div hx0.ne' ht0.ne'] at h5
      have h6 : t - x ≤ 1 - x / t := by
        rw [one_sub_div ht0.ne', le_div_iff₀ ht0]
        nlinarith [hx.2]
      linarith
    have : (1 - x) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
    have h8 : ((1 - x) ^ 2)⁻¹ ≤ 4 * (1 - x ^ 2)⁻¹ ^ 2 := by
      have h9 : 0 < 1 - x ^ 2 := by nlinarith
      rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
        (by positivity), one_mul]
      have : (1 - x ^ 2) ^ 2 = (1 - x) ^ 2 * (1 + x) ^ 2 := by ring
      rw [this, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    rw [div_eq_inv_mul]
    exact mul_le_mul h8 h4 (by linarith [hx.2]) (by positivity)
  have h10 : 0 ≤ (t - x) / (1 - x) ^ 2 := div_nonneg (by linarith [hx.2]) (sq_nonneg _)
  rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul hx0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h11 : s * ((t - x) / (1 - x) ^ 2)
      ≤ x * (4 * (1 - x ^ 2)⁻¹ ^ 2 * (Real.log t - Real.log x)) :=
    mul_le_mul hx.1.le h3 h10 hx0.le
  have h12 := mul_le_mul_of_nonneg_left h11 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  simp only [hg]
  linarith

/-! ### The principle -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hH : HasFunction (closure S.carrier))

include hH

omit [MeasurableSpace X] [BorelSpace X] in
/-- A function `E₀` with Laplacian minus the area of the disc bounds the mass of the Green function
from below by its value at the pole. -/
theorem principle {V : Set X} (hV : IsOpen V) (hVS : closure V ⊆ S.carrier) {z : X} (hz : z ∈ V)
    (i : Fin S.numEnds) {W K : Set ℂ} (hW : IsOpen W) (hWa : W ⊆ ann S i)
    (hWV : ∀ ζ ∈ W, (S.collar i).symm ζ ∈ V) (hK : IsCompact K) (hKW : K ⊆ W) {E₀ : ℂ → ℝ}
    (hE₀ : ∀ ζ ∈ W, ContDiffAt ℝ (⊤ : ℕ∞) E₀ ζ) (hΔ : ∀ ζ ∈ W, Δ E₀ ζ = -dens ζ)
    (h1 : ∀ ζ ∈ W, ζ ∉ K → E₀ ζ < 1) (hzs : z ∈ (S.collar i).source)
    (hzW : S.collar i z ∈ W) :
    ENNReal.ofReal (2 * Real.pi * (E₀ (S.collar i z) - 2)) ≤
      ∫⁻ ζ in W, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc := by
  have hVS' : V ⊆ S.carrier := subset_closure.trans hVS
  set E : ℂ → ℝ := W.indicator (theta ∘ E₀) with hEdef
  have hEW : ∀ ζ ∈ W, E =ᶠ[𝓝 ζ] theta ∘ E₀ := fun ζ hζ ↦ by
    filter_upwards [hW.mem_nhds hζ] with w hw
    exact indicator_of_mem hw _
  have hE0 : ∀ ζ ∉ K, E ζ = 0 := fun ζ hζ ↦ by
    by_cases h : ζ ∈ W
    · rw [hEdef, indicator_of_mem h, Function.comp_apply, theta_of_le (h1 ζ h hζ).le]
    · rw [hEdef, indicator_of_notMem h]
  obtain ⟨hEc, hEs, hEt⟩ := contDiff_of_eq_zero hK hKW
    (fun ζ hζ ↦ (contDiff_theta.contDiffAt.comp ζ (hE₀ ζ hζ)).congr_of_eventuallyEq (hEW ζ hζ))
    hE0
  have hta : tsupport E ⊆ ann S i := hEt.trans (hKW.trans hWa)
  have htV : tsupport E ⊆ S.collar i '' ((S.collar i).source ∩ V) := fun ζ hζ ↦ by
    have hζW := hKW (hEt hζ)
    have htar := ann_subset_target S i (hWa hζW)
    exact ⟨_, ⟨(S.collar i).map_target htar, hWV ζ hζW⟩, (S.collar i).right_inv htar⟩
  have heq := (integral_gcol_laplacian S hH hV hVS hz i hEc hEs hta).2 htV
  rw [indicator_of_mem hzs, Function.comp_apply] at heq
  have hint := (integrable_gcol_mul_laplacian S hH hV hVS hz i hEc hEs hta).neg
  rw [← integral_neg] at heq
  have hlow : 2 * Real.pi * (E₀ (S.collar i z) - 2) ≤ 2 * Real.pi * E (S.collar i z) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hEdef, indicator_of_mem hzW]
    exact sub_two_le_theta _
  refine (ENNReal.ofReal_le_ofReal (hlow.trans_eq heq.symm)).trans
    ((ofReal_integral_le_lintegral hint).trans ?_)
  have hm := measurable_gcol S hH hV hVS' hz i
  rw [setLIntegral_areaDisc hW.measurableSet (fun ζ hζ ↦ mem_ball_zero_iff.2 (hWa hζ).2)
    hm.ennreal_ofReal, ← lintegral_indicator hW.measurableSet]
  refine lintegral_mono fun ζ ↦ ?_
  simp only [Pi.neg_apply]
  by_cases hζ : ζ ∈ W
  · rw [indicator_of_mem hζ, ← ENNReal.ofReal_mul (dens_nonneg ζ)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc2 : ContDiffAt ℝ 2 E₀ ζ := (hE₀ ζ hζ).of_le (WithTop.coe_le_coe.2 le_top)
    have hθ2 : ContDiffAt ℝ 2 theta (E₀ ζ) :=
      contDiff_theta.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
    have hL : Δ E ζ = deriv (deriv theta) (E₀ ζ) * ‖∇ E₀ ζ‖ ^ 2
        + deriv theta (E₀ ζ) * Δ E₀ ζ := by
      rw [(InnerProductSpace.laplacian_congr_nhds (hEW ζ hζ)).self_of_nhds,
        hθ2.laplacian_comp hc2]
    have hd2 : 0 ≤ deriv (deriv theta) (E₀ ζ) := by
      rw [deriv_theta]
      exact Monotone.deriv_nonneg fun a b hab ↦
        Real.smoothTransition.monotone (sub_le_sub_right hab 1)
    have hd1 : deriv theta (E₀ ζ) ≤ 1 := by
      rw [deriv_theta]
      exact Real.smoothTransition.le_one _
    have h2 : -Δ E ζ ≤ dens ζ := by
      rw [hL, hΔ ζ hζ]
      have h3 := mul_nonneg hd2 (sq_nonneg ‖∇ E₀ ζ‖)
      have h4 := mul_le_mul_of_nonneg_right hd1 (dens_nonneg ζ)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2 (gcol_nonneg S hH hV hVS' hz i ζ)
    linarith
  · rw [indicator_of_notMem hζ, TauCeti.laplacian_of_notMem_tsupport fun h ↦ hζ (hKW (hEt h))]
    simp

/-! ### The three cases -/

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A point of a funnel whose disc coordinate is close enough to that of the pole lies in the disc
of the surface. -/
private theorem symm_mem_hypDisc {s₀ CA r : ℝ} (h₀ : ∀ i, S.inner i < s₀)
    (hA : ∀ i, ∀ p ∈ S.funnel i s₀, ∀ q ∈ S.funnel i s₀,
      dS S p q ≤ (1 + 1 / 8) * dd (S.collar i p) (S.collar i q) + CA)
    {i : Fin S.numEnds} {z : X} (hz : z ∈ S.funnel i s₀) {ζ : ℂ} (hζ0 : s₀ < ‖ζ‖) (hζ1 : ‖ζ‖ < 1)
    (h : (1 + 1 / 8) * dd (S.collar i z) ζ + CA < r) :
    (S.collar i).symm ζ ∈ hypDisc S.carrier z r := by
  obtain ⟨h1, h2⟩ := collar_symm_mem S i ((h₀ i).trans hζ0) hζ1.le
  have hq : (S.collar i).symm ζ ∈ S.funnel i s₀ := ⟨h1, by rw [h2]; exact hζ0, by rwa [h2]⟩
  refine mem_hypDisc_of_dS_lt S hH (FiniteSurface.funnel_subset_carrier s₀ hz)
    (FiniteSurface.funnel_subset_carrier s₀ hq) ((hA i z hz _ hq).trans_lt ?_)
  rwa [h2]

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Case 1** of B1: the pole is deep in an end. -/
theorem mass_case_deep {s₀ s₃ CA r : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₃ : s₀ < s₃)
    (hA : ∀ i, ∀ p ∈ S.funnel i s₀, ∀ q ∈ S.funnel i s₀,
      dS S p q ≤ (1 + 1 / 8) * dd (S.collar i p) (S.collar i q) + CA)
    (hr : 0 < r) (hrC : 2 * CA < r) {i : Fin S.numEnds} {z : X} (hz : z ∈ S.funnel i s₀)
    (hV : IsOpen (hypDisc S.carrier z r)) (hVS : closure (hypDisc S.carrier z r) ⊆ S.carrier)
    (hzV : z ∈ hypDisc S.carrier z r)
    (hfar : ∀ ζ : ℂ, ‖ζ‖ ≤ s₃ → r / 8 ≤ dd (S.collar i z) ζ) :
    ENNReal.ofReal (2 * Real.pi * (r / 8 - 2 * Real.log 2 - 2)) ≤
      ∫⁻ ζ in {ζ : ℂ | s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1},
        ENNReal.ofReal (gcol S (hypDisc S.carrier z r) z i ζ) ∂areaDisc := by
  set a := S.collar i z with hadef
  have ha : ‖a‖ < 1 := hz.2.2
  set τ := Real.tanh (r / 16) with hτ
  have hτ0 : 0 < τ := by
    rw [hτ, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
  have hτ1 : τ < 1 := Real.tanh_lt_one _
  have hτ2 : 0 < 1 - τ ^ 2 := by nlinarith
  set W : Set ℂ := {ζ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < τ} with hWdef
  have hdd : ∀ ζ ∈ W, dd a ζ < r / 8 := fun ζ hζ ↦ by
    rw [dd_lt_iff ha hζ.1, show r / 8 / 2 = r / 16 by ring]
    exact hζ.2
  have hWo : IsOpen W := by
    have hc : ContinuousOn (fun ζ ↦ pseudoHyperbolicExpr ζ a) (ball 0 1) := by
      simp only [pseudoHyperbolicExpr_def]
      exact ((continuousOn_id.sub continuousOn_const).div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun ζ hζ ↦
          one_sub_conj_mul_ne_zero ha (mem_ball_zero_iff.1 hζ)).norm
    have h : W = ball 0 1 ∩ (fun ζ ↦ pseudoHyperbolicExpr ζ a) ⁻¹' Iio τ := by
      ext ζ
      simp [hWdef]
    rw [h]
    exact hc.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hW3 : ∀ ζ ∈ W, s₃ < ‖ζ‖ := fun ζ hζ ↦
    lt_of_not_ge fun h ↦ (hfar ζ h).not_gt (hdd ζ hζ)
  have hWa : W ⊆ ann S i := fun ζ hζ ↦ ⟨(h₀ i).trans (h₃.trans (hW3 ζ hζ)), hζ.1⟩
  have hWV : ∀ ζ ∈ W, (S.collar i).symm ζ ∈ hypDisc S.carrier z r := fun ζ hζ ↦ by
    refine symm_mem_hypDisc S hH h₀ hA hz (h₃.trans (hW3 ζ hζ)) hζ.1 ?_
    rw [← hadef]
    have := hdd ζ hζ
    linarith
  set m := max 0 (1 - Real.exp 1 * (1 - τ ^ 2))
  have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hmτ : m < τ ^ 2 := by
    refine max_lt (pow_pos hτ0 2) ?_
    nlinarith [mul_pos (sub_pos.2 he) hτ2]
  have hsqm : √m < τ := (Real.sqrt_lt' hτ0).2 hmτ
  set K : Set ℂ := {ζ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a ≤ √m}
  have hK : IsCompact K := isCompact_pseudo_le ha (hsqm.trans hτ1)
  have hKW : K ⊆ W := fun ζ hζ ↦ ⟨hζ.1, hζ.2.trans_lt hsqm⟩
  set E₀ : ℂ → ℝ := fun ζ ↦ -Real.log (1 - τ ^ 2) - yfun a ζ with hE₀
  have haa : pseudoHyperbolicExpr a a = 0 := by simp
  have haW : a ∈ W := ⟨ha, haa ▸ hτ0⟩
  have h := principle S hH hV hVS hzV i hWo hWa hWV hK hKW (E₀ := E₀)
    (fun ζ hζ ↦ contDiffAt_const.sub (contDiffAt_yfun ha hζ.1))
    (fun ζ hζ ↦ by
      rw [hE₀, laplacian_const_sub _ (contDiffAt_yfun ha hζ.1), laplacian_yfun ha hζ.1])
    (fun ζ hζ hζK ↦ by
      have hp : √m < pseudoHyperbolicExpr ζ a := lt_of_not_ge fun h ↦ hζK ⟨hζ.1, h⟩
      have hp0 : 0 ≤ pseudoHyperbolicExpr ζ a := pseudoHyperbolicExpr_nonneg _ _
      have hp1 : pseudoHyperbolicExpr ζ a < 1 := hζ.2.trans hτ1
      have hp2 : 1 - Real.exp 1 * (1 - τ ^ 2) < pseudoHyperbolicExpr ζ a ^ 2 :=
        (le_max_right _ _).trans_lt ((Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hp)).1 hp)
      have hp3 : 0 < 1 - pseudoHyperbolicExpr ζ a ^ 2 := by nlinarith
      have hlog := Real.log_lt_log hp3
        (show 1 - pseudoHyperbolicExpr ζ a ^ 2 < Real.exp 1 * (1 - τ ^ 2) by linarith)
      rw [Real.log_mul (Real.exp_pos 1).ne' hτ2.ne', Real.log_exp] at hlog
      simp only [hE₀, yfun_eq_neg_log ha hζ.1]
      linarith) hz.1 (hadef ▸ haW)
  rw [← hadef] at h
  refine (ENNReal.ofReal_le_ofReal ?_).trans (h.trans (lintegral_mono_set fun ζ hζ ↦
    ⟨h₃.trans (hW3 ζ hζ), hζ.1⟩))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := le_neg_log_one_sub_tanh_sq (r / 16)
  rw [← hτ] at h1
  simp only [hE₀, yfun_self ha]
  linarith

omit hH [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The elementary inequality which concludes the second case of `mass_lower`. -/
private theorem le_shallow_value {L c y e r A B P : ℝ} (hB : B < 0) (hc : c ≤ 0) (hL0 : 0 ≤ L)
    (hL : r / 2 - 2 * Real.log 2 ≤ L) (hy : y ≤ 2 * e + r / 8) (hBP : B / 2 ≤ P) (hP : P ≤ 0)
    (hBA : B / 8 ≤ A) (hAP : A ≤ P) :
    r / 4 - 2 * e - 2 * Real.log 2 ≤ (L - y) - (L + c) / (P - B) * (P - A) := by
  have hl3p : 0 < P - B := by linarith [hBP]
  have h5 : (L + c) / (P - B) ≤ L / (P - B) := div_le_div_of_nonneg_right (by linarith) hl3p.le
  have hα : (L + c) / (P - B) * (P - A) ≤ L / 4 := by
    refine (mul_le_mul_of_nonneg_right h5 (by linarith)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hl3p]
    have h6 : P - A ≤ (P - B) / 4 := by linarith
    have := mul_le_mul_of_nonneg_left h6 hL0
    linarith
  have := Real.log_pos one_lt_two
  linarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- On the annulus `s₃ < |ζ| < ϱ` of a collar, the Green function is bounded below by comparison
with `L - yfun 0 - α log (ϱ / |ζ|)`, which vanishes on both circles. -/
private theorem shallow_comparison {s₀ s₃ ϱ α L r : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₃ : s₀ < s₃)
    (hϱ1 : ϱ < 1) (hLdef : L = -Real.log (1 - ϱ ^ 2))
    (hα : α * (Real.log ϱ - Real.log s₃) = L + Real.log (1 - s₃ ^ 2)) {z : X}
    (hV : IsOpen (hypDisc S.carrier z r)) (hVS : closure (hypDisc S.carrier z r) ⊆ S.carrier)
    (hzV : z ∈ hypDisc S.carrier z r) (i : Fin S.numEnds)
    (hWV : ∀ ζ : ℂ, s₃ < ‖ζ‖ → ‖ζ‖ < ϱ → (S.collar i).symm ζ ∈ hypDisc S.carrier z r)
    (hzs : z ∈ (S.collar i).source) (haW : s₃ < ‖S.collar i z‖ ∧ ‖S.collar i z‖ < ϱ) :
    ENNReal.ofReal (2 * Real.pi * ((L - yfun 0 (S.collar i z)) -
        α * (Real.log ϱ - Real.log ‖S.collar i z‖) - 2)) ≤
      ∫⁻ ζ in {ζ : ℂ | s₃ < ‖ζ‖ ∧ ‖ζ‖ < ϱ},
        ENNReal.ofReal (gcol S (hypDisc S.carrier z r) z i ζ) ∂areaDisc := by
  have hs30 : 0 < s₃ := (S.inner_mem i).1.trans ((h₀ i).trans h₃)
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  set E₀ : ℂ → ℝ := fun ζ ↦ (L - yfun 0 ζ) - α * (Real.log ϱ - Real.log ‖ζ‖) with hE₀
  set W : Set ℂ := {ζ | s₃ < ‖ζ‖ ∧ ‖ζ‖ < ϱ}
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hW1 : ∀ ζ ∈ W, ‖ζ‖ < 1 := fun ζ hζ ↦ hζ.2.trans hϱ1
  have hWa : W ⊆ ann S i := fun ζ hζ ↦ ⟨(h₀ i).trans (h₃.trans hζ.1), hW1 ζ hζ⟩
  set F : Set ℂ := {ζ | s₃ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ ϱ}
  have hF : IsCompact F :=
    (isCompact_closedBall (0 : ℂ) ϱ).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun ζ hζ ↦ mem_closedBall_zero_iff.2 hζ.2
  have hc : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 1 → ContDiffAt ℝ (⊤ : ℕ∞) E₀ ζ := fun ζ hζ0 hζ1 ↦
    (contDiffAt_const.sub (contDiffAt_yfun h0 hζ1)).sub (contDiffAt_const.mul
      (contDiffAt_const.sub ((contDiffAt_norm ℝ hζ0).log (norm_ne_zero_iff.2 hζ0))))
  have hF0 : ∀ ζ ∈ F, ζ ≠ 0 := fun ζ hζ ↦ norm_pos_iff.1 (hs30.trans_le hζ.1)
  set K : Set ℂ := F ∩ E₀ ⁻¹' Ici 1
  have hK : IsCompact K := by
    refine hF.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
      (fun ζ hζ ↦ ?_) hF.isClosed isClosed_Ici) inter_subset_left
    exact (hc ζ (hF0 ζ hζ) (hζ.2.trans_lt hϱ1)).continuousAt.continuousWithinAt
  have hbd : ∀ ζ : ℂ, ‖ζ‖ = s₃ ∨ ‖ζ‖ = ϱ → E₀ ζ = 0 := by
    intro ζ hζ
    simp only [hE₀, yfun_zero_left]
    rcases hζ with h | h <;> rw [h]
    · rw [hα]
      ring
    · rw [hLdef]
      ring
  have hKW : K ⊆ W := fun ζ hζ ↦ by
    have h1 : (1 : ℝ) ≤ E₀ ζ := hζ.2
    refine ⟨hζ.1.1.lt_of_ne fun h ↦ ?_, hζ.1.2.lt_of_ne fun h ↦ ?_⟩
    · rw [hbd ζ (Or.inl h.symm)] at h1
      exact not_le.2 one_pos h1
    · rw [hbd ζ (Or.inr h)] at h1
      exact not_le.2 one_pos h1
  exact principle S hH hV hVS hzV i hWo hWa (fun ζ hζ ↦ hWV ζ hζ.1 hζ.2) hK hKW (E₀ := E₀)
    (fun ζ hζ ↦ hc ζ (norm_pos_iff.1 (hs30.trans hζ.1)) (hW1 ζ hζ))
    (fun ζ hζ ↦ by
      have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hs30.trans hζ.1)
      have hH' := (analyticAt_id (𝕜 := ℂ) (z := ζ)).harmonicAt_log_norm hζ0
      have hy : ContDiffAt ℝ 2 (yfun 0) ζ := contDiffAt_yfun h0 (hW1 ζ hζ)
      set G : ℂ → ℝ := fun w ↦ Real.log ‖w‖
      have hG : ContDiffAt ℝ 2 G ζ := hH'.1
      have hG0 : Δ G ζ = 0 := hH'.2.self_of_nhds
      have h1 : ContDiffAt ℝ 2 (fun w ↦ (L - α * Real.log ϱ) - yfun 0 w) ζ :=
        contDiffAt_const.sub hy
      have h2 : ContDiffAt ℝ 2 (α • G) ζ := hG.const_smul α
      have hsplit : E₀ = (fun w ↦ (L - α * Real.log ϱ) - yfun 0 w) + α • G := by
        funext w
        simp only [hE₀, G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsplit, h1.laplacian_add h2, laplacian_const_sub _ hy,
        InnerProductSpace.laplacian_smul _ hG, hG0, laplacian_yfun h0 (hW1 ζ hζ)]
      simp)
    (fun ζ hζ hζK ↦ lt_of_not_ge fun h ↦ hζK ⟨⟨hζ.1.le, hζ.2.le⟩, h⟩) hzs haW

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Case 2** of B1: the pole is in an end, at a depth small compared with the radius. -/
theorem mass_case_shallow {s₀ s₃ s₄ CA r : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₃ : s₀ < s₃)
    (h₄ : s₃ < s₄) (h₅ : s₄ < 1) (hs₄ : Real.log s₄ = Real.log s₃ / 8)
    (hA : ∀ i, ∀ p ∈ S.funnel i s₀, ∀ q ∈ S.funnel i s₀,
      dS S p q ≤ (1 + 1 / 8) * dd (S.collar i p) (S.collar i q) + CA)
    (hCA : 0 ≤ CA) (hr : 4 * CA + 8 * Real.artanh s₃ < r)
    (hϱ : s₃ < Real.tanh (r / 4)) (hϱl : Real.log s₃ / 2 ≤ Real.log (Real.tanh (r / 4)))
    {i : Fin S.numEnds} {z : X} (hz : z ∈ S.funnel i s₄)
    (hV : IsOpen (hypDisc S.carrier z r)) (hVS : closure (hypDisc S.carrier z r) ⊆ S.carrier)
    (hzV : z ∈ hypDisc S.carrier z r)
    (hnear : ∃ ζ : ℂ, ‖ζ‖ ≤ s₃ ∧ dd (S.collar i z) ζ < r / 8) :
    ENNReal.ofReal (2 * Real.pi * (r / 4 - 2 * Real.artanh s₃ - 2 * Real.log 2 - 2)) ≤
      ∫⁻ ζ in {ζ : ℂ | s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1},
        ENNReal.ofReal (gcol S (hypDisc S.carrier z r) z i ζ) ∂areaDisc := by
  set a := S.collar i z with hadef
  have ha : ‖a‖ < 1 := hz.2.2
  have hs30 : 0 < s₃ := (S.inner_mem i).1.trans ((h₀ i).trans h₃)
  have hs31 : s₃ < 1 := h₄.trans h₅
  set e := Real.artanh s₃
  have he0 : 0 ≤ e := Real.artanh_nonneg hs30.le
  have : 0 < r := by linarith
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hda : dd 0 a ≤ 2 * e + r / 8 := by
    obtain ⟨ζ₀, h1, h2⟩ := hnear
    have hζ0 : ‖ζ₀‖ < 1 := h1.trans_lt hs31
    have h3 := dD_triangle h0 hζ0 ha
    have h4 : dd 0 ζ₀ ≤ 2 * e := by
      rw [dD_zero_left]
      exact mul_le_mul_of_nonneg_left
        (Real.artanh_le_artanh (by linarith [norm_nonneg ζ₀]) hs31 h1) zero_le_two
    rw [dd_symm ζ₀ a] at h3
    linarith
  set ϱ := Real.tanh (r / 4) with hϱdef
  have hϱ1 : ϱ < 1 := Real.tanh_lt_one _
  have hϱ0 : 0 < ϱ := hs30.trans hϱ
  set L := -Real.log (1 - ϱ ^ 2) with hLdef
  have hl : Real.log s₃ < 0 := Real.log_neg hs30 hs31
  have hl3p : 0 < Real.log ϱ - Real.log s₃ := by linarith
  set α := (L + Real.log (1 - s₃ ^ 2)) / (Real.log ϱ - Real.log s₃)
  have hzs0 : z ∈ S.funnel i s₀ := ⟨hz.1, (h₃.trans h₄).trans hz.2.1, hz.2.2⟩
  have hWV : ∀ ζ : ℂ, s₃ < ‖ζ‖ → ‖ζ‖ < ϱ → (S.collar i).symm ζ ∈ hypDisc S.carrier z r :=
    fun ζ hζ3 hζϱ ↦ by
    refine symm_mem_hypDisc S hH h₀ hA hzs0 (h₃.trans hζ3) ((hζϱ.trans hϱ1)) ?_
    rw [← hadef]
    have h1 := dD_triangle ha h0 ((hζϱ.trans hϱ1))
    have h2 : dd 0 ζ < r / 2 := by
      rw [dd_zero_lt_iff ((hζϱ.trans hϱ1)), show r / 2 / 2 = r / 4 by ring]
      exact hζϱ
    rw [dd_symm a 0] at h1
    linarith
  have haϱ : ‖a‖ < ϱ := by
    rw [hϱdef, show r / 4 = r / 2 / 2 by ring, ← dd_zero_lt_iff ha]
    linarith
  have haW : s₃ < ‖a‖ ∧ ‖a‖ < ϱ := ⟨h₄.trans hz.2.1, haϱ⟩
  have h := shallow_comparison S hH h₀ h₃ hϱ1 hLdef
    (show α * (Real.log ϱ - Real.log s₃) = L + Real.log (1 - s₃ ^ 2) from
      div_mul_cancel₀ _ hl3p.ne') hV hVS hzV i hWV hz.1 (hadef ▸ haW)
  rw [← hadef] at h
  refine (ENNReal.ofReal_le_ofReal ?_).trans (h.trans (lintegral_mono_set fun ζ hζ ↦
    ⟨h₃.trans hζ.1, hζ.2.trans hϱ1⟩))
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 2) (by positivity)
  have hL : r / 2 - 2 * Real.log 2 ≤ L := by
    have h1 := le_neg_log_one_sub_tanh_sq (r / 4)
    rw [← hϱdef, ← hLdef] at h1
    linarith
  have h1 := Real.log_le_log (hs30.trans h₄) hz.2.1.le
  rw [← hadef, hs₄] at h1
  refine le_shallow_value hl (Real.log_nonpos (by nlinarith) (by nlinarith))
    (neg_nonneg.2 (Real.log_nonpos (by nlinarith) (by nlinarith))) hL
    ((yfun_bounds h0 ha).2.trans hda) hϱl (Real.log_nonpos hϱ0.le hϱ1.le) h1
    (Real.log_le_log (hs30.trans haW.1) haϱ.le)

omit [MeasurableSpace X] [BorelSpace X] in
/-- By the minimum principle, the Green function read in the collar is at least a multiple of
`log (ϱ / |ζ|)` on the annulus `s₅ < |ζ| < ϱ`. -/
private theorem log_le_gcol_annulus {s₀ s₄ s₅ κ r ϱ : ℝ} (h₀ : ∀ i, S.inner i < s₀)
    (h₅ : s₀ < s₅) (h₄ : s₄ < s₅) (hϱ : s₅ < ϱ) (hϱ1 : ϱ < 1) (hκ : 0 ≤ κ) {i : Fin S.numEnds}
    {z : X} (hV : IsOpen (hypDisc S.carrier z r)) (hVS : hypDisc S.carrier z r ⊆ S.carrier)
    (hzV : z ∈ hypDisc S.carrier z r) (hzf : z ∉ S.funnel i s₄)
    (hsub : ∀ ζ : ℂ, s₅ ≤ ‖ζ‖ → ‖ζ‖ ≤ ϱ → (S.collar i).symm ζ ∈ hypDisc S.carrier z r)
    (hinner : ∀ ζ : ℂ, ‖ζ‖ = s₅ → κ ≤ green (hypDisc S.carrier z r) z ((S.collar i).symm ζ)) :
    ∀ ζ : ℂ, s₅ < ‖ζ‖ → ‖ζ‖ < ϱ → κ / -Real.log s₅ * (Real.log ϱ - Real.log ‖ζ‖) ≤
      gcol S (hypDisc S.carrier z r) z i ζ := by
  set V := hypDisc S.carrier z r
  have hs0 : 0 < s₅ := (S.inner_mem i).1.trans ((h₀ i).trans h₅)
  have hϱ0 : 0 < ϱ := hs0.trans hϱ
  set l := Real.log ϱ - Real.log s₅ with hl
  have hl0 : 0 < l := sub_pos.2 (Real.log_lt_log hs0 hϱ)
  have hlm : l ≤ -Real.log s₅ := by
    have := Real.log_nonpos hϱ0.le hϱ1.le
    linarith
  set g := gcol S V z i
  set h : ℂ → ℝ := fun ζ ↦ green V z ((S.collar i).symm ζ) - κ / l * (Real.log ϱ - Real.log ‖ζ‖)
  set F : Set ℂ := {ζ | s₅ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ ϱ}
  set W : Set ℂ := {ζ | s₅ < ‖ζ‖ ∧ ‖ζ‖ < ϱ}
  have hF : IsCompact F :=
    (isCompact_closedBall (0 : ℂ) ϱ).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun ζ hζ ↦ mem_closedBall_zero_iff.2 hζ.2
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hFa : F ⊆ ann S i := fun ζ hζ ↦
    ⟨(h₀ i).trans (h₅.trans_le hζ.1), hζ.2.trans_lt hϱ1⟩
  -- the function `h` is harmonic near the closed annulus
  have hharm : ∀ ζ ∈ F, InnerProductSpace.HarmonicAt h ζ := by
    intro ζ hζ
    have h1 := (green_harmonic_submean S hH hV hVS hzV i).1
    have htar := ann_subset_target S i (hFa hζ)
    have hne : (S.collar i).symm ζ ≠ z := fun he ↦ by
      obtain ⟨h2, h3⟩ := collar_symm_mem S i (hFa hζ).1 (hFa hζ).2.le
      rw [he] at h2 h3
      refine hzf ⟨h2, ?_, by rw [h3]; exact (hFa hζ).2⟩
      rw [h3]
      exact h₄.trans_le hζ.1
    have h4 := h1 ζ ⟨htar, hsub ζ hζ.1 hζ.2, hne⟩
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hs0.trans_le hζ.1)
    have h5 := (analyticAt_id (𝕜 := ℂ) (z := ζ)).harmonicAt_log_norm hζ0
    have h6 : h = green V z ∘ (S.collar i).symm
        + ((κ / l) • (fun w : ℂ ↦ Real.log ‖w‖) - fun _ ↦ κ / l * Real.log ϱ) := by
      funext w
      simp only [h, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      ring
    rw [h6]
    exact h4.add ((h5.const_smul (c := κ / l)).sub (InnerProductSpace.harmonicAt_const _))
  have hcont : ContinuousOn h F := fun ζ hζ ↦ (hharm ζ hζ).1.continuousAt.continuousWithinAt
  have hbd : ∀ ζ ∈ F, ζ ∉ W → 0 ≤ h ζ := by
    intro ζ hζ hζW
    rcases eq_or_lt_of_le hζ.1 with h1 | h1
    · have h2 := hinner ζ h1.symm
      have h3 : κ / l * (Real.log ϱ - Real.log ‖ζ‖) = κ := by
        rw [← h1, ← hl, div_mul_cancel₀ _ hl0.ne']
      simp only [h, h3]
      linarith
    · have h2 : ‖ζ‖ = ϱ := le_antisymm hζ.2 (not_lt.1 fun h ↦ hζW ⟨h1, h⟩)
      simp only [h, h2, sub_self, mul_zero, sub_zero]
      exact green_nonneg_all S hH hV hVS hzV _
  have hmin : ∀ ζ ∈ W, 0 ≤ h ζ := by
    intro ζ hζ
    have hsubh : IsSubharmonicOn (-h) W := by
      refine IsHarmonicOn.isSubharmonicOn
        (isHarmonicOn_of_exists_chart fun x hx ↦ ?_)
      refine ⟨chartAt ℂ x, chartAt_mem_charts x, mem_chart_source ℂ x, ?_⟩
      have := (hharm x ⟨hx.1.le, hx.2.le⟩).neg
      simpa [chartAt_self_eq] using this
    have hne : W ≠ univ := fun h ↦ by
      have h0 : (0 : ℂ) ∈ W := h ▸ mem_univ _
      have := h0.1
      rw [norm_zero] at this
      linarith
    have := hsubh.le_of_compact (m := 0) hWo hne (fun m' hm' ↦ ?_) hζ
    · exact neg_nonpos.1 this
    refine ⟨F ∩ (-h) ⁻¹' Ici m', fun w hw ↦ by_contra fun hwW ↦ ?_,
      hF.of_isClosed_subset (hcont.neg.preimage_isClosed_of_isClosed hF.isClosed isClosed_Ici)
        inter_subset_left, fun w hw ↦ ?_⟩
    · have h1 := hbd w hw.1 hwW
      have h2 : m' ≤ -h w := hw.2
      linarith
    · exact le_of_not_ge fun h1 ↦ hw.2 ⟨⟨hw.1.1.le, hw.1.2.le⟩, h1⟩
  intro ζ hζ5 hζϱ
  have hζ : ζ ∈ W := ⟨hζ5, hζϱ⟩
  have h1 := hmin ζ hζ
  have h2 : g ζ = green V z ((S.collar i).symm ζ) := by
    simp only [g, gcol]
    rw [indicator_of_mem (hFa ⟨hζ.1.le, hζ.2.le⟩), Function.comp_apply]
  have h3 : 0 ≤ Real.log ϱ - Real.log ‖ζ‖ :=
    sub_nonneg.2 (Real.log_le_log (hs0.trans hζ.1) hζ.2.le)
  have h4 : κ / -Real.log s₅ ≤ κ / l := div_le_div_of_nonneg_left hκ hl0 hlm
  have h5 := mul_le_mul_of_nonneg_right h4 h3
  simp only [h] at h1
  linarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Case 3** of B1: the pole is in the core, and the Green function is bounded below on a circle
of an end. -/
theorem mass_case_core {s₀ s₄ s₅ κ r ϱ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₅ : s₀ < s₅)
    (h₄ : s₄ < s₅) (hϱ : s₅ < ϱ)
    (hϱ1 : ϱ < 1) (hκ : 0 ≤ κ) {i : Fin S.numEnds} {z : X}
    (hV : IsOpen (hypDisc S.carrier z r)) (hVS : hypDisc S.carrier z r ⊆ S.carrier)
    (hzV : z ∈ hypDisc S.carrier z r) (hzf : z ∉ S.funnel i s₄)
    (hsub : ∀ ζ : ℂ, s₅ ≤ ‖ζ‖ → ‖ζ‖ ≤ ϱ → (S.collar i).symm ζ ∈ hypDisc S.carrier z r)
    (hinner : ∀ ζ : ℂ, ‖ζ‖ = s₅ → κ ≤ green (hypDisc S.carrier z r) z ((S.collar i).symm ζ)) :
    ENNReal.ofReal (κ / -Real.log s₅ *
        (2 * Real.pi * s₅ * (Real.log (1 - s₅) - Real.log (1 - ϱ) - 1))) ≤
      ∫⁻ ζ in {ζ : ℂ | s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1},
        ENNReal.ofReal (gcol S (hypDisc S.carrier z r) z i ζ) ∂areaDisc := by
  have hs0 : 0 < s₅ := (S.inner_mem i).1.trans ((h₀ i).trans h₅)
  have hm : 0 < -Real.log s₅ := neg_pos.2 (Real.log_neg hs0 (hϱ.trans hϱ1))
  have hle := log_le_gcol_annulus S hH h₀ h₅ h₄ hϱ hϱ1 hκ hV hVS hzV hzf hsub hinner
  set V := hypDisc S.carrier z r
  set g := gcol S V z i
  set W : Set ℂ := {ζ | s₅ < ‖ζ‖ ∧ ‖ζ‖ < ϱ}
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hc0 : 0 ≤ κ / -Real.log s₅ := div_nonneg hκ hm.le
  have hlm' : Measurable fun ζ : ℂ ↦ ENNReal.ofReal (Real.log ϱ - Real.log ‖ζ‖) :=
    (measurable_const.sub (Real.measurable_log.comp measurable_norm)).ennreal_ofReal
  have key := mul_le_mul_right (le_lintegral_log_annulus hs0 hϱ.le hϱ1)
    (ENNReal.ofReal (κ / -Real.log s₅))
  rw [← ENNReal.ofReal_mul hc0, ← lintegral_const_mul _ hlm'] at key
  refine key.trans (le_trans (setLIntegral_mono' hWo.measurableSet fun ζ hζ ↦ ?_)
    (lintegral_mono_set fun ζ (hζ : ζ ∈ W) ↦ ⟨h₅.trans hζ.1, hζ.2.trans hϱ1⟩))
  rw [← ENNReal.ofReal_mul hc0]
  exact ENNReal.ofReal_le_ofReal (hle ζ hζ.1 hζ.2)

end FRS.Density
