/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.Distance
public import FiniteRiemannSurfaces.Disc.Kernel

/-!
# Tools for the estimates of the Green function (blueprint M14, part B)

The radial function `-log (1 - ρ²)` of the disc, the reading of a Green function in a collar, the
comparison of the integrals in the two areas and the weak equation.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex TauCeti
open scoped Manifold ENNReal NNReal ComplexConjugate RealInnerProductSpace Laplacian Gradient
open AnalysisToolkit

namespace FRS.Density

open Disc

/-! ### The density of the area and the radial function -/

/-- The density of `areaDisc` with respect to the Lebesgue measure. -/
noncomputable def dens (ζ : ℂ) : ℝ := 4 * (1 - ‖ζ‖ ^ 2)⁻¹ ^ 2

/-- The density of the area is nonnegative. -/
theorem dens_nonneg (ζ : ℂ) : 0 ≤ dens ζ := by unfold dens; positivity

/-- In the disc the density of the area is at least `1`. -/
theorem one_le_dens {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 1 ≤ dens ζ := by
  have h0 : 0 < 1 - ‖ζ‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hζ
  have h1 : 1 ≤ (1 - ‖ζ‖ ^ 2)⁻¹ := (one_le_inv₀ h0).2 (by nlinarith [norm_nonneg ζ])
  have h2 := one_le_pow₀ (n := 2) h1
  unfold dens
  linarith

/-- The integral for `areaDisc` on a subset of the disc, with the density. -/
theorem setLIntegral_areaDisc {W : Set ℂ} (hW : MeasurableSet W) (hW1 : W ⊆ ball 0 1)
    {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ζ in W, h ζ ∂areaDisc = ∫⁻ ζ in W, ENNReal.ofReal (dens ζ) * h ζ := by
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) := by fun_prop
  have hd : ∀ ζ : ℂ, ENNReal.ofReal (dens ζ) = 4 * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2)⁻¹ ^ 2) :=
    fun ζ ↦ by rw [dens, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  simp_rw [hd, mul_assoc]
  have h4 : ∀ g : ℂ → ℝ≥0∞, ∫⁻ ζ in W, g ζ ∂areaDisc = 4 * ∫⁻ ζ in W, g ζ ∂hyperbolicArea := by
    intro g
    rw [areaDisc, Measure.restrict_smul]
    exact lintegral_smul_measure _ _
  rw [h4, lintegral_const_mul' 4 _ (by norm_num)]
  congr 1
  rw [hyperbolicArea, restrict_withDensity hW, Measure.restrict_restrict hW,
    inter_eq_left.2 hW1, lintegral_withDensity_eq_lintegral_mul _ hm hh]
  rfl

/-- The function `-log (1 - ρ(a, ζ)²)`, where `ρ` is the pseudo-hyperbolic distance. -/
noncomputable def yfun (a ζ : ℂ) : ℝ :=
  -Real.log (1 - ‖ζ‖ ^ 2) + Real.log (‖1 - conj a * ζ‖ ^ 2) - Real.log (1 - ‖a‖ ^ 2)

/-- The radial function centred at `0`. -/
theorem yfun_zero_left (ζ : ℂ) : yfun 0 ζ = -Real.log (1 - ‖ζ‖ ^ 2) := by simp [yfun]

/-- The denominator of the pseudo-hyperbolic distance does not vanish in the disc. -/
theorem one_sub_conj_mul_ne_zero {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) :
    1 - conj a * ζ ≠ 0 := by
  refine sub_ne_zero.2 fun h ↦ ?_
  have h1 := congrArg norm h
  rw [norm_one, norm_mul, Complex.norm_conj] at h1
  have h2 : ‖a‖ * ‖ζ‖ < 1 := by
    nlinarith [norm_nonneg a, norm_nonneg ζ]
  linarith

/-- The radial function vanishes at its centre. -/
theorem yfun_self {a : ℂ} (ha : ‖a‖ < 1) : yfun a a = 0 := by
  have h0 : 0 < 1 - ‖a‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one ha
  have h : ‖1 - conj a * a‖ = 1 - ‖a‖ ^ 2 := by
    rw [Complex.conj_mul', ← ofReal_pow, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
  rw [yfun, h, Real.log_pow]
  push_cast
  ring

/-- The algebraic identity behind the pseudo-hyperbolic distance. -/
theorem sq_norm_one_sub_conj_mul (a ζ : ℂ) :
    ‖1 - conj a * ζ‖ ^ 2 - ‖ζ - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
    conj_im, one_re, one_im]
  ring

/-- `exp (-yfun a ζ) = 1 - ρ²`, in logarithmic form. -/
theorem yfun_eq_neg_log {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) :
    yfun a ζ = -Real.log (1 - pseudoHyperbolicExpr ζ a ^ 2) := by
  have h0 : 0 < 1 - ‖a‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one ha
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hζ
  have h2 : 0 < ‖1 - conj a * ζ‖ ^ 2 := by
    have := norm_pos_iff.2 (one_sub_conj_mul_ne_zero ha hζ)
    positivity
  have h : 1 - pseudoHyperbolicExpr ζ a ^ 2
      = (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 - conj a * ζ‖ ^ 2 := by
    have h2' : ‖1 - conj a * ζ‖ ^ 2 ≠ 0 := h2.ne'
    rw [pseudoHyperbolicExpr_def, norm_div, div_pow, one_sub_div h2',
      sq_norm_one_sub_conj_mul a ζ]
  rw [h, Real.log_div (mul_pos h0 h1).ne' h2.ne', Real.log_mul h0.ne' h1.ne', yfun]
  ring

/-- The radial function is the distance of the disc up to `2 log 2`. -/
theorem yfun_bounds {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) :
    dd a ζ - 2 * Real.log 2 ≤ yfun a ζ ∧ yfun a ζ ≤ dd a ζ := by
  rw [yfun_eq_neg_log ha hζ, dd, TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_def]
  set p := pseudoHyperbolicExpr ζ a
  have h0 : 0 ≤ p := pseudoHyperbolicExpr_nonneg _ _
  have h1 : p < 1 := pseudoHyperbolicExpr_lt_one_of_norm_lt_one hζ ha
  have h2 : (0 : ℝ) < 1 - p := by linarith
  have h3 : (0 : ℝ) < 1 + p := by linarith
  have h4 : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
  rw [Real.artanh_eq_half_log ⟨by linarith, h1.le⟩, h4, Real.log_mul h2.ne' h3.ne',
    Real.log_div h3.ne' h2.ne']
  have h5 : 0 ≤ Real.log (1 + p) := Real.log_nonneg (by linarith)
  have h6 : Real.log (1 + p) ≤ Real.log 2 := Real.log_le_log h3 (by linarith)
  constructor <;> linarith

/-- The radial function is smooth in the disc. -/
theorem contDiffAt_yfun {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) {n : ℕ∞} :
    ContDiffAt ℝ n (yfun a) ζ := by
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hζ
  have h2 : ‖1 - conj a * ζ‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.2 (one_sub_conj_mul_ne_zero ha hζ))
  refine ContDiffAt.sub (ContDiffAt.add ?_ ?_) contDiffAt_const
  · exact ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log h1.ne').neg
  · exact ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).norm_sq ℝ).log h2

/-- The radial function has the area of the disc as Laplacian. -/
theorem laplacian_yfun {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) : Δ (yfun a) ζ = dens ζ := by
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hζ
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t ↦ -Real.log (1 - t) := ⟨_, rfl⟩
  have hd : ∀ t < (1 : ℝ), HasDerivAt F (1 - t)⁻¹ t := fun t ht ↦ by
    rw [hF]
    have := (((hasDerivAt_id t).const_sub 1).log (sub_pos.2 ht).ne').neg
    exact this.congr_deriv (by simp [neg_div])
  have ht1 : ‖ζ‖ ^ 2 < 1 := by linarith
  have hd2 : HasDerivAt (deriv F) ((1 - ‖ζ‖ ^ 2)⁻¹ ^ 2) (‖ζ‖ ^ 2) := by
    have h2 : deriv F =ᶠ[𝓝 (‖ζ‖ ^ 2)] fun t ↦ (1 - t)⁻¹ := by
      filter_upwards [Iio_mem_nhds ht1] with t ht
      exact (hd t ht).deriv
    have h3 := ((hasDerivAt_id (‖ζ‖ ^ 2)).const_sub 1).inv h1.ne'
    exact (h3.congr_deriv (by simp [inv_pow])).congr_of_eventuallyEq h2
  have hFc : ContDiffAt ℝ 2 F (‖ζ‖ ^ 2) := by
    rw [hF]
    exact ((contDiffAt_const.sub contDiffAt_id).log h1.ne').neg
  have hrad : ContDiffAt ℝ 2 (fun w : ℂ ↦ F (‖w‖ ^ 2)) ζ :=
    hFc.comp ζ (contDiff_norm_sq ℝ).contDiffAt
  have hg : AnalyticAt ℂ (fun w : ℂ ↦ 1 - conj a * w) ζ :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hH := hg.harmonicAt_log_norm (one_sub_conj_mul_ne_zero ha hζ)
  set G : ℂ → ℝ := (2 : ℝ) • fun w : ℂ ↦ Real.log ‖1 - conj a * w‖ with hG
  have hGc : ContDiffAt ℝ 2 G ζ := hH.1.const_smul (2 : ℝ)
  have hsum : yfun a = ((fun w : ℂ ↦ F (‖w‖ ^ 2)) + G) - fun _ ↦ Real.log (1 - ‖a‖ ^ 2) := by
    funext w
    simp [yfun, hF, hG, Real.log_pow]
  have hG0 : Δ G ζ = 0 := by
    rw [hG, InnerProductSpace.laplacian_smul _ hH.1, hH.2.self_of_nhds]
    simp
  have hF0 : Δ (fun w : ℂ ↦ F (‖w‖ ^ 2)) ζ = dens ζ := by
    rw [hFc.laplacian_comp_norm_sq, (hd _ ht1).deriv, hd2.deriv, Complex.finrank_real_complex,
      dens]
    have := h1.ne'
    push_cast
    field_simp
    ring
  have hfun : yfun a = fun w ↦ (F (‖w‖ ^ 2) + G w) + -Real.log (1 - ‖a‖ ^ 2) := by
    rw [hsum]
    funext w
    simp [sub_eq_add_neg]
  have h12 : ContDiffAt ℝ 2 ((fun w : ℂ ↦ F (‖w‖ ^ 2)) + G) ζ := hrad.add hGc
  have hsplit : yfun a = ((fun w : ℂ ↦ F (‖w‖ ^ 2)) + G) + fun _ ↦ -Real.log (1 - ‖a‖ ^ 2) := by
    rw [hfun]
    rfl
  rw [hsplit, h12.laplacian_add contDiffAt_const, hrad.laplacian_add hGc, hF0, hG0,
    InnerProductSpace.laplacian_const]
  simp

/-- The norm of the gradient of the radial function is bounded by the density of the metric. -/
theorem norm_fderiv_yfun_le {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) :
    ‖fderiv ℝ (yfun a) ζ‖ ≤ 2 / (1 - ‖ζ‖ ^ 2) := by
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hζ
  have hw := one_sub_conj_mul_ne_zero ha hζ
  have hw2 : ‖1 - conj a * ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hw)
  set w := 1 - conj a * ζ with hwdef
  have hA := (((hasStrictFDerivAt_norm_sq ζ).hasFDerivAt.const_sub 1).log h1.ne').neg
  have hL : HasFDerivAt (fun z : ℂ ↦ 1 - conj a * z)
      (-(conj a • ContinuousLinearMap.id ℝ ℂ)) ζ :=
    ((hasFDerivAt_id (𝕜 := ℝ) ζ).const_smul (conj a)).const_sub 1
  have hB := (hL.norm_sq).log hw2
  have h := (hA.add hB).sub_const (Real.log (1 - ‖a‖ ^ 2))
  have hfd := h.fderiv
  have hfun : yfun a = fun z ↦ (-Real.log (1 - ‖z‖ ^ 2) + Real.log (‖1 - conj a * z‖ ^ 2))
      - Real.log (1 - ‖a‖ ^ 2) := rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : fderiv ℝ (yfun a) ζ v = 2 * (v * (conj ζ - conj a) / ((1 - ‖ζ‖ ^ 2 : ℝ) * w)).re := by
    rw [hfun]
    refine (DFunLike.congr_fun hfd v).trans ?_
    simp only [add_apply, neg_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      Complex.inner, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, ← hwdef]
    have h2f : ∀ f : ℂ → ℝ, (2 * f) v = 2 * f v := fun _ ↦ rfl
    simp only [h2f, ContinuousLinearMap.comp_apply, neg_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, Complex.inner, smul_eq_mul]
    have h1' : ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
    have key : v * (conj ζ - conj a) / ((1 - ‖ζ‖ ^ 2 : ℝ) * w)
        = v * conj ζ / (1 - ‖ζ‖ ^ 2 : ℝ) + -(conj a * v) * conj w / (‖w‖ ^ 2 : ℝ) := by
      have hww : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
        rw [Complex.mul_conj']
        push_cast
        rfl
      have hcw : conj w ≠ 0 := (map_ne_zero _).2 hw
      have hζζ : ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) = 1 - ζ * conj ζ := by
        rw [Complex.mul_conj']
        push_cast
        rfl
      rw [hww, mul_div_mul_right _ _ hcw, div_add_div _ _ h1' hw]
      congr 1
      rw [hζζ, hwdef]
      ring
    rw [key, add_re, div_ofReal_re, div_ofReal_re]
    ring
  rw [hv, Real.norm_eq_abs, abs_mul, abs_two]
  refine (mul_le_mul_of_nonneg_left (abs_re_le_norm _) zero_le_two).trans ?_
  have hle : ‖conj ζ - conj a‖ ≤ ‖w‖ := by
    rw [← map_sub, Complex.norm_conj]
    have := pseudoHyperbolicExpr_lt_one_of_norm_lt_one hζ ha
    rw [pseudoHyperbolicExpr_def, norm_div, div_lt_one (norm_pos_iff.2 hw)] at this
    exact this.le
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.le]
  have : ‖v‖ * ‖conj ζ - conj a‖ / ((1 - ‖ζ‖ ^ 2) * ‖w‖) ≤ ‖v‖ / (1 - ‖ζ‖ ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos h1 hw0) h1]
    have := mul_le_mul_of_nonneg_left hle (mul_nonneg (norm_nonneg v) h1.le)
    nlinarith
  refine (mul_le_mul_of_nonneg_left this zero_le_two).trans (le_of_eq ?_)
  ring

/-- The closed pseudo-hyperbolic discs of radius less than `1` are compact. -/
theorem isCompact_pseudo_le {a : ℂ} (ha : ‖a‖ < 1) {ρ : ℝ} (hρ : ρ < 1) :
    IsCompact {ζ : ℂ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a ≤ ρ} := by
  have h : {ζ : ℂ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a ≤ ρ}
      = closedBall 0 1 ∩ {ζ | ‖ζ - a‖ ≤ ρ * ‖1 - conj a * ζ‖} := by
    ext ζ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff]
    have key : ‖ζ‖ < 1 → (pseudoHyperbolicExpr ζ a ≤ ρ ↔ ‖ζ - a‖ ≤ ρ * ‖1 - conj a * ζ‖) :=
      fun hζ ↦ by
        rw [pseudoHyperbolicExpr_def, norm_div,
          div_le_iff₀ (norm_pos_iff.2 (one_sub_conj_mul_ne_zero ha hζ))]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, (key h1).1 h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    have h3 : ‖ζ‖ < 1 := by
      refine h1.lt_of_ne fun h4 ↦ ?_
      have h5 := sq_norm_one_sub_conj_mul a ζ
      rw [h4, one_pow, sub_self, mul_zero, sub_eq_zero,
        sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h5
      have h6 : 0 < ‖1 - conj a * ζ‖ := by
        refine norm_pos_iff.2 (sub_ne_zero.2 fun h7 ↦ ?_)
        have h8 := congrArg norm h7
        rw [norm_one, norm_mul, Complex.norm_conj, h4, mul_one] at h8
        linarith
      rw [← h5] at h2
      nlinarith
    exact ⟨h3, (key h3).2 h2⟩
  rw [h]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_le (by fun_prop) (by fun_prop))

/-! ### Primitives of smooth functions -/

/-- The primitive of a smooth function which vanishes at `0` is smooth. -/
theorem hasDerivAt_primitive {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, f u) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The primitive of a smooth function is smooth. -/
theorem contDiff_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∫ u in (0 : ℝ)..x, f u) := by
  have h := hasDerivAt_primitive hf.continuous
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (h x).differentiableAt, ?_⟩
  rw [show deriv (fun x ↦ ∫ u in (0 : ℝ)..x, f u) = f from funext fun x ↦ (h x).deriv]
  exact hf

/-- A function which is smooth near a compact set and vanishes outside it is smooth. -/
theorem contDiff_of_eq_zero {E : ℂ → ℝ} {W K : Set ℂ} (hK : IsCompact K)
    (hKW : K ⊆ W) (hE : ∀ ζ ∈ W, ContDiffAt ℝ (⊤ : ℕ∞) E ζ) (h0 : ∀ ζ ∉ K, E ζ = 0) :
    ContDiff ℝ (⊤ : ℕ∞) E ∧ HasCompactSupport E ∧ tsupport E ⊆ K := by
  have hs : tsupport E ⊆ K :=
    closure_minimal (fun ζ hζ ↦ by_contra fun h ↦ hζ (h0 ζ h)) hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun ζ ↦ ?_, hK.of_isClosed_subset (isClosed_tsupport E) hs, hs⟩
  by_cases hζ : ζ ∈ W
  · exact hE ζ hζ
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h ↦ hζ (hKW h)] with w hw
    exact h0 w hw

/-! ### The Green function read in a collar -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

/-- The annulus of the collar `i` which lies in the surface. -/
def ann (i : Fin S.numEnds) : Set ℂ := {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1}

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The annulus is open. -/
theorem isOpen_ann (i : Fin S.numEnds) : IsOpen (ann S i) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The annulus lies in the target of the collar. -/
theorem ann_subset_target (i : Fin S.numEnds) : ann S i ⊆ (S.collar i).target := fun ζ hζ ↦ by
  rw [S.collar_target i]
  have hi := S.inner_mem i
  exact ⟨hζ.1, hζ.2.trans ((one_lt_inv₀ hi.1).2 hi.2)⟩

/-- The Green function of `V` in the coordinate of the collar `i`, extended by `0` off the
annulus. -/
noncomputable def gcol (V : Set X) (z : X) (i : Fin S.numEnds) : ℂ → ℝ :=
  (ann S i).indicator (green V z ∘ (S.collar i).symm)

include hH

omit [MeasurableSpace X] [BorelSpace X] in
/-- The Green function is nonnegative everywhere. -/
theorem green_nonneg_all {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V)
    (w : X) : 0 ≤ green V z w := by
  rcases eq_or_ne w z with rfl | h
  · exact (green_self hz).ge
  · exact (green_nonneg_mono S hH hV hVS hz).1 w h

omit [MeasurableSpace X] [BorelSpace X] in
/-- The Green function increases with the set, at every point. -/
theorem green_le_green_all {V V' : Set X} (hV : IsOpen V) (hV' : IsOpen V') (h : V ⊆ V')
    (hV'S : V' ⊆ S.carrier) {z : X} (hz : z ∈ V) (w : X) : green V z w ≤ green V' z w := by
  rcases eq_or_ne w z with rfl | hw
  · rw [green_self hz, green_self (h hz)]
  · exact (green_nonneg_mono S hH hV (h.trans hV'S) hz).2.2 V' hV' h hV'S w hw

omit [MeasurableSpace X] [BorelSpace X] in
/-- The reading of the Green function is nonnegative. -/
theorem gcol_nonneg {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V)
    (i : Fin S.numEnds) (ζ : ℂ) : 0 ≤ gcol S V z i ζ :=
  indicator_nonneg (fun _ _ ↦ green_nonneg_all S hH hV hVS hz _) ζ

omit [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] hH in
/-- The reading of the Green function vanishes at the points which are not in the set. -/
theorem gcol_eq_zero {V : Set X} {z : X} (i : Fin S.numEnds) {ζ : ℂ}
    (h : (S.collar i).symm ζ ∉ V) : gcol S V z i ζ = 0 := by
  unfold gcol
  by_cases hζ : ζ ∈ ann S i
  · rw [indicator_of_mem hζ]
    exact green_eq_zero h
  · rw [indicator_of_notMem hζ]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The reading of the Green function is measurable. -/
theorem measurable_gcol {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V)
    (i : Fin S.numEnds) : Measurable (gcol S V z i) := by
  classical
  have : HasFunction V := by
    obtain ⟨H, W, M, hW, hAW, hd, hM, hc⟩ := hH
    have h : V ⊆ closure S.carrier := hVS.trans subset_closure
    exact ⟨H, W, M, hW, h.trans hAW, hd, fun x hx ↦ hM x (h hx), hc⟩
  have : V ≠ univ := by
    intro h
    set i : Fin S.numEnds := ⟨0, S.numEnds_pos⟩
    have hi := S.inner_mem i
    have h1 : (1 : ℂ) ∈ (S.collar i).target := by
      rw [S.collar_target i]
      refine ⟨by simpa using hi.2, ?_⟩
      simpa using (one_lt_inv₀ hi.1).2 hi.2
    have h2 := (S.mem_carrier_iff i _ ((S.collar i).map_target h1)).1 (hVS (h ▸ mem_univ _))
    rw [(S.collar i).right_inv h1] at h2
    simp at h2
  have : S.collar i ∈ charts X := S.collar_mem i
  have hm : Measurable (((S.collar i).target \ {S.collar i z}).indicator
      (green V z ∘ (S.collar i).symm)) := by
    apply measurable_green (e := S.collar i) hV <;> assumption
  set f := ((S.collar i).target \ {S.collar i z}).indicator (green V z ∘ (S.collar i).symm)
  have h : gcol S V z i = fun ζ ↦ if ζ = S.collar i z then gcol S V z i (S.collar i z)
      else (ann S i).indicator f ζ := by
    funext ζ
    split_ifs with hζ
    · rw [hζ]
    · unfold gcol
      by_cases h : ζ ∈ ann S i
      · rw [indicator_of_mem h, indicator_of_mem h]
        exact (indicator_of_mem (show ζ ∈ (S.collar i).target \ {S.collar i z} from
          ⟨ann_subset_target S i h, hζ⟩) _).symm
      · rw [indicator_of_notMem h, indicator_of_notMem h]
  rw [h]
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (hm.indicator (isOpen_ann S i).measurableSet)

omit [MeasurableSpace X] [BorelSpace X] in
/-- The reading of the Green function is locally integrable in the annulus. -/
theorem locallyIntegrableOn_gcol {V : Set X} (hV : IsOpen V) (hVS : closure V ⊆ S.carrier)
    {z : X} (hz : z ∈ V) (i : Fin S.numEnds) : LocallyIntegrableOn (gcol S V z i) (ann S i) := by
  have : V ≠ univ := by
    intro h
    set i : Fin S.numEnds := ⟨0, S.numEnds_pos⟩
    have hi := S.inner_mem i
    have h1 : (1 : ℂ) ∈ (S.collar i).target := by
      rw [S.collar_target i]
      refine ⟨by simpa using hi.2, ?_⟩
      simpa using (one_lt_inv₀ hi.1).2 hi.2
    have h2 := (S.mem_carrier_iff i _ ((S.collar i).map_target h1)).1
      (hVS (subset_closure (h ▸ mem_univ _)))
    rw [(S.collar i).right_inv h1] at h2
    simp at h2
  have : HasFunction (closure V) := by
    obtain ⟨H, W, M, hW, hAW, hd, hM, hc⟩ := hH
    have h : closure V ⊆ closure S.carrier := hVS.trans subset_closure
    exact ⟨H, W, M, hW, h.trans hAW, hd, fun x hx ↦ hM x (h hx), hc⟩
  have : S.collar i ∈ charts X := S.collar_mem i
  have h : LocallyIntegrableOn (green V z ∘ (S.collar i).symm) (S.collar i).target := by
    apply locallyIntegrableOn_green hV <;> assumption
  refine (locallyIntegrableOn_iff (isOpen_ann S i).isLocallyClosed).2 fun L hL hLc ↦ ?_
  refine (h.integrableOn_compact_subset (hL.trans (ann_subset_target S i)) hLc).congr_fun
    (fun ζ hζ ↦ ?_) hLc.measurableSet
  exact (indicator_of_mem (hL hζ) (f := green V z ∘ (S.collar i).symm)).symm

omit [MeasurableSpace X] [BorelSpace X] in
/-- The product of the Green function with the Laplacian of a test function of the annulus. -/
theorem integrable_gcol_mul_laplacian {V : Set X} (hV : IsOpen V) (hVS : closure V ⊆ S.carrier)
    {z : X} (hz : z ∈ V) (i : Fin S.numEnds) {E : ℂ → ℝ} (hE : ContDiff ℝ (⊤ : ℕ∞) E)
    (hc : HasCompactSupport E) (hs : tsupport E ⊆ ann S i) :
    Integrable fun ζ ↦ gcol S V z i ζ * Δ E ζ := by
  have h2 : ContDiff ℝ 2 E := hE.of_le (WithTop.coe_le_coe.2 le_top)
  have h := (locallyIntegrableOn_gcol S hH hV hVS hz i).integrableOn_compact_subset hs hc
  have h' : IntegrableOn (fun ζ ↦ gcol S V z i ζ * Δ E ζ) (tsupport E) :=
    h.mul_continuousOn h2.continuous_laplacian.continuousOn hc
  refine h'.integrable_of_forall_notMem_eq_zero fun ζ hζ ↦ ?_
  rw [TauCeti.laplacian_of_notMem_tsupport hζ, mul_zero]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The weak equation of the Green function, for its reading in the collar. -/
theorem integral_gcol_laplacian {V : Set X} (hV : IsOpen V) (hVS : closure V ⊆ S.carrier)
    {z : X} (hz : z ∈ V) (i : Fin S.numEnds) {E : ℂ → ℝ} (hE : ContDiff ℝ (⊤ : ℕ∞) E)
    (hc : HasCompactSupport E) (hs : tsupport E ⊆ ann S i) :
    ((∀ ζ, 0 ≤ E ζ) → -∫ ζ, gcol S V z i ζ * Δ E ζ ≤
      2 * Real.pi * (S.collar i).source.indicator (E ∘ S.collar i) z) ∧
    (tsupport E ⊆ S.collar i '' ((S.collar i).source ∩ V) →
      -∫ ζ, gcol S V z i ζ * Δ E ζ =
        2 * Real.pi * (S.collar i).source.indicator (E ∘ S.collar i) z) := by
  have h : (fun ζ ↦ gcol S V z i ζ * Δ E ζ)
      = fun ζ ↦ green V z ((S.collar i).symm ζ) * Δ E ζ := by
    funext ζ
    by_cases hζ : ζ ∈ ann S i
    · rw [gcol, indicator_of_mem hζ, Function.comp_apply]
    · rw [TauCeti.laplacian_of_notMem_tsupport fun h ↦ hζ (hs h), mul_zero, mul_zero]
  rw [h]
  exact green_weak_equation S hH hV hVS hz i hE hc hs

omit hH [PreconnectedSpace X] [T2Space X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The integral of the reading of the Green function for the measure of the collar is the
integral on the surface. -/
theorem setLIntegral_gcol_push {V : Set X} {z : X} (i : Fin S.numEnds)
    (hm : Measurable (gcol S V z i)) {t : ℝ} (ht : S.inner i < t) (A : Measure X) {F : Set ℂ}
    (hF : MeasurableSet F) :
    ∫⁻ ζ in F, ENNReal.ofReal (gcol S V z i ζ) ∂(S.push i t A) =
      ∫⁻ x in S.funnel i t ∩ S.collar i ⁻¹' F, ENNReal.ofReal (green V z x) ∂A := by
  have hfo : MeasurableSet (S.funnel i t) := (FiniteSurface.isOpen_funnel t).measurableSet
  have haem : AEMeasurable (S.collar i) (A.restrict (S.funnel i t)) :=
    ((S.collar i).continuousOn.mono fun x (hx : x ∈ S.funnel i t) ↦ hx.1).aemeasurable hfo
  have hset : MeasurableSet (S.funnel i t ∩ S.collar i ⁻¹' F) := by
    have h : S.funnel i t ∩ S.collar i ⁻¹' F
        = S.funnel i t ∩ ((S.collar i).source ∩ S.collar i ⁻¹' F) := by
      ext x
      exact ⟨fun h ↦ ⟨h.1, h.1.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    rw [h]
    exact hfo.inter (measurableSet_source_inter_preimage (S.collar i) hF)
  rw [← lintegral_indicator hF, FiniteSurface.push,
    lintegral_map' (hm.ennreal_ofReal.indicator hF).aemeasurable haem,
    ← lintegral_indicator hset, ← lintegral_indicator hfo]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ S.funnel i t
  · have hann : S.collar i x ∈ ann S i := ⟨ht.trans hx.2.1, hx.2.2⟩
    have hg : gcol S V z i (S.collar i x) = green V z x := by
      rw [gcol, indicator_of_mem hann, Function.comp_apply, (S.collar i).left_inv hx.1]
    rw [indicator_of_mem hx]
    by_cases hxF : S.collar i x ∈ F
    · rw [indicator_of_mem hxF, indicator_of_mem (show x ∈ S.funnel i t ∩ S.collar i ⁻¹' F from
        ⟨hx, hxF⟩), hg]
    · have h : x ∉ S.funnel i t ∩ S.collar i ⁻¹' F := fun h ↦ hxF h.2
      rw [indicator_of_notMem hxF, indicator_of_notMem h]
  · have h : x ∉ S.funnel i t ∩ S.collar i ⁻¹' F := fun h ↦ hx h.1
    rw [indicator_of_notMem hx, indicator_of_notMem h]

omit hH [PreconnectedSpace X] [T2Space X] [IsManifold 𝓘(ℂ) 1 X] in
/-- Comparison of the integral of the Green function for the area of the disc with the integral on
the surface. -/
theorem setLIntegral_gcol_le {V : Set X} {z : X} (i : Fin S.numEnds)
    (hm : Measurable (gcol S V z i)) {t : ℝ} (ht : S.inner i < t) {A : Measure X} {B : ℝ≥0}
    (hB : 0 < B) (hAB : B⁻¹ • areaDisc.restrict {ζ | t < ‖ζ‖} ≤ S.push i t A) {F : Set ℂ}
    (hF : MeasurableSet F) (hFt : F ⊆ {ζ | t < ‖ζ‖}) :
    ∫⁻ ζ in F, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc ≤
      B * ∫⁻ x in S.funnel i t ∩ S.collar i ⁻¹' F, ENNReal.ofReal (green V z x) ∂A := by
  have h := lintegral_mono' (Measure.restrict_mono (subset_refl F) hAB)
    (le_refl fun ζ ↦ ENNReal.ofReal (gcol S V z i ζ))
  rw [setLIntegral_gcol_push S i hm ht A hF, Measure.restrict_smul, Measure.restrict_restrict hF,
    inter_eq_left.2 hFt] at h
  replace h : ((B⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ ζ in F, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc ≤
      ∫⁻ x in S.funnel i t ∩ S.collar i ⁻¹' F, ENNReal.ofReal (green V z x) ∂A := by
    rwa [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul] at h
  have h' := mul_le_mul_right h (B : ℝ≥0∞)
  rwa [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hB.ne', ENNReal.coe_one, one_mul] at h'

omit hH [PreconnectedSpace X] [T2Space X] [IsManifold 𝓘(ℂ) 1 X] in
/-- Comparison of the integral of the Green function on the surface with that for the area of the
disc. -/
theorem setLIntegral_funnel_le {V : Set X} {z : X} (i : Fin S.numEnds)
    (hm : Measurable (gcol S V z i)) {t : ℝ} (ht : S.inner i < t) {A : Measure X} {B : ℝ≥0}
    (hAB : S.push i t A ≤ B • areaDisc.restrict {ζ | t < ‖ζ‖}) {F : Set ℂ}
    (hF : MeasurableSet F) (hFt : F ⊆ {ζ | t < ‖ζ‖}) :
    ∫⁻ x in S.funnel i t ∩ S.collar i ⁻¹' F, ENNReal.ofReal (green V z x) ∂A ≤
      B * ∫⁻ ζ in F, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc := by
  have h := lintegral_mono' (Measure.restrict_mono (subset_refl F) hAB)
    (le_refl fun ζ ↦ ENNReal.ofReal (gcol S V z i ζ))
  rw [setLIntegral_gcol_push S i hm ht A hF, Measure.restrict_smul, Measure.restrict_restrict hF,
    inter_eq_left.2 hFt] at h
  rwa [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul] at h

omit hH [PreconnectedSpace X] [T2Space X] [IsManifold 𝓘(ℂ) 1 X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The Green function vanishes off its set, so its integral on any set is at most the integral on
the set. -/
theorem setLIntegral_green_le_self [MeasurableSpace X] {V : Set X} (hV : MeasurableSet V) {z : X}
    (s : Set X) (A : Measure X) :
    ∫⁻ x in s, ENNReal.ofReal (green V z x) ∂A ≤ ∫⁻ x in V, ENNReal.ofReal (green V z x) ∂A := by
  refine (setLIntegral_le_lintegral s _).trans_eq ?_
  rw [← lintegral_indicator hV]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, green_eq_zero hx, ENNReal.ofReal_zero]

include hS

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The hyperbolic discs of the surface are open and relatively compact in it. -/
theorem disc_props {z : X} (hz : z ∈ S.carrier) {r : ℝ} (hr : 0 < r) :
    IsOpen (hypDisc S.carrier z r) ∧ hypDisc S.carrier z r ⊆ S.carrier ∧
      closure (hypDisc S.carrier z r) ⊆ S.carrier ∧ z ∈ hypDisc S.carrier z r := by
  obtain ⟨L, hLS, hL, h⟩ := exists_isCompact_hypDisc_subset S hS hH isCompact_singleton
    (singleton_subset_iff.2 hz) r
  refine ⟨isOpen_hypDisc S.isOpen_carrier hH z r, fun w hw ↦ hw.1,
    (closure_minimal (h z rfl) hL.isClosed).trans hLS, hz, ?_⟩
  rw [hypEDist_self]
  exact ENNReal.ofReal_pos.2 hr

omit hS [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A point at real distance less than `r` belongs to the disc. -/
theorem mem_hypDisc_of_dS_lt {z w : X} (hz : z ∈ S.carrier) (hw : w ∈ S.carrier) {r : ℝ}
    (h : dS S z w < r) : w ∈ hypDisc S.carrier z r := by
  refine ⟨hw, ?_⟩
  rw [← ENNReal.ofReal_toReal ((dS_finite_continuous_triangle S hH).1 z hz w hw)]
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt h)).2 h

omit hS [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The points of the disc are at real distance less than `r`. -/
theorem dS_lt_of_mem_hypDisc {z w : X} (hz : z ∈ S.carrier) {r : ℝ}
    (h : w ∈ hypDisc S.carrier z r) : dS S z w < r := by
  have hfin := (dS_finite_continuous_triangle S hH).1 z hz w h.1
  have hr : 0 < r := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le h.2)
  have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 h.2
  rwa [ENNReal.toReal_ofReal hr.le] at this

omit hS [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The part of a disc at distance at least `ρ` from the centre is measurable. -/
theorem measurableSet_far [MeasurableSpace X] [BorelSpace X] {z : X} {r ρ : ℝ} :
    MeasurableSet {w ∈ hypDisc S.carrier z r | ENNReal.ofReal ρ ≤ hypEDist S.carrier z w} := by
  have h : {w ∈ hypDisc S.carrier z r | ENNReal.ofReal ρ ≤ hypEDist S.carrier z w}
      = hypDisc S.carrier z r \ hypDisc S.carrier z ρ := by
    ext w
    refine ⟨fun h ↦ ⟨h.1, fun h' ↦ not_lt.2 h.2 h'.2⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    exact not_lt.1 fun h' ↦ h.2 ⟨h.1.1, h'⟩
  rw [h]
  exact (isOpen_hypDisc S.isOpen_carrier hH z _).measurableSet.diff
    (isOpen_hypDisc S.isOpen_carrier hH z _).measurableSet

end FRS.Density
