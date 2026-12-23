/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Jensen
public import FiniteRiemannSurfaces.Disc.Tools
public import FiniteRiemannSurfaces.Norms

/-!
# Local estimates in the disc: local phases, peak functions, Lipschitz bound (blueprint M13)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS.Disc

/-! ### The hyperbolic distance and the automorphisms of the disc -/

/-- The distance `dd` through the automorphism which exchanges `0` and `a`. -/
theorem dd_eq_artanh (z a : ℂ) : dd z a = 2 * Real.artanh ‖discInvolution a z‖ := by
  rw [dd, TauCeti.hyperbolicDist_def, norm_discInvolution]

/-- The distance `dd` is nonnegative. -/
theorem dd_nonneg (z w : ℂ) : 0 ≤ dd z w := by
  rw [dd_eq_artanh]
  exact mul_nonneg zero_le_two (Real.artanh_nonneg (norm_nonneg _))

/-- The modulus of `discInvolution a z` is `tanh (dd z a / 2)`. -/
theorem norm_discInvolution_eq_tanh {z a : ℂ} (hz : z ∈ 𝔻) (ha : a ∈ 𝔻) :
    ‖discInvolution a z‖ = Real.tanh (dd z a / 2) := by
  have h := mem_ball_zero_iff.1 (mapsTo_discInvolution (mem_ball_zero_iff.1 ha) hz)
  rw [dd_eq_artanh, mul_div_cancel_left₀ _ two_ne_zero,
    Real.tanh_artanh ⟨by linarith [norm_nonneg (discInvolution a z)], h⟩]

/-- A disc for `dd` in terms of the automorphism which exchanges `0` and its centre. -/
theorem dd_lt_iff {z a : ℂ} (hz : z ∈ 𝔻) (ha : a ∈ 𝔻) (r : ℝ) :
    dd z a < r ↔ ‖discInvolution a z‖ < Real.tanh (r / 2) := by
  rw [norm_discInvolution_eq_tanh hz ha]
  have h : StrictMono Real.tanh := fun x y hxy ↦ by
    by_contra h
    rw [not_lt] at h
    have := Real.artanh_le_artanh (Real.neg_one_lt_tanh y) (Real.tanh_lt_one x) h
    rw [Real.artanh_tanh, Real.artanh_tanh] at this
    exact absurd hxy (not_lt.2 this)
  rw [h.lt_iff_lt]
  constructor <;> intro <;> linarith

/-- The discs for `dd` are open. -/
theorem isOpen_disc_dd {a : ℂ} (ha : a ∈ 𝔻) (r : ℝ) : IsOpen (𝔻 ∩ {z | dd z a < r}) := by
  have h : 𝔻 ∩ {z | dd z a < r} =
      𝔻 ∩ (fun z ↦ ‖discInvolution a z‖) ⁻¹' Iio (Real.tanh (r / 2)) := by
    ext z
    exact and_congr_right fun hz ↦ dd_lt_iff hz ha r
  rw [h]
  exact (differentiableOn_discInvolution (mem_ball_zero_iff.1 ha)).continuousOn.norm
    |>.isOpen_inter_preimage isOpen_ball isOpen_Iio

/-- At distance at most `1/2` (pseudohyperbolic) the quantities `1 - ‖z‖²` are comparable. -/
theorem one_sub_sq_le_three_mul {a w : ℂ} (ha : a ∈ 𝔻) (hw : w ∈ 𝔻)
    (h : ‖discInvolution a w‖ ≤ 1 / 2) :
    1 - ‖w‖ ^ 2 ≤ 3 * (1 - ‖a‖ ^ 2) ∧ 1 - ‖a‖ ^ 2 ≤ 3 * (1 - ‖w‖ ^ 2) := by
  have ha1 := mem_ball_zero_iff.1 ha
  have hw1 := mem_ball_zero_iff.1 hw
  rw [norm_discInvolution] at h
  have h1 := one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le ha1 hw1 (t := 1 / 2)
    (by norm_num) h
  have h2 := one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le hw1 ha1 (t := 1 / 2)
    (by norm_num) (TauCeti.pseudoHyperbolicExpr_comm a w ▸ h)
  rw [show (1 + 1 / 2 : ℝ) / (1 - 1 / 2) = 3 by norm_num] at h1 h2
  exact ⟨h1, h2⟩

/-- `1 - ‖z‖²` is positive in the disc. -/
theorem one_sub_sq_pos {z : ℂ} (hz : z ∈ 𝔻) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)

/-! ### The measure `dm1` -/

/-- `dm1` has density `1 - ‖z‖²` with respect to the hyperbolic area. -/
theorem dm1_eq_withDensity :
    dm1 = hyperbolicArea.withDensity fun z ↦ ENNReal.ofReal (1 - ‖z‖ ^ 2) := by
  rw [dm1, hyperbolicArea, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have h := one_sub_sq_pos hz
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp

/-- `dm1` is absolutely continuous with respect to the Lebesgue measure of the disc. -/
theorem dm1_absolutelyContinuous : dm1 ≪ volume.restrict 𝔻 :=
  withDensity_absolutelyContinuous _ _

/-- The Lebesgue measure of the disc is absolutely continuous with respect to `dm1`. -/
theorem absolutelyContinuous_dm1 : volume.restrict 𝔻 ≪ dm1 := by
  refine withDensity_absolutelyContinuous' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  have := one_sub_sq_pos hw
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  positivity

/-- For continuous data the `L^∞` norm for `dm1` is the sup norm. -/
theorem eLpNorm_top_wt {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {f : ℂ → ℂ} (hf : ContinuousOn f 𝔻) :
    eLpNorm (wt φ f) ∞ dm1 = supNorm 𝔻 φ f := by
  refine eLpNorm_top_eq_supNorm_of_isOpen isOpen_ball hφ
    (dm1_absolutelyContinuous ?_) (fun U hU hUo hne h0 ↦ ?_) hf
  · rw [Measure.restrict_apply measurableSet_ball.compl, compl_inter_self, measure_empty]
  · have h := absolutelyContinuous_dm1 h0
    rw [Measure.restrict_apply hUo.measurableSet, inter_eq_self_of_subset_left hU] at h
    exact (hUo.measure_pos volume hne).ne' h

/-- `wt φ f` is continuous on a set where `φ` and `f` are. -/
theorem continuousOn_wt {φ : ℂ → ℝ} {f : ℂ → ℂ} {s : Set ℂ} (hφ : ContinuousOn φ s)
    (hf : ContinuousOn f s) : ContinuousOn (wt φ f) s :=
  hf.mul (continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg))

/-- The norm of `wt φ f` at a point. -/
theorem norm_wt (φ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ‖wt φ f z‖ = ‖f z‖ * Real.exp (-φ z) := by
  rw [wt, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- The disc of pseudohyperbolic radius `1/2` around `a` has `dm1` measure at most a constant
times `1 - ‖a‖²`. -/
theorem dm1_disc_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ 𝔻,
    dm1 {w | w ∈ 𝔻 ∧ ‖discInvolution a w‖ ≤ 1 / 2} ≤ ENNReal.ofReal (M * (1 - ‖a‖ ^ 2)) := by
  refine ⟨3 * (Real.pi * Real.sinh 1 ^ 2), by positivity, fun a ha ↦ ?_⟩
  have ha1 := mem_ball_zero_iff.1 ha
  set D := {w | w ∈ 𝔻 ∧ ‖discInvolution a w‖ ≤ 1 / 2}
  have hDm : MeasurableSet D := by
    have : Measurable (discInvolution a) := by unfold discInvolution; fun_prop
    exact measurableSet_ball.inter (measurableSet_le this.norm measurable_const)
  have hsub : D ⊆ {w ∈ ball (0 : ℂ) 1 | TauCeti.hyperbolicDist w a < 1} := by
    refine fun w hw ↦ ⟨hw.1, ?_⟩
    have h2 : dd w a < 2 := by
      rw [dd_lt_iff hw.1 ha, div_self two_ne_zero]
      refine hw.2.trans_lt ?_
      rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
      have h1 := Real.exp_one_gt_d9
      have h3 : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-1)]
    rw [dd] at h2
    linarith
  have hA : hyperbolicArea D ≤ ENNReal.ofReal (Real.pi * Real.sinh 1 ^ 2) :=
    (measure_mono hsub).trans (hyperbolicArea_setOf_hyperbolicDist_lt ha1 zero_le_one).le
  have h1 := one_sub_sq_pos ha
  calc dm1 D = ∫⁻ w in D, ENNReal.ofReal (1 - ‖w‖ ^ 2) ∂hyperbolicArea := by
        rw [dm1_eq_withDensity, withDensity_apply _ hDm]
    _ ≤ ∫⁻ _ in D, ENNReal.ofReal (3 * (1 - ‖a‖ ^ 2)) ∂hyperbolicArea :=
        setLIntegral_mono measurable_const fun w hw ↦
          ENNReal.ofReal_le_ofReal (one_sub_sq_le_three_mul ha hw.1 hw.2).1
    _ ≤ ENNReal.ofReal (3 * (1 - ‖a‖ ^ 2)) * ENNReal.ofReal (Real.pi * Real.sinh 1 ^ 2) := by
        rw [setLIntegral_const]
        exact mul_le_mul_right hA _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-! ### Local phases -/

/-- On a smaller disc a measure with `μ ≤ C • areaDisc` is bounded by a multiple of the
Lebesgue measure, with a constant which depends only on `C` and the radius. -/
private theorem exists_restrict_le_volume (C : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    ∃ M : ℝ≥0, ∀ μ : Measure ℂ, μ ≤ C • areaDisc → μ.restrict (ball 0 t) ≤ M • volume := by
  refine ⟨C * 4 * ((1 - t ^ 2)⁻¹ ^ 2).toNNReal, fun μ hC ↦ ?_⟩
  have hsub : ball (0 : ℂ) t ⊆ ball 0 1 := ball_subset_ball ht1.le
  have h1 : hyperbolicArea.restrict (ball 0 t) ≤
      ENNReal.ofReal ((1 - t ^ 2)⁻¹ ^ 2) • volume := by
    rw [hyperbolicArea, restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict_of_subset hsub]
    refine (withDensity_mono (g := fun _ ↦ ENNReal.ofReal ((1 - t ^ 2)⁻¹ ^ 2))
      ((ae_restrict_mem measurableSet_ball).mono fun w hw ↦ ?_)).trans ?_
    · have hw' := mem_ball_zero_iff.1 hw
      have h0 : 0 < 1 - t ^ 2 := by nlinarith
      have h2 : ‖w‖ ^ 2 ≤ t ^ 2 := by gcongr
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) ?_ 2)
      exact inv_anti₀ h0 (by linarith)
    · rw [withDensity_const]
      exact Measure.le_iff'.2 fun s ↦ mul_le_mul_right (Measure.restrict_le_self s) _
  refine Measure.le_iff.2 fun s _ ↦ ?_
  have h2 : μ.restrict (ball 0 t) s ≤ (C • areaDisc).restrict (ball 0 t) s :=
    Measure.restrict_mono subset_rfl hC s
  refine h2.trans ?_
  rw [Measure.restrict_smul, areaDisc, Measure.restrict_smul]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine (mul_le_mul_right (mul_le_mul_right (h1 s) _) _).trans_eq ?_
  simp only [smul_apply, smul_eq_mul, ENNReal.coe_mul, ENNReal.ofReal]
  ring

/-- In the discs of radius `r` a weight is the real part of a holomorphic function up to a bounded
error. -/
theorem exists_local_phase (C : ℝ≥0) (r : ℝ) : ∃ A : ℝ, ∀ c φ μ, IsDW c C φ μ → ∀ a ∈ 𝔻,
    ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H (𝔻 ∩ {z | dd z a < r}) ∧ ∀ z ∈ 𝔻, dd z a < r → |(H z).re - φ z| ≤ A := by
  set t : ℝ := max (Real.tanh (r / 2)) 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : t < 1 := max_lt (Real.tanh_lt_one _) one_pos
  obtain ⟨M, hM⟩ := exists_restrict_le_volume C ht0 ht1
  refine ⟨M * t ^ 2, fun c φ μ h a ha ↦ ?_⟩
  have ha1 := mem_ball_zero_iff.1 ha
  have h' := isDW_comp h ha
  obtain ⟨g, hg, happ, -⟩ := h'.weight.exists_differentiableOn_re_approx_of_le_smul
    (a := 0) (R := t) (ball_subset_ball ht1.le) (hM _ h'.upper)
  have hmaps : ∀ z ∈ 𝔻, dd z a < r → discInvolution a z ∈ ball (0 : ℂ) t := fun z hz hr ↦ by
    rw [mem_ball_zero_iff]
    exact ((dd_lt_iff hz ha r).1 hr).trans_le (le_max_left _ _)
  refine ⟨fun z ↦ g (discInvolution a z), ?_, fun z hz hr ↦ ?_⟩
  · exact hg.comp ((differentiableOn_discInvolution ha1).mono inter_subset_left)
      fun z hz ↦ hmaps z hz.1 hz.2
  · have h1 := happ _ (hmaps z hz hr)
    rw [Function.comp_apply, discInvolution_discInvolution ha1 (mem_ball_zero_iff.1 hz).le] at h1
    rw [abs_le]
    have : 0 ≤ (M : ℝ) * t ^ 2 := by positivity
    constructor <;> linarith [h1.1, h1.2]

/-! ### Peak functions -/

/-- The radial profile of the cut-off of C9. -/
private noncomputable def bump (x : ℝ) : ℝ := Real.smoothTransition (2 - 8 * x)

/-- The profile is smooth. -/
private theorem contDiff_bump : ContDiff ℝ (⊤ : ℕ∞) bump :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- A bound for the derivative of the profile. -/
private theorem exists_bound_deriv_bump : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1,
    ‖deriv bump x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_bump.continuous_deriv (by exact_mod_cast le_top)).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩

/-- The `∂̄` of a radial function of a holomorphic function. -/
private theorem norm_dbar_bump_le {h : ℂ → ℂ} {w : ℂ} (hh : DifferentiableAt ℂ h w) :
    ‖dbar (fun v ↦ (bump (‖h v‖ ^ 2) : ℂ)) w‖ ≤
      ‖deriv bump (‖h w‖ ^ 2)‖ * (2 * ‖h w‖ * ‖deriv h w‖) := by
  have hd := hh.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h1 := hd.norm_sq
  have h2 := ((contDiff_bump.differentiable (by simp)) (‖h w‖ ^ 2)).hasDerivAt
  have h3 := ofRealCLM.hasFDerivAt.comp w (h2.comp_hasFDerivAt w h1)
  have h4 : HasFDerivAt (fun v ↦ (bump (‖h v‖ ^ 2) : ℂ)) _ w := h3
  have h5 : ∀ v : ℂ, ‖v‖ = 1 → ‖fderiv ℝ (fun v ↦ (bump (‖h v‖ ^ 2) : ℂ)) w v‖ ≤
      ‖deriv bump (‖h w‖ ^ 2)‖ * (2 * ‖h w‖ * ‖deriv h w‖) := by
    intro v hv
    rw [h4.fderiv]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ofRealCLM_apply,
      Complex.norm_real, smul_eq_mul, norm_mul, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Real.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := norm_inner_le_norm (𝕜 := ℝ) (h w) (v * deriv h w)
    rw [norm_mul, hv, one_mul] at this
    linarith
  have h6 := h5 1 (by simp)
  have h7 := h5 I (by simp)
  rw [dbar, norm_mul]
  have h8 := norm_add_le (fderiv ℝ (fun v ↦ (bump (‖h v‖ ^ 2) : ℂ)) w 1)
    (I * fderiv ℝ (fun v ↦ (bump (‖h v‖ ^ 2) : ℂ)) w I)
  rw [norm_mul I, norm_I, one_mul] at h8
  have h9 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h9]
  linarith

/-- The `L^p` norm for `dm1` of a multiple of the indicator of a disc, with the normalisation of
the peak functions. -/
private theorem eLpNorm_indicator_disc_le {M : ℝ} (hM : 0 ≤ M) {a : ℂ} (ha : a ∈ 𝔻)
    (hd : dm1 {w | w ∈ 𝔻 ∧ ‖discInvolution a w‖ ≤ 1 / 2} ≤ ENNReal.ofReal (M * (1 - ‖a‖ ^ 2)))
    {k : ℝ} (hk : 0 ≤ k) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm ({w | w ∈ 𝔻 ∧ ‖discInvolution a w‖ ≤ 1 / 2}.indicator
      fun _ ↦ k * (1 - ‖a‖ ^ 2) ^ (-(p.toReal)⁻¹)) p dm1 ≤ ENNReal.ofReal (k * max 1 M) := by
  have h1 := one_sub_sq_pos ha
  have he0 : (0 : ℝ) ≤ (p.toReal)⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have he1 : (p.toReal)⁻¹ ≤ 1 := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · simp
    have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
    exact inv_le_one_of_one_le₀ this
  have hDm : MeasurableSet {w | w ∈ 𝔻 ∧ ‖discInvolution a w‖ ≤ 1 / 2} := by
    have : Measurable (discInvolution a) := by unfold discInvolution; fun_prop
    exact measurableSet_ball.inter (measurableSet_le this.norm measurable_const)
  refine (eLpNorm_indicator_const_le _ _ hDm.nullMeasurableSet).trans ?_
  rw [one_div p.toReal, ← ofReal_norm,
    Real.norm_of_nonneg (mul_nonneg hk (Real.rpow_nonneg h1.le _))]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hd he0) _).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM h1.le) he0,
    ← ENNReal.ofReal_mul (mul_nonneg hk (Real.rpow_nonneg h1.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow hM h1.le, Real.rpow_neg h1.le]
  have h2 : M ^ (p.toReal)⁻¹ ≤ max 1 M :=
    (Real.rpow_le_rpow hM (le_max_right 1 M) he0).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 M) he1).trans_eq (Real.rpow_one _))
  have := (Real.rpow_pos_of_pos h1 (p.toReal)⁻¹).ne'
  calc k * ((1 - ‖a‖ ^ 2) ^ (p.toReal)⁻¹)⁻¹ * (M ^ (p.toReal)⁻¹ * (1 - ‖a‖ ^ 2) ^ (p.toReal)⁻¹)
      = k * M ^ (p.toReal)⁻¹ := by field_simp
    _ ≤ k * max 1 M := mul_le_mul_of_nonneg_left h2 hk

/-- The data of the `∂̄` problem of C9: a smooth cut-off `u₀` of the local model of the peak
function at `z`, and `g` with `discInvolution z * g = ∂̄u₀`. -/
private theorem exists_datum {A N : ℝ} (hN0 : 0 ≤ N)
    (hN : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv bump x‖ ≤ N) (φ : ℂ → ℝ) {z : ℂ} (hz : z ∈ 𝔻) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H (𝔻 ∩ {w | dd w z < 2}))
    (hHA : ∀ w ∈ 𝔻, dd w z < 2 → |(H w).re - φ w| ≤ A) (t : ℝ) :
    ∃ u₀ g : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u₀ 𝔻 ∧ ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 ∧
      (∀ w ∈ 𝔻, discInvolution z w * g w = dbar u₀ w) ∧
      u₀ z = (Real.exp (φ z) * (1 - ‖z‖ ^ 2) ^ (-t) : ℝ) ∧
      (∀ w ∈ 𝔻, ‖u₀ w‖ * Real.exp (-φ w) ≤
        ‖{w | w ∈ 𝔻 ∧ ‖discInvolution z w‖ ≤ 1 / 2}.indicator
          (fun _ ↦ Real.exp (2 * A) * (1 - ‖z‖ ^ 2) ^ (-t)) w‖) ∧
      ∀ w ∈ 𝔻, ‖g w * ((1 - ‖w‖ ^ 2) * Real.exp (-φ w) : ℝ)‖ ≤
        ‖{w | w ∈ 𝔻 ∧ ‖discInvolution z w‖ ≤ 1 / 2}.indicator
          (fun _ ↦ 6 * N * Real.exp (2 * A) * (1 - ‖z‖ ^ 2) ^ (-t)) w‖ := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hzpos := one_sub_sq_pos hz
  set k₀ : ℝ := Real.exp (2 * A)
  set k₁ : ℝ := 6 * N * Real.exp (2 * A) with hk₁
  have hk₀0 : 0 ≤ k₀ := (Real.exp_pos _).le
  have hk₁0 : 0 ≤ k₁ := by positivity
  set ψ := discInvolution z with hψ
  have hψd : ∀ w ∈ 𝔻, DifferentiableAt ℂ ψ w := fun w hw ↦
    (differentiableOn_discInvolution hz1).differentiableAt (isOpen_ball.mem_nhds hw)
  have hψc : ContinuousOn ψ 𝔻 := (differentiableOn_discInvolution hz1).continuousOn
  have hψs : ContDiffOn ℝ (⊤ : ℕ∞) ψ 𝔻 :=
    ((differentiableOn_discInvolution hz1).contDiffOn isOpen_ball).restrict_scalars ℝ
  have hψ1 : ∀ w ∈ 𝔻, ‖ψ w‖ < 1 := fun w hw ↦
    mem_ball_zero_iff.1 (mapsTo_discInvolution hz1 hw)
  set V : ℝ := Real.exp (φ z) * (1 - ‖z‖ ^ 2) ^ (-t) with hV
  have hV0 : 0 ≤ V := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hzpos.le _)
  set X : ℂ → ℂ := fun w ↦ (bump (‖ψ w‖ ^ 2) : ℂ) with hX
  set G : ℂ → ℂ := fun w ↦ (V : ℂ) * Complex.exp (H w - H z) with hG
  set u₀ : ℂ → ℂ := fun w ↦ X w * G w with hu₀
  set U := 𝔻 ∩ {w | dd w z < 2}
  have hUo : IsOpen U := isOpen_disc_dd hz 2
  have htanh : 1 / 2 < Real.tanh (2 / 2) := by
    rw [div_self two_ne_zero, Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos _),
      Real.sinh_eq, Real.cosh_eq]
    have h1 := Real.exp_one_gt_d9
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-1)]
  have hmemU : ∀ w ∈ 𝔻, ‖ψ w‖ ≤ 1 / 2 → w ∈ U := fun w hw h2 ↦
    ⟨hw, (dd_lt_iff hw hz 2).2 (h2.trans_lt htanh)⟩
  -- the cut-off vanishes near the points far from `z`
  have hfar : ∀ w ∈ 𝔻, 1 / 2 < ‖ψ w‖ → u₀ =ᶠ[𝓝 w] fun _ ↦ 0 := by
    intro w hw h2
    filter_upwards [(hψc.norm.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := (1 / 2 : ℝ))))
      |>.mem_nhds ⟨hw, h2⟩] with v hv
    have h3 : 1 / 2 < ‖ψ v‖ := hv.2
    have h4 : bump (‖ψ v‖ ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg (ψ v)])
    simp [hu₀, hX, h4]
  have hXs : ContDiffOn ℝ (⊤ : ℕ∞) X 𝔻 :=
    ofRealCLM.contDiff.comp_contDiffOn (contDiff_bump.comp_contDiffOn (hψs.norm_sq ℝ))
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞) G U :=
    contDiffOn_const.mul (((hH.sub_const (H z)).cexp.contDiffOn hUo).restrict_scalars ℝ)
  have hu₀s : ContDiffOn ℝ (⊤ : ℕ∞) u₀ 𝔻 := by
    refine fun w hw ↦ ContDiffAt.contDiffWithinAt ?_
    by_cases h2 : ‖ψ w‖ ≤ 1 / 2
    · exact ((hXs.mono inter_subset_left).mul hGs).contDiffAt (hUo.mem_nhds (hmemU w hw h2))
    · exact contDiffAt_const.congr_of_eventuallyEq (hfar w hw (not_le.1 h2))
  -- near `z` it is holomorphic
  have hnear : ∀ w ∈ 𝔻, ‖ψ w‖ ^ 2 < 1 / 8 → dbar u₀ w = 0 := by
    intro w hw h2
    have h3 : ‖ψ w‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (ψ w)]
    have h4 : u₀ =ᶠ[𝓝 w] G := by
      filter_upwards [((hψc.norm.pow 2).isOpen_inter_preimage isOpen_ball
        (isOpen_Iio (a := (1 / 8 : ℝ)))).mem_nhds ⟨hw, h2⟩] with v hv
      have h5 : ‖ψ v‖ ^ 2 < 1 / 8 := hv.2
      have h6 : bump (‖ψ v‖ ^ 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp [hu₀, hX, h6]
    have h7 : DifferentiableAt ℂ G w :=
      (((hH.differentiableAt (hUo.mem_nhds (hmemU w hw h3))).sub_const _).cexp).const_mul _
    rw [dbar_congr h4]
    exact (differentiableAt_iff_dbar_eq_zero (h7.restrictScalars ℝ)).1 h7
  -- the bound for the weighted value of `G`
  have hGbound : ∀ w ∈ U, ‖G w‖ * Real.exp (-φ w) ≤
      Real.exp (2 * A) * (1 - ‖z‖ ^ 2) ^ (-t) := by
    intro w hw
    have h1 := hHA w hw.1 hw.2
    have h2 := hHA z hz (by
      rw [dd_lt_iff hz hz, discInvolution_self, norm_zero]
      exact (by norm_num : (0 : ℝ) < 1 / 2).trans htanh)
    rw [abs_le] at h1 h2
    have e : ‖G w‖ * Real.exp (-φ w) =
        Real.exp (φ z + ((H w).re - (H z).re) - φ w) * (1 - ‖z‖ ^ 2) ^ (-t) := by
      rw [hG]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hV0, Complex.norm_exp,
        Complex.sub_re]
      rw [hV, sub_eq_add_neg (φ z + _), Real.exp_add, Real.exp_add]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [h1.2, h2.1]))
      (Real.rpow_nonneg hzpos.le _)
  -- the datum of the `∂̄` equation
  set g : ℂ → ℂ := fun w ↦ dbar u₀ w / ψ w with hg
  have hψ0 : ∀ w ∈ 𝔻, ψ w = 0 → ‖ψ w‖ ^ 2 < 1 / 8 := fun w _ h0 ↦ by
    rw [h0, norm_zero]; norm_num
  have hψg : ∀ w ∈ 𝔻, ψ w * g w = dbar u₀ w := by
    intro w hw
    by_cases h0 : ψ w = 0
    · rw [hnear w hw (hψ0 w hw h0), h0, zero_mul]
    · exact mul_div_cancel₀ _ h0
  have hdbs : ContDiffOn ℝ (⊤ : ℕ∞) (dbar u₀) 𝔻 := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ u₀) 𝔻 :=
      hu₀s.fderiv_of_isOpen isOpen_ball (by exact_mod_cast le_rfl)
    exact contDiffOn_const.mul ((h1.clm_apply contDiffOn_const).add
      (contDiffOn_const.mul (h1.clm_apply contDiffOn_const)))
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g 𝔻 := by
    refine fun w hw ↦ ContDiffAt.contDiffWithinAt ?_
    by_cases h0 : ψ w = 0
    · have h1 : g =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [((hψc.norm.pow 2).isOpen_inter_preimage isOpen_ball
          (isOpen_Iio (a := (1 / 8 : ℝ)))).mem_nhds ⟨hw, hψ0 w hw h0⟩] with v hv
        rw [hg]
        simp only [hnear v hv.1 hv.2, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq h1
    · have h1 := hdbs.contDiffAt (isOpen_ball.mem_nhds hw)
      have h2 := hψs.contDiffAt (isOpen_ball.mem_nhds hw)
      simp only [hg, div_eq_mul_inv]
      exact h1.mul (h2.inv h0)
  set D := {w | w ∈ 𝔻 ∧ ‖ψ w‖ ≤ 1 / 2}
  have hgb : ∀ w ∈ 𝔻, ‖g w * ((1 - ‖w‖ ^ 2) * Real.exp (-φ w) : ℝ)‖ ≤
      ‖D.indicator (fun _ ↦ k₁ * (1 - ‖z‖ ^ 2) ^ (-t)) w‖ := by
    intro w hw
    have hwpos := one_sub_sq_pos hw
    by_cases h0 : dbar u₀ w = 0
    · simp [hg, h0]
    have h8 : 1 / 8 ≤ ‖ψ w‖ ^ 2 := not_lt.1 fun h' ↦ h0 (hnear w hw h')
    have h2 : ‖ψ w‖ ≤ 1 / 2 := by
      by_contra h'
      refine h0 ?_
      rw [dbar_congr (hfar w hw (not_le.1 h')), dbar_const]
    have h3 : 1 / 3 ≤ ‖ψ w‖ := by nlinarith [norm_nonneg (ψ w)]
    have hwD : w ∈ D := ⟨hw, h2⟩
    have hwU := hmemU w hw h2
    have hXd : DifferentiableAt ℝ X w :=
      (hXs.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
    have hGd : DifferentiableAt ℂ G w :=
      (((hH.differentiableAt (hUo.mem_nhds hwU)).sub_const _).cexp).const_mul _
    have h4 : dbar u₀ w = dbar X w * G w := by
      rw [hu₀, dbar_mul hXd (hGd.restrictScalars ℝ),
        (differentiableAt_iff_dbar_eq_zero (hGd.restrictScalars ℝ)).1 hGd, mul_zero, add_zero]
    have h5 : ‖dbar X w‖ * (1 - ‖w‖ ^ 2) ≤ 2 * N := by
      have h6 := norm_dbar_bump_le (hψd w hw)
      have h7 : ‖deriv ψ w‖ * (1 - ‖w‖ ^ 2) = 1 - ‖ψ w‖ ^ 2 := by
        rw [hψ, norm_deriv_discInvolution hz1 (mem_ball_zero_iff.1 hw),
          div_mul_cancel₀ _ hwpos.ne']
      have h9 := hN (‖ψ w‖ ^ 2) ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) (hψ1 w hw).le⟩
      have h10 : ‖deriv ψ w‖ * (1 - ‖w‖ ^ 2) ≤ 1 := by
        rw [h7]; linarith [sq_nonneg ‖ψ w‖]
      calc ‖dbar X w‖ * (1 - ‖w‖ ^ 2)
          ≤ ‖deriv bump (‖ψ w‖ ^ 2)‖ * (2 * ‖ψ w‖ * ‖deriv ψ w‖) * (1 - ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h6 hwpos.le
        _ = ‖deriv bump (‖ψ w‖ ^ 2)‖ * (2 * ‖ψ w‖ * (‖deriv ψ w‖ * (1 - ‖w‖ ^ 2))) := by ring
        _ ≤ N * (2 * 1 * 1) := by
          refine mul_le_mul h9 ?_ (mul_nonneg (by positivity)
            (mul_nonneg (norm_nonneg _) hwpos.le)) hN0
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hψ1 w hw).le zero_le_two) h10
            (mul_nonneg (norm_nonneg _) hwpos.le) (by norm_num)
        _ = 2 * N := by ring
    have h11 : ‖(ψ w)⁻¹‖ ≤ 3 := by
      rw [norm_inv]
      refine (inv_anti₀ (by norm_num) h3).trans_eq ?_
      norm_num
    rw [indicator_of_mem hwD, Real.norm_of_nonneg
      (mul_nonneg hk₁0 (Real.rpow_nonneg hzpos.le _)), hg]
    simp only [h4, norm_mul, div_eq_mul_inv, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hwpos.le (Real.exp_nonneg _))]
    calc ‖dbar X w‖ * ‖G w‖ * ‖(ψ w)⁻¹‖ * ((1 - ‖w‖ ^ 2) * Real.exp (-φ w))
        = ‖dbar X w‖ * (1 - ‖w‖ ^ 2) * (‖G w‖ * Real.exp (-φ w)) * ‖(ψ w)⁻¹‖ := by ring
      _ ≤ 2 * N * (Real.exp (2 * A) * (1 - ‖z‖ ^ 2) ^ (-t)) * 3 := by
          refine mul_le_mul (mul_le_mul h5 (hGbound w hwU) (by positivity) (by positivity)) h11
            (norm_nonneg _) (mul_nonneg (by positivity)
              (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hzpos.le _)))
      _ = k₁ * (1 - ‖z‖ ^ 2) ^ (-t) := by rw [hk₁]; ring
  have hu₀b : ∀ w ∈ 𝔻, ‖u₀ w‖ * Real.exp (-φ w) ≤
      ‖D.indicator (fun _ ↦ k₀ * (1 - ‖z‖ ^ 2) ^ (-t)) w‖ := by
    intro w hw
    by_cases h2 : ‖ψ w‖ ≤ 1 / 2
    · have hwD : w ∈ D := ⟨hw, h2⟩
      rw [indicator_of_mem hwD, Real.norm_of_nonneg
        (mul_nonneg hk₀0 (Real.rpow_nonneg hzpos.le _))]
      have h3 : ‖X w‖ ≤ 1 := by
        rw [hX]
        simp only [Complex.norm_real, bump,
          Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      rw [hu₀]
      simp only [norm_mul, mul_assoc]
      refine (mul_le_of_le_one_left (by positivity) h3).trans ?_
      exact hGbound w (hmemU w hw h2)
    · have h3 := (hfar w hw (not_le.1 h2)).self_of_nhds
      rw [h3, norm_zero, zero_mul]
      exact norm_nonneg _
  have hu₀z : u₀ z = (V : ℂ) := by
    have h1 : ψ z = 0 := discInvolution_self z
    have h2 : bump (‖ψ z‖ ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [h1, norm_zero]; norm_num)
    have h3 : bump 0 = 1 := by simpa [h1] using h2
    simp [hu₀, hX, hG, h1, h3]
  exact ⟨u₀, g, hu₀s, hgs, hψg, hu₀z, hu₀b, hgb⟩

/-- Peak functions: a function of norm at most `K₁` with the largest possible value at `z`. -/
theorem exists_peak_function (c C : ℝ≥0) (hc : 0 < c) : ∃ K₁ : ℝ≥0, ∀ φ μ, IsDW c C φ μ →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ z ∈ 𝔻, ∃ f, MemP p φ f ∧
      f z = (Real.exp (φ z) * (1 - ‖z‖ ^ 2) ^ (-(p.toReal)⁻¹) : ℝ) ∧ eLpNorm (wt φ f) p dm1 ≤
      K₁ := by
  obtain ⟨A, hA⟩ := exists_local_phase C 2
  obtain ⟨M, hM0, hM⟩ := dm1_disc_le
  obtain ⟨N, hN0, hN⟩ := exists_bound_deriv_bump
  obtain ⟨B, hB⟩ := FRS.dbar_smooth_disc (a := 4 * c) (b := 4 * C) (by positivity) dm1 rfl
  set k₀ : ℝ := Real.exp (2 * A)
  set k₁ : ℝ := 6 * N * Real.exp (2 * A)
  have hk₀0 : 0 ≤ k₀ := (Real.exp_pos _).le
  have hk₁0 : 0 ≤ k₁ := by positivity
  refine ⟨(k₀ * max 1 M).toNNReal + B * (k₁ * max 1 M).toNNReal, fun φ μ h p hp z hz ↦ ?_⟩
  have hz1 := mem_ball_zero_iff.1 hz
  obtain ⟨H, hH, hHA⟩ := hA c φ μ h z hz
  obtain ⟨u₀, g, hu₀s, hgs, hψg, hu₀z, hu₀b, hgb⟩ :=
    exists_datum hN0 hN φ hz H hH hHA (p.toReal)⁻¹
  set ψ := discInvolution z
  have hψd : ∀ w ∈ 𝔻, DifferentiableAt ℂ ψ w := fun w hw ↦
    (differentiableOn_discInvolution hz1).differentiableAt (isOpen_ball.mem_nhds hw)
  have hψc : ContinuousOn ψ 𝔻 := (differentiableOn_discInvolution hz1).continuousOn
  have hψ1 : ∀ w ∈ 𝔻, ‖ψ w‖ < 1 := fun w hw ↦
    mem_ball_zero_iff.1 (mapsTo_discInvolution hz1 hw)
  have hφc := h.weight.continuousOn
  have hmeas : ∀ (v : ℂ → ℂ), ContinuousOn v 𝔻 → AEStronglyMeasurable v dm1 := fun v hv ↦
    (hv.aestronglyMeasurable measurableSet_ball).mono_ac dm1_absolutelyContinuous
  have hFc : ContinuousOn (fun w ↦ g w * ((1 - ‖w‖ ^ 2) * Real.exp (-φ w) : ℝ)) 𝔻 :=
    hgs.continuousOn.mul (continuous_ofReal.comp_continuousOn
      ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul
        (Real.continuous_exp.comp_continuousOn hφc.neg)))
  have hae : ∀ᵐ w ∂dm1, w ∈ 𝔻 :=
    dm1_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_ball)
  have hF : eLpNorm (fun w ↦ g w * ((1 - ‖w‖ ^ 2) * Real.exp (-φ w) : ℝ)) p dm1 ≤
      ENNReal.ofReal (k₁ * max 1 M) :=
    (eLpNorm_mono_ae (hmeas _ hFc) (hae.mono hgb)).trans
      (eLpNorm_indicator_disc_le hM0 hz (hM z hz) hk₁0 hp)
  have hlow : ENNReal.ofReal (4 * c) • hyperbolicArea ≤ μ := by
    have := h.lower
    rwa [smul_areaDisc] at this
  have hup : μ ≤ ENNReal.ofReal (4 * C) • hyperbolicArea := by
    have := h.upper
    rwa [smul_areaDisc] at this
  obtain ⟨u, hus, hdu, hest⟩ := hB φ μ h.weight hlow hup g hgs
    ⟨p, hp, hF.trans_lt ENNReal.ofReal_lt_top⟩
  -- the function
  set f : ℂ → ℂ := fun w ↦ u₀ w - ψ w * u w with hf
  have hfd : DifferentiableOn ℂ f 𝔻 := by
    intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : DifferentiableAt ℝ u₀ w :=
      (hu₀s.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ u w :=
      (hus.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ ψ w := (hψd w hw).restrictScalars ℝ
    refine (differentiableAt_iff_dbar_eq_zero (h1.sub (h3.mul h2))).2 ?_
    have h4 : dbar f w + dbar (fun v ↦ ψ v * u v) w = dbar u₀ w := by
      have h5 : DifferentiableAt ℝ f w := h1.sub (h3.mul h2)
      rw [← dbar_add (g := fun v ↦ ψ v * u v) h5 (h3.mul h2)]
      simp only [hf, sub_add_cancel]
    rw [dbar_mul h3 h2, (differentiableAt_iff_dbar_eq_zero h3).1 (hψd w hw), zero_mul, zero_add,
      hdu w hw, hψg w hw] at h4
    exact add_eq_right.1 h4
  have hwu₀ : eLpNorm (wt φ u₀) p dm1 ≤ ENNReal.ofReal (k₀ * max 1 M) := by
    refine (eLpNorm_mono_ae (hmeas _ (continuousOn_wt hφc hu₀s.continuousOn))
      (hae.mono fun w hw ↦ (norm_wt φ u₀ w).trans_le (hu₀b w hw))).trans
      (eLpNorm_indicator_disc_le hM0 hz (hM z hz) hk₀0 hp)
  have hwu : eLpNorm (wt φ u) p dm1 ≤ B * ENNReal.ofReal (k₁ * max 1 M) :=
    (hest p hp).trans (mul_le_mul_right hF _)
  have hwf : eLpNorm (wt φ f) p dm1 ≤
      ((k₀ * max 1 M).toNNReal + B * (k₁ * max 1 M).toNNReal : ℝ≥0) := by
    have h1 : eLpNorm (wt φ (fun w ↦ ψ w * u w)) p dm1 ≤ eLpNorm (wt φ u) p dm1 := by
      refine eLpNorm_mono_ae (hmeas _ (continuousOn_wt hφc (hψc.mul hus.continuousOn)))
        (hae.mono fun w hw ↦ ?_)
      rw [norm_wt, norm_wt, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (hψ1 w hw).le) (Real.exp_nonneg _)
    have e : wt φ f = wt φ u₀ - wt φ (fun w ↦ ψ w * u w) := by
      funext w
      simp only [wt, hf, Pi.sub_apply, sub_mul]
    rw [e]
    refine (eLpNorm_sub_le hp).trans ?_
    rw [ENNReal.coe_add, ENNReal.coe_mul]
    exact add_le_add hwu₀ (h1.trans hwu)
  refine ⟨f, ⟨hfd, hwf.trans_lt ENNReal.coe_lt_top⟩, ?_, hwf⟩
  have h1 : ψ z = 0 := discInvolution_self z
  simp [hf, h1, hu₀z]

/-! ### The Lipschitz bound -/

/-- E1: a Lipschitz bound. -/
theorem lipschitz_wt (C : ℝ≥0) : ∃ C_L ≥ (1 : ℝ), ∀ c φ μ, IsDW c C φ μ → ∀ f, MemP ∞ φ f →
    ∀ z ∈ 𝔻, ∀ w ∈ 𝔻, |‖wt φ f z‖ - ‖wt φ f w‖| ≤ C_L * dd z w * (nrm φ 𝔻 f).toReal := by
  obtain ⟨M, hM⟩ := exists_restrict_le_volume C (t := 1 / 2) (by norm_num) (by norm_num)
  set K : ℝ := 16 * 1 * (1 + M * (1 / 2) ^ 2) * Real.exp (1 * (M * (1 / 2) ^ 2)) /
    (Real.pi * (1 / 2) ^ 3) with hK
  have hK0 : 0 ≤ K := by have := Real.pi_pos; positivity
  refine ⟨max 16 K, le_trans (by norm_num) (le_max_left _ _), fun c φ μ h f hf z hz w hw ↦ ?_⟩
  have hz1 := mem_ball_zero_iff.1 hz
  have hφc := h.weight.continuousOn
  have hnrm : nrm φ 𝔻 f = eLpNorm (wt φ f) ∞ dm1 := by
    rw [eLpNorm_top_wt hφc hf.1.continuousOn]
    exact iSup_congr fun v ↦ iSup_congr fun _ ↦ enorm_mul_exp f v
  have htop : nrm φ 𝔻 f ≠ ∞ := hnrm ▸ hf.2.ne
  set N := (nrm φ 𝔻 f).toReal
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hle : ∀ v ∈ 𝔻, ‖wt φ f v‖ ≤ N := fun v hv ↦ by
    have h1 : ‖wt φ f v‖ₑ ≤ nrm φ 𝔻 f :=
      le_iSup₂ (f := fun z (_ : z ∈ 𝔻) ↦ ‖wt φ f z‖ₑ) v hv
    have := ENNReal.toReal_mono htop h1
    rwa [toReal_eNorm] at this
  have hdd : 0 ≤ dd z w := by
    rw [dd_eq_artanh]
    exact mul_nonneg zero_le_two (Real.artanh_nonneg (norm_nonneg _))
  rcases le_or_gt (1 / 8) (dd z w) with hfar | hnear
  · have h1 : |‖wt φ f z‖ - ‖wt φ f w‖| ≤ 2 * N := by
      rw [abs_le]
      constructor <;> linarith [hle z hz, hle w hw, norm_nonneg (wt φ f z),
        norm_nonneg (wt φ f w)]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hN0)
    calc (2 : ℝ) = 16 * (1 / 8) := by norm_num
      _ ≤ max 16 K * dd z w := mul_le_mul (le_max_left _ _) hfar (by norm_num)
        (le_trans (by norm_num) (le_max_left _ _))
  set w' := discInvolution z w with hw'
  have hw'1 : ‖w'‖ = Real.tanh (dd z w / 2) := by
    rw [hw', norm_discInvolution_eq_tanh hw hz, dd, dd, TauCeti.hyperbolicDist_comm]
  have hw'2 : ‖w'‖ ≤ dd z w / 2 := by
    have h1 : 0 ≤ ‖w'‖ := norm_nonneg _
    have h2 : ‖w'‖ < 1 := mem_ball_zero_iff.1 (mapsTo_discInvolution hz1 hw)
    have h3 : ‖w'‖ ≤ Real.artanh ‖w'‖ := by
      have h4 := Real.sum_range_le_log_div h1 h2 1
      rw [Real.artanh_eq_half_log ⟨by linarith, h2.le⟩]
      simpa using h4
    rwa [hw'1, Real.artanh_tanh, ← hw'1] at h3
  have h' := isDW_comp h hz
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ 𝔻 := ball_subset_ball (by norm_num)
  set g := f ∘ discInvolution z
  have hgd : DifferentiableOn ℂ g (ball 0 (1 / 2)) :=
    hf.1.comp ((differentiableOn_discInvolution hz1).mono hsub)
      ((mapsTo_discInvolution hz1).mono_left hsub)
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2 / 4) := mem_closedBall_self (by norm_num)
  have hw0 : w' ∈ closedBall (0 : ℂ) (1 / 2 / 4) := by
    rw [mem_closedBall_zero_iff]; linarith
  have key := h'.weight.ofReal_abs_norm_rpow_mul_exp_sub_le_setLIntegral_ball (a := 0)
    (R := 1 / 2) (f := g) (p := 1) (by norm_num) hsub (hM _ h'.upper) hgd le_rfl h0 hw0
  have e0 : discInvolution z 0 = z := discInvolution_zero_right z
  have e1 : discInvolution z w' = w :=
    discInvolution_discInvolution hz1 (mem_ball_zero_iff.1 hw).le
  have hval : ∀ v, ‖g v‖ ^ (1 : ℝ) * Real.exp (-1 * (φ ∘ discInvolution z) v) =
      ‖wt φ f (discInvolution z v)‖ := fun v ↦ by
    rw [Real.rpow_one, neg_one_mul, norm_wt]
    rfl
  rw [hval, hval, e0, e1] at key
  simp only [hval] at key
  have hint : ∫⁻ u in ball (0 : ℂ) (1 / 2), ENNReal.ofReal ‖wt φ f (discInvolution z u)‖ ≤
      ENNReal.ofReal N := by
    refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal N) measurable_const fun u hu ↦
      ENNReal.ofReal_le_ofReal (hle _ (mapsTo_discInvolution hz1 (hsub hu)))).trans ?_
    rw [setLIntegral_const]
    refine mul_le_of_le_one_right' ?_
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have h2 := key.trans (mul_le_mul_right hint _)
  rw [← hK, ← ENNReal.ofReal_mul (mul_nonneg hK0 dist_nonneg),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hK0 dist_nonneg) hN0)] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hN0)
  rw [dist_zero_left]
  exact mul_le_mul (le_max_right _ _) (by linarith) (norm_nonneg _)
    (le_trans (by norm_num) (le_max_left _ _))

end FRS.Disc
