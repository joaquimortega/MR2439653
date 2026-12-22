/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SuffSmooth
public import FiniteRiemannSurfaces.Disc.Local

/-!
# Interpolation in the disc: the density condition is sufficient (blueprint M13, part C)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex InnerProductSpace AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate Laplacian Real

namespace FRS.Disc

/-- A pseudohyperbolic disc, cut with the unit disc, is measurable. -/
private theorem measurableSet_disc (l : ℂ) (t : ℝ) :
    MeasurableSet {z ∈ 𝔻 | TauCeti.pseudoHyperbolicExpr l z < t} := by
  have h : Measurable fun z : ℂ ↦ TauCeti.pseudoHyperbolicExpr l z := by
    simp only [TauCeti.pseudoHyperbolicExpr_def]
    fun_prop
  exact measurableSet_ball.inter (measurableSet_lt h measurable_const)

/-- The measure `dm1` of a pseudohyperbolic disc of radius `t` is at most a constant times
`1 - ‖l‖ ^ 2`. -/
private theorem dm1_pseudoDisc_le {l : ℂ} (hl : l ∈ 𝔻) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    dm1 {z ∈ 𝔻 | TauCeti.pseudoHyperbolicExpr l z < t} ≤
      ENNReal.ofReal ((1 + t) / (1 - t) * (π * t ^ 2 / (1 - t ^ 2))) *
        ENNReal.ofReal (1 - ‖l‖ ^ 2) := by
  have hl1 := mem_ball_zero_iff.1 hl
  set s := {z ∈ 𝔻 | TauCeti.pseudoHyperbolicExpr l z < t}
  have hsm : MeasurableSet s := measurableSet_disc l t
  have hK0 : 0 ≤ (1 + t) / (1 - t) * (1 - ‖l‖ ^ 2) :=
    mul_nonneg (div_nonneg (by linarith [ht.1]) (by linarith [ht.2]))
      (by nlinarith [norm_nonneg l])
  have h1 : dm1 s ≤ ENNReal.ofReal ((1 + t) / (1 - t) * (1 - ‖l‖ ^ 2)) *
      hyperbolicArea s := by
    rw [dm1, hyperbolicArea, withDensity_apply _ hsm, withDensity_apply _ hsm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hsm fun z hz ↦ ?_
    have hz1 := mem_ball_zero_iff.1 hz.1
    have h0 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h2 := one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le hl1 hz1 ht.2
      (by rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hz.2.le)
    rw [← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h0 (pow_pos h0 2), one_mul, sq]
    exact mul_le_mul_of_nonneg_right h2 h0.le
  have h3 : hyperbolicArea s ≤ ENNReal.ofReal (π * t ^ 2 / (1 - t ^ 2)) := by
    rw [mul_div_assoc]
    refine (measure_mono fun z hz ↦ ?_).trans_eq
      (hyperbolicArea_setOf_pseudoHyperbolicExpr_lt hl1 ht.1.le ht.2)
    exact ⟨hz.1, by rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hz.2⟩
  refine h1.trans ((mul_le_mul_right h3 _).trans_eq ?_)
  have h4 : 0 ≤ (1 + t) / (1 - t) := div_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  rw [ENNReal.ofReal_mul h4, ENNReal.ofReal_mul h4, mul_right_comm]

/-- Small pseudohyperbolic discs in terms of `dd`. -/
private theorem pseudo_lt_tanh_iff {l z : ℂ} (hl : l ∈ 𝔻) (hz : z ∈ 𝔻) (r : ℝ) :
    TauCeti.pseudoHyperbolicExpr l z < Real.tanh (r / 8) ↔ dd z l < r / 4 := by
  rw [dd, TauCeti.hyperbolicDist_comm, show r / 4 = 2 * (r / 8) by ring,
    mul_lt_mul_iff_right₀ two_pos]
  exact (TauCeti.hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh
    (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hl)).symm

/-- The norm of a weighted function. -/
private theorem norm_wt (ψ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ‖wt ψ f z‖ = ‖f z‖ * Real.exp (-ψ z) := by
  rw [wt, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- A bound between norms is a bound between extended norms. -/
private theorem enorm_le_of_norm_le {x y : ℂ} {K : ℝ≥0} (h : ‖x‖ ≤ K * ‖y‖) :
    ‖x‖ₑ ≤ K * ‖y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h

/-- The integral for the discrete measure `cnt1` is the weighted sum over the points. -/
private theorem lintegral_cnt1 {Λ : Set ℂ} (hΛ : Λ.Countable) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂cnt1 Λ = ∑' l : Λ, ENNReal.ofReal (1 - ‖l.val‖ ^ 2) * f l := by
  rw [cnt1, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), lintegral_countable _ hΛ]
  simp

/-- A function supported in small discs around the points of `Λ`, and dominated on each of
them by its value at the centre of `u`, has `L^p` norm controlled by the norm of `u` on `Λ`. -/
private theorem eLpNorm_dm1_le_cnt1 {Λ : Set ℂ} (hΛ : Λ.Countable) (hΛD : Λ ⊆ 𝔻)
    {D : ℂ → Set ℂ} (hDm : ∀ l, MeasurableSet (D l)) {M : ℝ}
    (hM : ∀ l ∈ Λ, dm1 (D l) ≤ ENNReal.ofReal M * ENNReal.ofReal (1 - ‖l‖ ^ 2))
    {h u : ℂ → ℂ} {K : ℝ≥0} (hb : ∀ l ∈ Λ, ∀ z ∈ D l, ‖h z‖ₑ ≤ K * ‖u l‖ₑ)
    (h0 : ∀ z ∈ 𝔻, (∀ l ∈ Λ, z ∉ D l) → h z = 0) (hh : AEStronglyMeasurable h dm1)
    (hu : AEStronglyMeasurable u (cnt1 Λ)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm h p dm1 ≤ K * ENNReal.ofReal (max 1 M) * eLpNorm u p (cnt1 Λ) := by
  have haeD : ∀ᵐ z ∂dm1, z ∈ 𝔻 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)
  have h1M : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 M) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top hh, eLpNorm_exponent_top hu]
    have hat : ∀ l ∈ Λ, ‖u l‖ₑ ≤ eLpNormEssSup u (cnt1 Λ) := by
      intro l hl
      by_contra hc
      have h1 : cnt1 Λ {l} = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_)
          (ae_iff.1 (ae_le_eLpNormEssSup (f := u) (μ := cnt1 Λ)))
        rw [mem_singleton_iff.1 hz]
        exact hc
      have h2 := lintegral_cnt1 hΛ (({l} : Set ℂ).indicator 1)
      rw [lintegral_indicator_one (measurableSet_singleton l), h1] at h2
      have h3 := tsum_eq_zero_iff.1 h2.symm ⟨l, hl⟩
      have h4 : 0 < 1 - ‖l‖ ^ 2 := by
        have := mem_ball_zero_iff.1 (hΛD hl)
        nlinarith [norm_nonneg l]
      simp [(ENNReal.ofReal_pos.2 h4).ne'] at h3
    refine eLpNormEssSup_le_of_ae_eNorm_bound (haeD.mono fun z hz ↦ ?_)
    by_cases hz' : ∃ l ∈ Λ, z ∈ D l
    · obtain ⟨l, hl, hzl⟩ := hz'
      refine (hb l hl z hzl).trans (mul_le_mul' ?_ (hat l hl))
      exact le_mul_of_one_le_right' h1M
    · rw [h0 z hz (by simpa using hz'), eNorm_zero]
      exact zero_le
  have hpr : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hptop hp
  have hpr0 : 0 < p.toReal := by linarith
  have e : ∀ (f : ℂ → ℂ) (ν : Measure ℂ), AEStronglyMeasurable f ν →
      eLpNorm f p ν = (∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) := fun f ν hf ↦ by
    simp only [eLpNorm, hf, hp0, hptop, ite_true, ite_false, eLpNorm'_eq_lintegral_eNorm]
  rw [e h _ hh, e u _ hu]
  have : Countable Λ := hΛ.to_subtype
  have key : ∫⁻ z, ‖h z‖ₑ ^ p.toReal ∂dm1 ≤
      (K : ℝ≥0∞) ^ p.toReal * ENNReal.ofReal (max 1 M) * ∫⁻ z, ‖u z‖ₑ ^ p.toReal ∂cnt1 Λ := by
    have hpt : ∀ᵐ z ∂dm1, ‖h z‖ₑ ^ p.toReal ≤
        ∑' l : Λ, (D l).indicator (fun _ ↦ ((K : ℝ≥0∞) * ‖u l‖ₑ) ^ p.toReal) z := by
      refine haeD.mono fun z hz ↦ ?_
      by_cases hz' : ∃ l ∈ Λ, z ∈ D l
      · obtain ⟨l, hl, hzl⟩ := hz'
        refine le_trans ?_ (le_tsum _ ⟨l, hl⟩)
        rw [indicator_of_mem hzl]
        exact ENNReal.rpow_le_rpow (hb l hl z hzl) hpr0.le
      · rw [h0 z hz (by simpa using hz'), eNorm_zero, ENNReal.zero_rpow_of_pos hpr0]
        exact zero_le
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_tsum fun l : Λ ↦ (measurable_const.indicator (hDm l)).aemeasurable,
      lintegral_cnt1 hΛ, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun l ↦ ?_
    rw [lintegral_indicator_const (hDm l), ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
    refine (mul_le_mul_right (hM l l.property) _).trans ?_
    have hMm : ENNReal.ofReal M ≤ ENNReal.ofReal (max 1 M) :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    refine le_trans (mul_le_mul_right (mul_le_mul_left hMm _) _) (le_of_eq ?_)
    ring
  refine (ENNReal.rpow_le_rpow key (by positivity)).trans ?_
  have hq : 0 ≤ 1 / p.toReal := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
  refine mul_le_mul_left (mul_le_mul_right ?_ _) _
  refine (ENNReal.rpow_le_rpow_of_exponent_le h1M ?_).trans_eq (ENNReal.rpow_one _)
  rw [div_le_one hpr0]
  exact hpr

/-- Correcting a smooth solution `u₀` by `F w`, where `w` solves `∂̄ w = ∂̄ u₀ / F`, gives a
holomorphic function with controlled norm. -/
private theorem exists_correction {φ τ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻)
    {F u₀ g w : ℂ → ℂ} (hF : DifferentiableOn ℂ F 𝔻) (hu₀ : ContDiffOn ℝ 1 u₀ 𝔻)
    (hFg : ∀ z ∈ 𝔻, F z * g z = dbar u₀ z) (hw : IsWeakDbarSol 𝔻 w g) {C₆ : ℝ} (hC₆ : 0 < C₆)
    (hFup : ∀ z ∈ 𝔻, ‖F z‖ ≤ C₆ * Real.exp (φ z - τ z)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f 𝔻 ∧
      (fun z ↦ u₀ z - F z * w z) =ᵐ[volume.restrict 𝔻] f ∧
      eLpNorm (wt φ f) p dm1 ≤
        eLpNorm (wt φ u₀) p dm1 + C₆.toNNReal * eLpNorm (wt τ w) p dm1 := by
  have hf₀ : IsWeakDbarSol 𝔻 (fun z ↦ u₀ z - F z * w z) 0 := by
    refine ((isWeakDbarSol_of_contDiffOn isOpen_ball hu₀).sub
      (hw.mul_of_differentiableOn isOpen_ball hF)).congr measurableSet_ball
      (fun _ _ ↦ rfl) fun z hz ↦ ?_
    simp [hFg z hz]
  obtain ⟨f, hfd, hfe⟩ := hf₀.exists_differentiableOn_ae_eq isOpen_ball
  refine ⟨f, hfd, hfe, ?_⟩
  have hac : dm1 ≪ volume.restrict 𝔻 := withDensity_absolutelyContinuous _ _
  have haeD : ∀ᵐ z ∂dm1, z ∈ 𝔻 := hac.ae_le (ae_restrict_mem measurableSet_ball)
  set k : ℂ → ℂ := fun z ↦ -(F z * w z) * (Real.exp (-φ z) : ℂ) with hk
  have hkm : AEStronglyMeasurable k dm1 :=
    ((((hF.continuousOn.aestronglyMeasurable measurableSet_ball).mul
      hw.1.aestronglyMeasurable).neg).mul ((continuous_ofReal.comp_continuousOn
      hφ.neg.rexp).aestronglyMeasurable measurableSet_ball)).mono_ac hac
  have e : wt φ f =ᵐ[dm1] wt φ u₀ + k := by
    filter_upwards [hac.ae_le hfe] with z hz
    simp only [wt, hk, Pi.add_apply, ← hz]
    ring
  rw [eLpNorm_congr_ae e]
  refine (eLpNorm_add_le hp).trans (add_le_add le_rfl ?_)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hkm (haeD.mono fun z hz ↦ ?_)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal.eq_1, ← ENNReal.ofReal_mul hC₆.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [wt, hk, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 := mul_le_mul_of_nonneg_right (hFup z hz)
    (mul_nonneg (norm_nonneg (w z)) (Real.exp_pos (-φ z)).le)
  refine le_trans (le_of_eq (by ring)) (h2.trans_eq ?_)
  have h3 : Real.exp (φ z - τ z) * Real.exp (-φ z) = Real.exp (-τ z) := by
    rw [← Real.exp_add]
    ring_nf
  rw [← h3]
  ring

/-- Near a point where `F` vanishes and `u₀` is holomorphic, the corrected function takes the
value of `u₀`. -/
private theorem eq_of_correction {F u₀ g w f : ℂ → ℂ} (hF : DifferentiableOn ℂ F 𝔻)
    (hu₀ : ContinuousOn u₀ 𝔻) (hf : DifferentiableOn ℂ f 𝔻)
    (hfe : (fun z ↦ u₀ z - F z * w z) =ᵐ[volume.restrict 𝔻] f) (hw : IsWeakDbarSol 𝔻 w g)
    {U : Set ℂ} (hUo : IsOpen U) (hUD : U ⊆ 𝔻) (hg : ∀ z ∈ U, g z = 0) {l : ℂ} (hl : l ∈ U)
    (hFl : F l = 0) : f l = u₀ l := by
  have hwU : IsWeakDbarSol U w 0 :=
    (hw.mono hUD).congr hUo.measurableSet (fun _ _ ↦ rfl) fun z hz ↦ by simp [hg z hz]
  obtain ⟨w', hw'd, hw'e⟩ := hwU.exists_differentiableOn_ae_eq hUo
  have heq : EqOn f (fun z ↦ u₀ z - F z * w' z) U := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hUo (hf.continuousOn.mono hUD)
      ((hu₀.mono hUD).sub ((hF.continuousOn.mono hUD).mul hw'd.continuousOn))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUD hfe, hw'e] with z h1 h2
    rw [← h1, h2]
  simp [heq hl, hFl]

/-- C8: the density condition for the truncated Green function implies interpolation, with a
constant which does not depend on the weight, on the sequence or on `p`. -/
theorem interp_of_discSum_le (c C : ℝ≥0) (hc : 0 < c) (δ ε : ℝ) (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ K : ℝ≥0, ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) →
      ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ K := by
  set δ' := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  set ε' : ℝ≥0 := (min ε (1 / 2)).toNNReal
  have hε'R : (ε' : ℝ) = min ε (1 / 2) := Real.coe_toNNReal _ (le_min hε.le (by norm_num))
  have hε'0 : 0 < ε' := Real.toNNReal_pos.2 (lt_min hε (by norm_num))
  have hε'1 : ε' < 1 := by
    rw [← NNReal.coe_lt_coe, hε'R, NNReal.coe_one]
    exact (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨R₀, hC6⟩ := C6 c C hc hδ'0 hε'0 hε'1
  refine ⟨R₀, fun R hR ↦ ?_⟩
  obtain ⟨C₆, hC₆, hF⟩ := hC6 R hR
  obtain ⟨A, hA⟩ := C7 C 1
  obtain ⟨B, hB⟩ := dbarEstimate (ε' * c / 2) C (div_pos (mul_pos hε'0 hc) two_pos)
  obtain ⟨MX, hsm⟩ := exists_smooth_interp hδ'0 (min_le_right δ 1)
  set t := Real.tanh (δ' / 8) with ht
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, Real.tanh_lt_one _⟩
    rw [ht, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  set M := (1 + t) / (1 - t) * (π * t ^ 2 / (1 - t ^ 2))
  set E := Real.exp (2 * A) with hE
  set K₁ : ℝ≥0 := (E * max 1 MX).toNNReal with hK₁
  set c₆ : ℝ≥0 := C₆.toNNReal with hc₆
  set m : ℝ≥0∞ := ENNReal.ofReal (max 1 M) 
  set K : ℝ≥0∞ := K₁ * m + c₆ * (B * (c₆ * (K₁ * m))) with hK
  have hKtop : K ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ?_⟩
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)))
  refine ⟨K.toNNReal, fun φ μ h Λ hΛ hdens p hp v hv ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hKtop]
  have hΛ' : Sep δ' Λ := ⟨hΛ.1, fun a ha b hb hab ↦ (min_le_left _ _).trans (hΛ.2 a ha b hb hab)⟩
  have hdens' : ∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε') * discMass R μ z := by
    intro z hz
    refine (hdens z hz).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    rw [hε'R]
    linarith [min_le_left ε (1 / 2)]
  obtain ⟨F, τ, ω, hτ, hFd, hF0, -, hFup, hFlow⟩ := hF φ μ h Λ hΛ' hdens'
  have hΛc := countable_of_sep hδ'0 hΛ'
  have : Countable Λ := hΛc.to_subtype
  -- the local phases
  have hH : ∀ l : Λ, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (𝔻 ∩ {z | dd z l < 1}) ∧
      ∀ z ∈ 𝔻, dd z l < 1 → |(H z).re - φ z| ≤ A := fun l ↦ hA c φ μ h l (hΛ.1 l.property)
  choose H hHd hHA using hH
  obtain ⟨u₀, hu₀s, hfar, hnr, hdbar0, hval⟩ := hsm Λ hΛ' H hHd v
  -- the discs
  set D : ℂ → Set ℂ := fun l ↦ {z ∈ 𝔻 | TauCeti.pseudoHyperbolicExpr l z < t} with hD
  have hDm : ∀ l, MeasurableSet (D l) := fun l ↦ measurableSet_disc l t
  have hDdd : ∀ l ∈ Λ, ∀ z ∈ 𝔻, TauCeti.pseudoHyperbolicExpr l z < t ↔ dd z l < δ' / 4 :=
    fun l hl z hz ↦ pseudo_lt_tanh_iff (hΛ.1 hl) hz δ'
  have hfar0 : ∀ z ∈ 𝔻, (∀ l ∈ Λ, z ∉ D l) → ∀ l ∈ Λ, δ' / 4 ≤ dd z l := fun z hz h l hl ↦
    not_lt.1 fun h' ↦ h l hl ⟨hz, (hDdd l hl z hz).2 h'⟩
  -- pointwise bounds
  have hdd1 : δ' ≤ 1 := min_le_right _ _
  have hexp : ∀ l : Λ, ∀ z ∈ 𝔻, dd z l < δ' / 4 →
      ‖v l * cexp (H l z - H l l)‖ * Real.exp (-φ z) ≤ E * ‖wt φ v l‖ := by
    intro l z hz hl
    have h1 := (abs_le.1 (hHA l z hz (by linarith))).2
    have h2 := (abs_le.1 (hHA l l (hΛ.1 l.property) (by rw [dd_self]; exact one_pos))).1
    rw [norm_mul, Complex.norm_exp, Complex.sub_re, norm_wt, hE, mul_assoc,
      mul_left_comm (Real.exp (2 * A))]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hEK : ∀ y : ℝ, y ≤ max 1 MX → ∀ x b : ℝ, 0 ≤ x → x ≤ E * b →
      y * x ≤ (K₁ : ℝ) * b := by
    intro y hyM x b hx hxb
    rw [hK₁, Real.coe_toNNReal _ (mul_nonneg (Real.exp_pos _).le (le_trans zero_le_one
      (le_max_left _ _)))]
    refine (mul_le_mul hyM hxb hx (le_trans zero_le_one (le_max_left _ _))).trans_eq ?_
    ring
  have hb1 : ∀ l ∈ Λ, ∀ z ∈ D l, ‖wt φ u₀ z‖ₑ ≤ K₁ * ‖wt φ v l‖ₑ := by
    intro l hl z hz
    have hzl := (hDdd l hl z hz.1).1 hz.2
    refine enorm_le_of_norm_le ?_
    rw [norm_wt]
    have h1 := mul_le_mul_of_nonneg_right (hnr z hz.1 ⟨l, hl⟩ hzl).1 (Real.exp_pos (-φ z)).le
    simpa using hEK 1 (le_max_left _ _) _ _
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (h1.trans (hexp ⟨l, hl⟩ z hz.1 hzl)) |>.trans_eq' (one_mul _).symm
  set h₂ : ℂ → ℂ := fun z ↦ dbar u₀ z * (((1 - ‖z‖ ^ 2) * Real.exp (-φ z) : ℝ) : ℂ) with hh₂
  have hh₂n : ∀ z ∈ 𝔻, ‖h₂ z‖ = (1 - ‖z‖ ^ 2) * ‖dbar u₀ z‖ * Real.exp (-φ z) := by
    intro z hz
    have hz1 := mem_ball_zero_iff.1 hz
    have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [hh₂, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg h1 (Real.exp_pos _).le)]
    ring
  have hb2 : ∀ l ∈ Λ, ∀ z ∈ D l, ‖h₂ z‖ₑ ≤ K₁ * ‖wt φ v l‖ₑ := by
    intro l hl z hz
    have hzl := (hDdd l hl z hz.1).1 hz.2
    refine enorm_le_of_norm_le ?_
    have h1 := mul_le_mul_of_nonneg_right (hnr z hz.1 ⟨l, hl⟩ hzl).2 (Real.exp_pos (-φ z)).le
    rw [hh₂n z hz.1]
    refine h1.trans ?_
    rw [mul_assoc]
    exact hEK _ (le_max_right _ _) _ _
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (hexp ⟨l, hl⟩ z hz.1 hzl)
  -- the `L^p` norms
  have hac : dm1 ≪ volume.restrict 𝔻 := withDensity_absolutelyContinuous _ _
  have hu₀c : ContinuousOn u₀ 𝔻 := hu₀s.continuousOn
  have hdc : ContinuousOn (dbar u₀) 𝔻 := continuousOn_dbar isOpen_ball hu₀s
  have hexpc : ∀ ψ : ℂ → ℝ, ContinuousOn ψ 𝔻 →
      ContinuousOn (fun z ↦ (Real.exp (-ψ z) : ℂ)) 𝔻 := fun ψ hψ ↦
    continuous_ofReal.comp_continuousOn hψ.neg.rexp
  have hm1 : AEStronglyMeasurable (wt φ u₀) dm1 :=
    ((hu₀c.mul (hexpc φ h.weight.continuousOn)).aestronglyMeasurable
      measurableSet_ball).mono_ac hac
  have hh₂c : ContinuousOn h₂ 𝔻 := by
    refine hdc.mul (continuous_ofReal.comp_continuousOn ?_)
    exact (by fun_prop : Continuous fun z : ℂ ↦ 1 - ‖z‖ ^ 2).continuousOn.mul
      h.weight.continuousOn.neg.rexp
  have hm2 : AEStronglyMeasurable h₂ dm1 :=
    (hh₂c.aestronglyMeasurable measurableSet_ball).mono_ac hac
  have hvm : AEStronglyMeasurable (wt φ v) (cnt1 Λ) := by
    by_contra hc'
    rw [eLpNorm_of_not_aestronglyMeasurable hc'] at hv
    exact lt_irrefl _ hv
  set N := eLpNorm (wt φ v) p (cnt1 Λ)
  have hn1 : eLpNorm (wt φ u₀) p dm1 ≤ K₁ * m * N := by
    refine eLpNorm_dm1_le_cnt1 hΛc hΛ.1 hDm (M := M)
      (fun l hl ↦ dm1_pseudoDisc_le (hΛ.1 hl) htI) hb1 (fun z hz h' ↦ ?_) hm1 hvm hp
    rw [wt, (hfar z hz (hfar0 z hz h')).1, zero_mul]
  have hn2 : eLpNorm h₂ p dm1 ≤ K₁ * m * N := by
    refine eLpNorm_dm1_le_cnt1 hΛc hΛ.1 hDm (M := M)
      (fun l hl ↦ dm1_pseudoDisc_le (hΛ.1 hl) htI) hb2 (fun z hz h' ↦ ?_) hm2 hvm hp
    simp only [hh₂, (hfar z hz (hfar0 z hz h')).2, zero_mul]
  have hNtop : K₁ * m * N < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hv
  -- the correction
  set g : ℂ → ℂ := fun z ↦ dbar u₀ z / F z with hg
  have hFg : ∀ z ∈ 𝔻, F z * g z = dbar u₀ z ∧
      ‖g z * (((1 - ‖z‖ ^ 2) * Real.exp (-τ z) : ℝ) : ℂ)‖ ≤ C₆ * ‖h₂ z‖ := by
    intro z hz
    by_cases hd : dbar u₀ z = 0
    · simp only [hg, hd, zero_div, mul_zero, zero_mul, norm_zero, true_and]
      positivity
    obtain ⟨l, hl, hzl⟩ : ∃ l ∈ Λ, dd z l < δ' / 4 := by
      by_contra hc'
      exact hd (hfar z hz fun l hl ↦ not_lt.1 fun h' ↦ hc' ⟨l, hl, h'⟩).2
    have h8 : δ' / 8 ≤ dd z l := not_lt.1 fun h' ↦ hd (hdbar0 z hz ⟨l, hl⟩ h')
    have hfar' : ∀ l' ∈ Λ, δ' / 8 ≤ dd z l' := by
      intro l' hl'
      rcases eq_or_ne l' l with rfl | hne
      · exact h8
      have h2 := hΛ'.2 l hl l' hl' hne.symm
      have h3 := dd_le_add (hΛ.1 hl) (hΛ.1 hl') hz
      linarith
    have hlow := hFlow z hz hfar'
    have hpos : 0 < C₆⁻¹ * Real.exp (φ z - τ z) := mul_pos (inv_pos.2 hC₆) (Real.exp_pos _)
    have hFz : F z ≠ 0 := norm_pos_iff.1 (hpos.trans_le hlow)
    refine ⟨mul_div_cancel₀ _ hFz, ?_⟩
    have hz1 := mem_ball_zero_iff.1 hz
    have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h9 : Real.exp (-τ z) / ‖F z‖ ≤ C₆ * Real.exp (-φ z) := by
      rw [div_le_iff₀ (norm_pos_iff.2 hFz)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow
        (mul_nonneg hC₆.le (Real.exp_pos _).le))
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hC₆.ne', one_mul, ← Real.exp_add]
      ring_nf
    rw [hh₂n z hz, hg, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg h1 (Real.exp_pos _).le)]
    have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg h1 (norm_nonneg (dbar u₀ z)))
    refine le_trans (le_of_eq ?_) (h10.trans_eq ?_) <;> ring
  have hgm : AEStronglyMeasurable g (volume.restrict 𝔻) :=
    ((hdc.aestronglyMeasurable measurableSet_ball).aemeasurable.div
      (hFd.continuousOn.aestronglyMeasurable measurableSet_ball).aemeasurable).aestronglyMeasurable
  have haeD : ∀ᵐ z ∂dm1, z ∈ 𝔻 := hac.ae_le (ae_restrict_mem measurableSet_ball)
  have hn3 : eLpNorm (fun z ↦ g z * (((1 - ‖z‖ ^ 2) * Real.exp (-τ z) : ℝ) : ℂ)) p dm1 ≤
      c₆ * (K₁ * m * N) := by
    refine le_trans ?_ (mul_le_mul_right hn2 _)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p ?_ (haeD.mono fun z hz ↦ ?_)
    · refine (hgm.mul ?_).mono_ac hac
      refine (continuous_ofReal.comp_continuousOn ?_).aestronglyMeasurable measurableSet_ball
      exact (by fun_prop : Continuous fun z : ℂ ↦ 1 - ‖z‖ ^ 2).continuousOn.mul
        hτ.weight.continuousOn.neg.rexp
    · rw [← ofReal_norm, ← ofReal_norm, hc₆, ← ENNReal.ofReal.eq_1,
        ← ENNReal.ofReal_mul hC₆.le]
      exact ENNReal.ofReal_le_ofReal (hFg z hz).2
  obtain ⟨w, hwsol, hwn⟩ := hB τ ω hτ g hgm ⟨p, hp, hn3.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hNtop)⟩
  obtain ⟨f, hfd, hfe, hfn'⟩ := exists_correction h.weight.continuousOn (τ := τ)
    hFd hu₀s (fun z hz ↦ (hFg z hz).1) hwsol hC₆ hFup hp
  have hfn : eLpNorm (wt φ f) p dm1 ≤ K * N := by
    have h4 : eLpNorm (wt τ w) p dm1 ≤ B * (c₆ * (K₁ * m * N)) :=
      (hwn p hp).trans (mul_le_mul_right hn3 _)
    refine hfn'.trans ((add_le_add hn1 (mul_le_mul_right h4 _)).trans_eq ?_)
    rw [hK]
    ring
  refine ⟨f, ⟨hfd, hfn.trans_lt (ENNReal.mul_lt_top hKtop.lt_top hv)⟩, fun l hl ↦ ?_, hfn⟩
  -- the values at the points of `Λ`
  have hUo : IsOpen (𝔻 ∩ {z | dd z l < δ' / 8}) := isOpen_iff_mem_nhds.2 fun z hz ↦
    nhds_dd hz.1 (hΛ.1 hl) hz.2
  rw [← hval l hl]
  refine eq_of_correction hFd hu₀c hfd hfe hwsol hUo inter_subset_left (fun z hz ↦ ?_)
    ⟨hΛ.1 hl, ?_⟩ ((hF0 l (hΛ.1 hl)).2 hl)
  · simp [hg, hdbar0 z hz.1 ⟨l, hl⟩ hz.2]
  · change dd l l < δ' / 8
    rw [dd_self]
    positivity

end FRS.Disc
