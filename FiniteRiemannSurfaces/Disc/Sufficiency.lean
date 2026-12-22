/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SuffWeight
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

/-- C8: the density condition for the truncated Green function implies interpolation, with a
constant which does not depend on the weight, on the sequence or on `p`. -/
theorem interp_of_discSum_le (c C : ℝ≥0) (hc : 0 < c) (δ ε : ℝ) (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ K : ℝ≥0, ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) →
      ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ K := by
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  set ε' : ℝ≥0 := (min ε (1 / 2)).toNNReal with hε'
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
  -- the cut-off
  have htanh : ∀ x y : ℝ, 0 ≤ x → x < y → Real.tanh x ^ 2 < Real.tanh y ^ 2 := fun x y hx h ↦
    tanh_sq_lt_tanh_sq hx h
  set s₁ := Real.tanh (δ' / 16) ^ 2 with hs₁
  set s₂ := Real.tanh (3 * δ' / 32) ^ 2 with hs₂
  have hs12 : s₁ < s₂ := htanh _ _ (by positivity) (by linarith)
  set X : ℝ → ℝ := smoothCutoff s₁ s₂ with hX
  have hXs : ContDiff ℝ (⊤ : ℕ∞) X := contDiff_smoothCutoff _ _
  obtain ⟨MX, hMX⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hXs.continuous_deriv (by exact_mod_cast le_top)).continuousOn
  have hMX0 : 0 ≤ MX := (norm_nonneg _).trans (hMX 0 (left_mem_Icc.2 zero_le_one))
  set t := Real.tanh (δ' / 8) with ht
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, Real.tanh_lt_one _⟩
    rw [ht, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  set M := (1 + t) / (1 - t) * (π * t ^ 2 / (1 - t ^ 2)) with hM
  set E := Real.exp (2 * A) with hE
  set K₁ : ℝ≥0 := (E * max 1 MX).toNNReal with hK₁
  set c₆ : ℝ≥0 := C₆.toNNReal with hc₆
  set m : ℝ≥0∞ := ENNReal.ofReal (max 1 M) with hm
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
  -- the discs
  set D : ℂ → Set ℂ := fun l ↦ {z ∈ 𝔻 | TauCeti.pseudoHyperbolicExpr l z < t} with hD
  have hDm : ∀ l, MeasurableSet (D l) := fun l ↦ measurableSet_disc l t
  have hDdd : ∀ l ∈ Λ, ∀ z ∈ 𝔻, TauCeti.pseudoHyperbolicExpr l z < t ↔ dd z l < δ' / 4 := by
    intro l hl z hz
    have hz1 := mem_ball_zero_iff.1 hz
    have hl1 := mem_ball_zero_iff.1 (hΛ.1 hl)
    rw [dd, TauCeti.hyperbolicDist_comm, show δ' / 4 = 2 * (δ' / 8) by ring,
      mul_lt_mul_iff_right₀ two_pos]
    exact (TauCeti.hyperbolicDist_lt_iff_pseudoHyperbolicExpr_lt_tanh hz1 hl1).symm
  have hself : ∀ l : ℂ, dd l l = 0 := fun l ↦ by
    rw [dd, TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
    simp
  have htri : ∀ z ∈ 𝔻, ∀ a ∈ Λ, ∀ b ∈ Λ, dd a b ≤ dd z a + dd z b := by
    intro z hz a ha b hb
    have := TauCeti.hyperbolicDist_triangle (hΛ.1 ha) (hΛ.1 hb) hz
    rw [TauCeti.hyperbolicDist_comm a z] at this
    simp only [dd]
    linarith
  have hcont : ∀ z ∈ 𝔻, ∀ a ∈ 𝔻, ContinuousAt (fun w ↦ dd w a) z := by
    intro z hz a ha
    have hc3 : ContinuousAt (fun w ↦ TauCeti.pseudoHyperbolicExpr w a) z := by
      simp only [TauCeti.pseudoHyperbolicExpr_def]
      refine (ContinuousAt.div (f := fun w : ℂ ↦ w - a) (g := fun w : ℂ ↦ 1 - conj a * w) ?_ ?_
        (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz ha)).norm
      · exact continuousAt_id.sub continuousAt_const
      · exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
      (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 ha)
    have h0 := TauCeti.pseudoHyperbolicExpr_nonneg z a
    unfold dd
    simp only [TauCeti.hyperbolicDist_def, Real.artanh]
    refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
    · exact ((continuousAt_const.add hc3).div (continuousAt_const.sub hc3) (sub_ne_zero.2 hlt.ne')).sqrt
    · exact (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))).ne'
  have hnear : ∀ z ∈ 𝔻, ∀ a ∈ 𝔻, ∀ r, dd z a < r → 𝔻 ∩ {w | dd w a < r} ∈ 𝓝 z :=
    fun z hz a ha r h ↦
      inter_mem (isOpen_ball.mem_nhds hz) ((hcont z hz a ha).eventually_lt_const h)
  -- the smooth solution of the interpolation problem
  set χ : ℂ → ℂ → ℝ := fun l z ↦ X (‖discInvolution l z‖ ^ 2) with hχ
  have hρ : ∀ l ∈ Λ, ∀ z ∈ 𝔻, ‖discInvolution l z‖ = Real.tanh (dd z l / 2) :=
    fun l hl z hz ↦ norm_discInvolution_eq_tanh hz (hΛ.1 hl)
  have hχ0 : ∀ l ∈ Λ, ∀ z ∈ 𝔻, 3 * δ' / 16 ≤ dd z l → χ l z = 0 := by
    intro l hl z hz hd
    refine smoothCutoff_of_ge hs12 ?_
    rw [hρ l hl z hz]
    exact tanh_sq_le_tanh_sq (by positivity) (by linarith)
  have hχ1 : ∀ l ∈ Λ, ∀ z ∈ 𝔻, dd z l ≤ δ' / 8 → χ l z = 1 := by
    intro l hl z hz hd
    refine smoothCutoff_of_le hs12 ?_
    rw [hρ l hl z hz]
    exact tanh_sq_le_tanh_sq (by linarith [dd_nonneg z l]) (by linarith)
  set g₁ : Λ → ℂ → ℂ := fun l z ↦ (χ l z : ℂ) * (v l * cexp (H l z - H l l)) with hg₁
  set u₀ : ℂ → ℂ := fun z ↦ ∑' l : Λ, g₁ l z with hu₀
  -- near a point of the disc only one term can be nonzero
  have hloc : ∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 2 → u₀ =ᶠ[𝓝 z] g₁ l := by
    intro z hz l hl
    filter_upwards [hnear z hz l (hΛ.1 l.property) _ hl] with w hw
    obtain ⟨hwD, hwl : dd w l < δ' / 2⟩ := hw
    refine tsum_eq_single l fun l' hl' ↦ ?_
    have hfar : 3 * δ' / 16 ≤ dd w l' := by
      have h2 := hΛ'.2 l l.property l' l'.property fun e ↦ hl' (Subtype.ext e.symm)
      have h3 := htri w hwD l l.property l' l'.property
      linarith
    simp only [hg₁, hχ0 l' l'.property w hwD hfar, Complex.ofReal_zero, zero_mul]
  have hzero' : ∀ z ∈ 𝔻, (∀ l ∈ Λ, δ' / 4 ≤ dd z l) → u₀ =ᶠ[𝓝 z] fun _ ↦ 0 := by
    intro z hz hfar
    have h1 : ∀ᶠ w in 𝓝 z, w ∈ 𝔻 ∧ ∀ l ∈ Λ, 3 * δ' / 16 ≤ dd w l := by
      have h2 : ∀ᶠ w in 𝓝 z, dd w z < δ' / 16 :=
        (hcont z hz z hz).eventually_lt_const (by
          change dd z z < _
          rw [hself]
          positivity)
      filter_upwards [h2, isOpen_ball.mem_nhds hz] with w hw hwD
      refine ⟨hwD, fun l hl ↦ ?_⟩
      have h4 := TauCeti.hyperbolicDist_triangle hz (hΛ.1 hl) hwD
      rw [TauCeti.hyperbolicDist_comm z w] at h4
      have h5 := hfar l hl
      simp only [dd] at hw h5 ⊢
      linarith
    filter_upwards [h1] with w hw
    refine (tsum_congr fun l : Λ ↦ ?_).trans tsum_zero
    simp only [hg₁, hχ0 l l.property w hw.1 (hw.2 l l.property), Complex.ofReal_zero, zero_mul]
  have hg₁s : ∀ (l : Λ), ∀ z ∈ 𝔻, dd z l < 1 → ContDiffAt ℝ 1 (g₁ l) z := by
    intro l z hz hl
    have hl1 := mem_ball_zero_iff.1 (hΛ.1 l.property)
    have hopen := hnear z hz l (hΛ.1 l.property) 1 hl
    have hHs : ContDiffAt ℝ 1 (H l) z :=
      (((hHd l).analyticAt hopen).contDiffAt (n := 1)).restrict_scalars ℝ
    have hφs : ContDiffAt ℝ 1 (discInvolution l) z :=
      ((((differentiableOn_discInvolution hl1).analyticOnNhd isOpen_ball) z hz).contDiffAt
        (n := 1)).restrict_scalars ℝ
    have hχs : ContDiffAt ℝ 1 (χ l) z :=
      (hXs.of_le (by exact_mod_cast le_top)).contDiffAt.comp z (hφs.norm_sq ℝ)
    exact (ofRealCLM.contDiff.contDiffAt.comp z hχs).mul
      (contDiffAt_const.mul (hHs.sub contDiffAt_const).cexp)
  have hu₀s : ContDiffOn ℝ 1 u₀ 𝔻 := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hz' : ∃ l : Λ, dd z l < δ' / 4
    · obtain ⟨l, hl⟩ := hz'
      have h1 : δ' ≤ 1 := min_le_right _ _
      exact (hg₁s l z hz (by linarith)).congr_of_eventuallyEq (hloc z hz l (by linarith))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hzero' z hz fun l hl ↦ not_lt.1 fun h ↦ hz' ⟨⟨l, hl⟩, h⟩)
  -- the `∂̄` of `u₀`
  have hdbar : ∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 4 →
      dbar u₀ z = dbar (fun w ↦ (χ l w : ℂ)) z * (v l * cexp (H l z - H l l)) ∧
      u₀ z = g₁ l z := by
    intro z hz l hl
    have hl2 : dd z l < δ' / 2 := by linarith
    have he := hloc z hz l hl2
    refine ⟨?_, he.eq_of_nhds⟩
    rw [dbar_congr he]
    have hl1 := mem_ball_zero_iff.1 (hΛ.1 l.property)
    have hd1 : dd z l < 1 := hl2.trans_le (by linarith [min_le_right δ 1])
    have hφs : DifferentiableAt ℝ (discInvolution l) z :=
      ((differentiableOn_discInvolution hl1).differentiableAt
        (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
    have hχd : DifferentiableAt ℝ (fun w ↦ (χ l w : ℂ)) z := by
      refine ofRealCLM.differentiableAt.comp z ?_
      exact ((hXs.differentiable (by simp)).differentiableAt).comp z (hφs.norm_sq ℂ)
    have hhol : DifferentiableAt ℂ (fun w ↦ v l * cexp (H l w - H l l)) z := by
      have hH' : DifferentiableAt ℂ (H l) z :=
        (hHd l).differentiableAt (hnear z hz l (hΛ.1 l.property) 1 hd1)
      exact (hH'.sub_const _).cexp.const_mul _
    change dbar (fun w ↦ (χ l w : ℂ) * (v l * cexp (H l w - H l l))) z = _
    rw [dbar_mul hχd (hhol.restrictScalars ℝ), dbar_eq_zero_of_differentiableAt hhol, mul_zero,
      add_zero]
  have hdbar0 : ∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 8 → dbar u₀ z = 0 := by
    intro z hz l hl
    have hχe : (fun w ↦ (χ l w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ 1 := by
      filter_upwards [hnear z hz l (hΛ.1 l.property) _ hl] with w hw
      rw [hχ1 l l.property w hw.1 hw.2.le, Complex.ofReal_one]
    rw [(hdbar z hz l (by linarith)).1, dbar_congr hχe, dbar_const, zero_mul]
  have hdbar_far : ∀ z ∈ 𝔻, (∀ l ∈ Λ, δ' / 4 ≤ dd z l) → dbar u₀ z = 0 := by
    intro z hz hfar
    rw [dbar_congr (hzero' z hz hfar), dbar_const]
  have hfar0 : ∀ z ∈ 𝔻, (∀ l ∈ Λ, z ∉ D l) → ∀ l ∈ Λ, δ' / 4 ≤ dd z l := fun z hz h l hl ↦
    not_lt.1 fun h' ↦ h l hl ⟨hz, (hDdd l hl z hz).2 h'⟩
  -- pointwise bounds
  have hwtn : ∀ (ψ : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ), ‖wt ψ f z‖ = ‖f z‖ * Real.exp (-ψ z) :=
    fun ψ f z ↦ by
      rw [wt, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hdd1 : δ' ≤ 1 := min_le_right _ _
  have hexp : ∀ l : Λ, ∀ z ∈ 𝔻, dd z l < δ' / 4 →
      ‖v l * cexp (H l z - H l l)‖ * Real.exp (-φ z) ≤ E * ‖wt φ v l‖ := by
    intro l z hz hl
    have h1 := (abs_le.1 (hHA l z hz (by linarith))).2
    have h2 := (abs_le.1 (hHA l l (hΛ.1 l.property) (by rw [hself]; exact one_pos))).1
    rw [norm_mul, Complex.norm_exp, Complex.sub_re, hwtn, hE, mul_assoc,
      mul_left_comm (Real.exp (2 * A))]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hEK : ∀ y : ℝ, 0 ≤ y → y ≤ max 1 MX → ∀ x b : ℝ, 0 ≤ x → 0 ≤ b → x ≤ E * b →
      y * x ≤ (K₁ : ℝ) * b := by
    intro y hy hyM x b hx hb hxb
    rw [hK₁, Real.coe_toNNReal _ (mul_nonneg (Real.exp_pos _).le (le_trans zero_le_one
      (le_max_left _ _)))]
    refine (mul_le_mul hyM hxb hx (le_trans zero_le_one (le_max_left _ _))).trans_eq ?_
    ring
  have hXχ : ∀ l z, |χ l z| ≤ 1 := fun l z ↦ by
    have h := smoothCutoff_mem_Icc s₁ s₂ (‖discInvolution l z‖ ^ 2)
    exact abs_le.2 ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h.1, h.2⟩
  have henorm : ∀ (x y : ℂ), ‖x‖ ≤ K₁ * ‖y‖ → ‖x‖ₑ ≤ K₁ * ‖y‖ₑ := by
    intro x y h
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K₁.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  have hb1 : ∀ l ∈ Λ, ∀ z ∈ D l, ‖wt φ u₀ z‖ₑ ≤ K₁ * ‖wt φ v l‖ₑ := by
    intro l hl z hz
    have hzl := (hDdd l hl z hz.1).1 hz.2
    refine henorm _ _ ?_
    rw [hwtn, (hdbar z hz.1 ⟨l, hl⟩ hzl).2]
    simp only [hg₁]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact hEK _ (abs_nonneg _) ((hXχ _ _).trans (le_max_left _ _)) _ _
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _) (hexp ⟨l, hl⟩ z hz.1 hzl)
  have hdχ : ∀ l ∈ Λ, ∀ z ∈ 𝔻, (1 - ‖z‖ ^ 2) * ‖dbar (fun w ↦ (χ l w : ℂ)) z‖ ≤ MX := by
    intro l hl z hz
    have hl1 := mem_ball_zero_iff.1 (hΛ.1 hl)
    have hz1 := mem_ball_zero_iff.1 hz
    have hφ1 : ‖discInvolution l z‖ < 1 := mem_ball_zero_iff.1 (mapsTo_discInvolution hl1 hz)
    have hXd : DifferentiableAt ℝ X (‖discInvolution l z‖ ^ 2) :=
      (hXs.differentiable (by simp)).differentiableAt
    have hhol : DifferentiableAt ℂ (discInvolution l) z :=
      (differentiableOn_discInvolution hl1).differentiableAt (isOpen_ball.mem_nhds hz)
    have hf : DifferentiableAt ℝ (cplx fun u ↦ X (‖u‖ ^ 2)) (discInvolution l z) :=
      ofRealCLM.differentiableAt.comp _ (hXd.comp (f := fun u : ℂ ↦ ‖u‖ ^ 2) _
        (differentiableAt_id.norm_sq ℂ))
    have e : dbar (fun w ↦ (χ l w : ℂ)) z =
        ((deriv X (‖discInvolution l z‖ ^ 2) : ℝ) : ℂ) * discInvolution l z *
          conj (deriv (discInvolution l) z) := by
      rw [show (fun w ↦ (χ l w : ℂ)) = fun w ↦ (cplx fun u ↦ X (‖u‖ ^ 2)) (discInvolution l w)
        from rfl, dbar_comp_of_differentiableAt hf hhol, dbar_cplx_comp_norm_sq hXd]
    have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h2 : 0 ≤ 1 - ‖discInvolution l z‖ ^ 2 := by
      nlinarith [norm_nonneg (discInvolution l z)]
    have h3 : ‖deriv X (‖discInvolution l z‖ ^ 2)‖ ≤ MX :=
      hMX _ ⟨sq_nonneg _, by nlinarith [norm_nonneg (discInvolution l z)]⟩
    rw [e, norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj,
      norm_deriv_discInvolution hl1 hz1]
    have h4 : (1 - ‖z‖ ^ 2) * (‖deriv X (‖discInvolution l z‖ ^ 2)‖ * ‖discInvolution l z‖ *
        ((1 - ‖discInvolution l z‖ ^ 2) / (1 - ‖z‖ ^ 2))) =
        ‖deriv X (‖discInvolution l z‖ ^ 2)‖ * ‖discInvolution l z‖ *
          (1 - ‖discInvolution l z‖ ^ 2) := by
      field_simp
    rw [h4]
    refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by nlinarith [sq_nonneg ‖discInvolution l z‖])).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hφ1.le).trans h3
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
    have hz1 := mem_ball_zero_iff.1 hz.1
    have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    refine henorm _ _ ?_
    rw [hh₂n z hz.1, (hdbar z hz.1 ⟨l, hl⟩ hzl).1, norm_mul, ← mul_assoc, mul_assoc]
    exact hEK _ (mul_nonneg h1 (norm_nonneg _)) ((hdχ l hl z hz.1).trans (le_max_right _ _)) _ _
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _) (hexp ⟨l, hl⟩ z hz.1 hzl)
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
  set N := eLpNorm (wt φ v) p (cnt1 Λ) with hN
  have hn1 : eLpNorm (wt φ u₀) p dm1 ≤ K₁ * m * N := by
    refine eLpNorm_dm1_le_cnt1 hΛc hΛ.1 hDm (M := M)
      (fun l hl ↦ dm1_pseudoDisc_le (hΛ.1 hl) htI) hb1 (fun z hz h' ↦ ?_) hm1 hvm hp
    rw [wt, (hzero' z hz (hfar0 z hz h')).eq_of_nhds, zero_mul]
  have hn2 : eLpNorm h₂ p dm1 ≤ K₁ * m * N := by
    refine eLpNorm_dm1_le_cnt1 hΛc hΛ.1 hDm (M := M)
      (fun l hl ↦ dm1_pseudoDisc_le (hΛ.1 hl) htI) hb2 (fun z hz h' ↦ ?_) hm2 hvm hp
    simp only [hh₂, hdbar_far z hz (hfar0 z hz h'), zero_mul]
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
      exact hd (hdbar_far z hz fun l hl ↦ not_lt.1 fun h' ↦ hc' ⟨l, hl, h'⟩)
    have h8 : δ' / 8 ≤ dd z l := not_lt.1 fun h' ↦ hd (hdbar0 z hz ⟨l, hl⟩ h')
    have hfar : ∀ l' ∈ Λ, δ' / 8 ≤ dd z l' := by
      intro l' hl'
      rcases eq_or_ne l' l with rfl | hne
      · exact h8
      have h2 := hΛ'.2 l hl l' hl' hne.symm
      have h3 := htri z hz l hl l' hl'
      linarith
    have hlow := hFlow z hz hfar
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
  have hf₀ : IsWeakDbarSol 𝔻 (fun z ↦ u₀ z - F z * w z) 0 := by
    refine ((isWeakDbarSol_of_contDiffOn isOpen_ball hu₀s).sub
      (hwsol.mul_of_differentiableOn isOpen_ball hFd)).congr measurableSet_ball
      (fun _ _ ↦ rfl) fun z hz ↦ ?_
    simp [(hFg z hz).1]
  obtain ⟨f, hfd, hfe⟩ := hf₀.exists_differentiableOn_ae_eq isOpen_ball
  have hwm : AEStronglyMeasurable (wt τ w) dm1 :=
    (hwsol.1.aestronglyMeasurable.mul
      ((hexpc τ hτ.weight.continuousOn).aestronglyMeasurable measurableSet_ball)).mono_ac hac
  have hfn : eLpNorm (wt φ f) p dm1 ≤ K * N := by
    have h1 : eLpNorm (wt φ f) p dm1 ≤
        eLpNorm (wt φ u₀) p dm1 + c₆ * eLpNorm (wt τ w) p dm1 := by
      set k : ℂ → ℂ := fun z ↦ -(F z * w z) * (Real.exp (-φ z) : ℂ) with hk
      have hkm : AEStronglyMeasurable k dm1 :=
        ((((hFd.continuousOn.aestronglyMeasurable measurableSet_ball).mul
          hwsol.1.aestronglyMeasurable).neg).mul ((hexpc φ h.weight.continuousOn
          ).aestronglyMeasurable measurableSet_ball)).mono_ac hac
      have e : wt φ f =ᵐ[dm1] wt φ u₀ + k := by
        filter_upwards [hac.ae_le hfe] with z hz
        simp only [wt, hk, Pi.add_apply, ← hz]
        ring
      rw [eLpNorm_congr_ae e]
      refine (eLpNorm_add_le hp).trans (add_le_add le_rfl ?_)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hkm (haeD.mono fun z hz ↦ ?_)
      rw [← ofReal_norm, ← ofReal_norm, hc₆, ← ENNReal.ofReal.eq_1, ← ENNReal.ofReal_mul hC₆.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hwtn, hk, norm_mul, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have h2 := mul_le_mul_of_nonneg_right (hFup z hz)
        (mul_nonneg (norm_nonneg (w z)) (Real.exp_pos (-φ z)).le)
      refine le_trans (le_of_eq (by ring)) (h2.trans_eq ?_)
      have h3 : Real.exp (φ z - τ z) * Real.exp (-φ z) = Real.exp (-τ z) := by
        rw [← Real.exp_add]
        ring_nf
      rw [← h3]
      ring
    refine h1.trans ?_
    have h4 : eLpNorm (wt τ w) p dm1 ≤ B * (c₆ * (K₁ * m * N)) :=
      (hwn p hp).trans (mul_le_mul_right hn3 _)
    refine (add_le_add hn1 (mul_le_mul_right h4 _)).trans_eq ?_
    rw [hK]
    ring
  refine ⟨f, ⟨hfd, hfn.trans_lt (ENNReal.mul_lt_top hKtop.lt_top hv)⟩, fun l hl ↦ ?_, hfn⟩
  -- the values at the points of `Λ`
  set U := 𝔻 ∩ {z | dd z l < δ' / 8} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz ↦ hnear z hz.1 l (hΛ.1 hl) _ hz.2
  have hlU : l ∈ U := ⟨hΛ.1 hl, by
    change dd l l < δ' / 8
    rw [hself]
    positivity⟩
  have hUD : U ⊆ 𝔻 := inter_subset_left
  have hwU : IsWeakDbarSol U w 0 :=
    (hwsol.mono hUD).congr hUo.measurableSet (fun _ _ ↦ rfl) fun z hz ↦ by
      simp [hg, hdbar0 z hz.1 ⟨l, hl⟩ hz.2]
  obtain ⟨w', hw'd, hw'e⟩ := hwU.exists_differentiableOn_ae_eq hUo
  have heq : EqOn f (fun z ↦ u₀ z - F z * w' z) U := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hUo (hfd.continuousOn.mono hUD)
      ((hu₀c.mono hUD).sub ((hFd.continuousOn.mono hUD).mul hw'd.continuousOn))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUD hfe, hw'e] with z h1 h2
    rw [← h1, h2]
  have hll : dd l l < δ' / 4 := by
    rw [hself]
    positivity
  rw [heq hlU]
  simp only
  rw [(hF0 l (hΛ.1 hl)).2 hl, zero_mul, sub_zero, (hdbar l (hΛ.1 hl) ⟨l, hl⟩ hll).2]
  simp only [hg₁]
  rw [hχ1 l hl l (hΛ.1 hl) (by rw [hself]; positivity), sub_self, Complex.exp_zero,
    Complex.ofReal_one, one_mul, mul_one]

end FRS.Disc
