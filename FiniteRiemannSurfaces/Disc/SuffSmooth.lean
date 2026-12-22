/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SuffWeight
public import FiniteRiemannSurfaces.Disc.Local

/-!
# The smooth solution of an interpolation problem in the disc (blueprint M13, part C)

Given local holomorphic phases near the points of a separated sequence, the values are glued
with a cut-off into a function of class `C¹` on the disc.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate Real

namespace FRS.Disc

/-- The distance `dd` vanishes on the diagonal. -/
theorem dd_self (z : ℂ) : dd z z = 0 := by
  rw [dd, TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
  simp

/-- The triangle inequality for `dd`, in the form used to separate the small discs. -/
theorem dd_le_add {a b z : ℂ} (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) (hz : z ∈ 𝔻) :
    dd a b ≤ dd z a + dd z b := by
  have := TauCeti.hyperbolicDist_triangle ha hb hz
  rw [TauCeti.hyperbolicDist_comm a z] at this
  simp only [dd]
  linarith

/-- The distance to a point of the disc is continuous on the disc. -/
theorem continuousAt_dd {z a : ℂ} (hz : z ∈ 𝔻) (ha : a ∈ 𝔻) :
    ContinuousAt (fun w ↦ dd w a) z := by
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
  · exact ((continuousAt_const.add hc3).div (continuousAt_const.sub hc3)
      (sub_ne_zero.2 hlt.ne')).sqrt
  · exact (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))).ne'

/-- A small disc for `dd` is a neighbourhood of each of its points. -/
theorem nhds_dd {z a : ℂ} {r : ℝ} (hz : z ∈ 𝔻) (ha : a ∈ 𝔻) (h : dd z a < r) :
    𝔻 ∩ {w | dd w a < r} ∈ 𝓝 z :=
  inter_mem (isOpen_ball.mem_nhds hz) ((continuousAt_dd hz ha).eventually_lt_const h)

/-- The interpolation problem has a solution of class `C¹`, supported near the points, whose
`∂̄` vanishes near them, with bounds depending only on the separation constant. -/
theorem exists_smooth_interp {δ' : ℝ} (hδ'0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    ∃ MX : ℝ, ∀ Λ, Sep δ' Λ → ∀ H : Λ → ℂ → ℂ,
      (∀ l : Λ, DifferentiableOn ℂ (H l) (𝔻 ∩ {z | dd z l < 1})) → ∀ v : ℂ → ℂ,
      ∃ u₀ : ℂ → ℂ, ContDiffOn ℝ 1 u₀ 𝔻 ∧
        (∀ z ∈ 𝔻, (∀ l ∈ Λ, δ' / 4 ≤ dd z l) → u₀ z = 0 ∧ dbar u₀ z = 0) ∧
        (∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 4 →
          ‖u₀ z‖ ≤ ‖v l * cexp (H l z - H l l)‖ ∧
          (1 - ‖z‖ ^ 2) * ‖dbar u₀ z‖ ≤ MX * ‖v l * cexp (H l z - H l l)‖) ∧
        (∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 8 → dbar u₀ z = 0) ∧ ∀ l ∈ Λ, u₀ l = v l := by
  set s₁ := Real.tanh (δ' / 16) ^ 2
  set s₂ := Real.tanh (3 * δ' / 32) ^ 2
  have hs12 : s₁ < s₂ := tanh_sq_lt_tanh_sq (by positivity) (by linarith)
  set X : ℝ → ℝ := smoothCutoff s₁ s₂
  have hXs : ContDiff ℝ (⊤ : ℕ∞) X := contDiff_smoothCutoff _ _
  obtain ⟨MX, hMX⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hXs.continuous_deriv (by exact_mod_cast le_top)).continuousOn
  refine ⟨MX, fun Λ hΛ H hHd v ↦ ?_⟩
  set χ : ℂ → ℂ → ℝ := fun l z ↦ X (‖discInvolution l z‖ ^ 2)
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
  set u₀ : ℂ → ℂ := fun z ↦ ∑' l : Λ, g₁ l z 
  -- near a point of the disc only one term can be nonzero
  have hloc : ∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 2 → u₀ =ᶠ[𝓝 z] g₁ l := by
    intro z hz l hl
    filter_upwards [nhds_dd hz (hΛ.1 l.property) hl] with w hw
    obtain ⟨hwD, hwl : dd w l < δ' / 2⟩ := hw
    refine tsum_eq_single l fun l' hl' ↦ ?_
    have hfar : 3 * δ' / 16 ≤ dd w l' := by
      have h2 := hΛ.2 l l.property l' l'.property fun e ↦ hl' (Subtype.ext e.symm)
      have h3 := dd_le_add (hΛ.1 l.property) (hΛ.1 l'.property) hwD
      linarith
    simp only [hg₁, hχ0 l' l'.property w hwD hfar, Complex.ofReal_zero, zero_mul]
  have hzero' : ∀ z ∈ 𝔻, (∀ l ∈ Λ, δ' / 4 ≤ dd z l) → u₀ =ᶠ[𝓝 z] fun _ ↦ 0 := by
    intro z hz hfar
    have h1 : ∀ᶠ w in 𝓝 z, w ∈ 𝔻 ∧ ∀ l ∈ Λ, 3 * δ' / 16 ≤ dd w l := by
      have h2 : ∀ᶠ w in 𝓝 z, dd w z < δ' / 16 :=
        (continuousAt_dd hz hz).eventually_lt_const (by
          change dd z z < _
          rw [dd_self]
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
    have hopen := nhds_dd hz (hΛ.1 l.property) hl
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
    have hd1 : dd z l < 1 := hl2.trans_le (by linarith)
    have hφs : DifferentiableAt ℝ (discInvolution l) z :=
      ((differentiableOn_discInvolution hl1).differentiableAt
        (isOpen_ball.mem_nhds hz)).restrictScalars ℝ
    have hχd : DifferentiableAt ℝ (fun w ↦ (χ l w : ℂ)) z := by
      refine ofRealCLM.differentiableAt.comp z ?_
      exact ((hXs.differentiable (by simp)).differentiableAt).comp z (hφs.norm_sq ℂ)
    have hhol : DifferentiableAt ℂ (fun w ↦ v l * cexp (H l w - H l l)) z := by
      have hH' : DifferentiableAt ℂ (H l) z :=
        (hHd l).differentiableAt (nhds_dd hz (hΛ.1 l.property) hd1)
      exact (hH'.sub_const _).cexp.const_mul _
    change dbar (fun w ↦ (χ l w : ℂ) * (v l * cexp (H l w - H l l))) z = _
    rw [dbar_mul hχd (hhol.restrictScalars ℝ), dbar_eq_zero_of_differentiableAt hhol, mul_zero,
      add_zero]
  have hdbar0 : ∀ z ∈ 𝔻, ∀ l : Λ, dd z l < δ' / 8 → dbar u₀ z = 0 := by
    intro z hz l hl
    have hχe : (fun w ↦ (χ l w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ 1 := by
      filter_upwards [nhds_dd hz (hΛ.1 l.property) hl] with w hw
      rw [hχ1 l l.property w hw.1 hw.2.le, Complex.ofReal_one]
    rw [(hdbar z hz l (by linarith)).1, dbar_congr hχe, dbar_const, zero_mul]
  have hdbar_far : ∀ z ∈ 𝔻, (∀ l ∈ Λ, δ' / 4 ≤ dd z l) → dbar u₀ z = 0 := by
    intro z hz hfar
    rw [dbar_congr (hzero' z hz hfar), dbar_const]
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
  have hXχ : ∀ l z, |χ l z| ≤ 1 := fun l z ↦ by
    have h := smoothCutoff_mem_Icc s₁ s₂ (‖discInvolution l z‖ ^ 2)
    exact abs_le.2 ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans h.1, h.2⟩
  refine ⟨u₀, hu₀s, fun z hz hfar ↦ ⟨(hzero' z hz hfar).eq_of_nhds, hdbar_far z hz hfar⟩,
    fun z hz l hl ↦ ⟨?_, ?_⟩, hdbar0, fun l hl ↦ ?_⟩
  · rw [(hdbar z hz l hl).2]
    simp only [hg₁]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hXχ _ _)
  · rw [(hdbar z hz l hl).1, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdχ l l.property z hz) (norm_nonneg _)
  · have hll : dd l l < δ' / 4 := by
      rw [dd_self]
      positivity
    rw [(hdbar l (hΛ.1 hl) ⟨l, hl⟩ hll).2]
    simp only [hg₁]
    rw [hχ1 l hl l (hΛ.1 hl) (by rw [dd_self]; positivity), sub_self, Complex.exp_zero,
      Complex.ofReal_one, one_mul, mul_one]

end FRS.Disc
