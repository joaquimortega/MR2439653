/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Defs
public import FiniteRiemannSurfaces.CutOff

/-!
# Zooms: auxiliary facts on the unit disc and on measures
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS.Zoom

/-- A hyperbolic distance in the disc is small iff the pseudohyperbolic one is. -/
theorem two_mul_hyperbolicDist_lt_iff {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {L : ℝ} :
    2 * TauCeti.hyperbolicDist a b < L ↔ ‖discInvolution a b‖ < Real.tanh (L / 2) := by
  have hρ : TauCeti.pseudoHyperbolicExpr b a ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le neg_one_lt_zero (TauCeti.pseudoHyperbolicExpr_nonneg _ _),
      TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hb ha⟩
  rw [norm_discInvolution, TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_def]
  have h := Real.tanh_artanh hρ
  constructor
  · intro h'
    rw [← h]
    exact Real.tanh_strictMono (by linarith)
  · intro h'
    rw [← h] at h'
    have := Real.tanh_strictMono.lt_iff_lt.1 h'
    linarith

/-- The same in the direction used for points of a hyperbolic disc. -/
theorem norm_discInvolution_lt_tanh {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {L : ℝ}
    (h : TauCeti.hyperbolicDist a b < L) : ‖discInvolution a b‖ < Real.tanh L := by
  have h' := (two_mul_hyperbolicDist_lt_iff ha hb (L := 2 * L)).1 (by linarith)
  rwa [mul_div_cancel_left₀ L two_ne_zero] at h'

/-- In a smaller disc the pseudohyperbolic distance is controlled by the Euclidean one. -/
theorem norm_discInvolution_le_div {a b : ℂ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : ‖a‖ ≤ q) (hb : ‖b‖ ≤ q) : ‖discInvolution a b‖ ≤ ‖a - b‖ / (1 - q ^ 2) := by
  have h1 : 0 < 1 - q ^ 2 := by nlinarith
  have h2 : 1 - q ^ 2 ≤ ‖1 - conj a * b‖ := by
    have h3 : ‖conj a * b‖ ≤ q ^ 2 := by
      rw [norm_mul, RCLike.norm_conj, sq]
      exact mul_le_mul ha hb (norm_nonneg _) hq0
    have h4 := norm_sub_norm_le (1 : ℂ) (conj a * b)
    rw [norm_one] at h4
    linarith
  rw [discInvolution, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) h1 h2

/-- The pseudohyperbolic distance from `a` to a point of modulus smaller than
`(|a| - t) / (1 - t |a|)` leaves the point outside the disc of radius `t`. -/
theorem lt_norm_discInvolution {a w : ℂ} {t : ℝ} (ht1 : t < 1) (hat : t < ‖a‖)
    (ha : ‖a‖ < 1) (ht0 : 0 ≤ t) (hw : ‖w‖ < (‖a‖ - t) / (1 - t * ‖a‖)) :
    t < ‖discInvolution a w‖ ∧ ‖discInvolution a w‖ < 1 := by
  have hden : 0 < 1 - t * ‖a‖ := by nlinarith [norm_nonneg a]
  rw [lt_div_iff₀ hden] at hw
  have hw1 : ‖w‖ < 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hden.le, mul_nonneg ht0 (sub_nonneg.2 ha.le)]
  refine ⟨?_, mem_ball_zero_iff.1 (mapsTo_discInvolution ha (mem_ball_zero_iff.2 hw1))⟩
  have h3 : ‖conj a * w‖ = ‖a‖ * ‖w‖ := by rw [norm_mul, RCLike.norm_conj]
  have h4 : ‖a‖ * ‖w‖ < 1 := by nlinarith [norm_nonneg w, norm_nonneg a]
  have h5 : 0 < ‖1 - conj a * w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj a * w)
    rw [norm_one, h3] at this
    linarith
  rw [discInvolution, norm_div, lt_div_iff₀ h5]
  have h9 : (t * ‖1 - conj a * w‖) ^ 2 < ‖a - w‖ ^ 2 := by
    have key : ‖1 - conj a * w‖ ^ 2 - ‖a - w‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      have e1 : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * conj v).re := fun u v ↦ by
        simp only [Complex.sq_norm, Complex.normSq_sub]
      rw [e1, e1, norm_one, h3]
      have : (1 * conj (conj a * w)).re = (a * conj w).re := by simp
      rw [this]
      ring
    have hmono : (‖a‖ - ‖w‖) / (1 - ‖a‖ * ‖w‖) > t := by
      rw [gt_iff_lt, lt_div_iff₀ (by linarith)]
      nlinarith
    have h10 : t * (1 - ‖a‖ * ‖w‖) < ‖a‖ - ‖w‖ := by
      rwa [gt_iff_lt, lt_div_iff₀ (by linarith)] at hmono
    have h12 : 1 - ‖a‖ * ‖w‖ ≤ ‖1 - conj a * w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (conj a * w)
      rwa [norm_one, h3] at this
    have h13 : (t * (1 - ‖a‖ * ‖w‖)) ^ 2 < (‖a‖ - ‖w‖) ^ 2 :=
      pow_lt_pow_left₀ h10 (mul_nonneg ht0 (by linarith)) two_ne_zero
    have h14 : (1 - ‖a‖ * ‖w‖) ^ 2 ≤ ‖1 - conj a * w‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) h12 2
    have h15 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1.le
    rw [mul_pow] at h13 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 h15) (sub_nonneg.2 h14)]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h9

/-- **Schwarz-Pick** at the origin. -/
theorem norm_deriv_zero_le {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) (ball 0 1)) (h0 : ‖g 0‖ < 1) :
    ‖deriv g 0‖ ≤ 1 - ‖g 0‖ ^ 2 := by
  set a := g 0 with ha
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  set k : ℂ → ℂ := discInvolution a ∘ g with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := (differentiableOn_discInvolution h0).comp hg hm
  have hk0 : k 0 = 0 := by rw [hk, Function.comp_apply, ← ha, discInvolution_self]
  have hkm : MapsTo k (ball 0 1) (closedBall (k 0) 1) := fun v hv ↦ by
    rw [hk0]
    exact ball_subset_closedBall (mapsTo_discInvolution h0 (hm hv))
  have h1 := Complex.norm_deriv_le_one_of_mapsTo_ball hkd hkm one_pos
  have hg0 : DifferentiableAt ℂ g 0 := hg.differentiableAt (ball_mem_nhds _ one_pos)
  have hA : DifferentiableAt ℂ (discInvolution a) (g 0) :=
    (differentiableOn_discInvolution h0).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h0))
  have h2 : deriv k 0 = deriv (discInvolution a) a * deriv g 0 := deriv_comp 0 hA hg0
  have h3 : ‖deriv (discInvolution a) a‖ = (1 - ‖a‖ ^ 2)⁻¹ := by
    rw [norm_deriv_discInvolution h0 h0, discInvolution_self, norm_zero]
    ring
  rw [h2, norm_mul, h3, inv_mul_le_iff₀ hpos, mul_one] at h1
  exact h1

/-- `tanh 1` is at least one half. -/
theorem half_le_tanh_one : 1 / 2 ≤ Real.tanh 1 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have := Real.exp_pos 1
  rw [Real.tanh_eq, Real.exp_neg, le_div_iff₀ (by positivity)]
  have h3 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos h1
  linarith

/-- A measure multiplied by a smaller constant is smaller. -/
theorem smul_measure_le {α : Type*} [MeasurableSpace α] {c₁ c₂ : ℝ≥0∞} (h : c₁ ≤ c₂)
    (m : Measure α) : c₁ • m ≤ c₂ • m :=
  Measure.le_iff.2 fun s _ ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_left h _

/-- A measure multiplied by a constant is monotone in the measure. -/
theorem smul_measure_mono {α : Type*} [MeasurableSpace α] (c : ℝ≥0∞) {m n : Measure α}
    (h : m ≤ n) : c • m ≤ c • n :=
  Measure.le_iff.2 fun s _ ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (h s) c

/-- A density over a smaller set gives a smaller measure. -/
theorem withDensity_mono_set {s t : Set ℂ} (h : s ⊆ t) (f : ℂ → ℝ≥0∞) :
    (volume.restrict s).withDensity f ≤ (volume.restrict t).withDensity f :=
  Measure.le_iff.2 fun u hu ↦ by
    rw [withDensity_apply _ hu, withDensity_apply _ hu]
    exact lintegral_mono' (Measure.restrict_mono_measure (Measure.restrict_mono_set volume h) _)
      le_rfl

/-! ### Auxiliary facts on a finite surface -/

end FRS.Zoom
