/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.CutOff
public import FiniteRiemannSurfaces.LpNorm

/-!
# A multiplier in the space, for the `L^p` norms (blueprint M09, G5)

For `p < ∞` the multiplier of Lemma 5 for the weight itself is not in the space, because the
integral of `(1 - |ζ|²)⁻¹` over the disc diverges. A multiplier for the weight plus a small
multiple of `log (1 - |ζ|²)` near the ends is.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

/-- The powers `(1 - |ζ|²)^(α - 1)`, `α > 0`, are integrable on the unit disc. -/
private theorem integrableOn_one_sub_norm_sq_rpow {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ (α - 1)) (ball 0 1) := by
  set g : ℝ → ℝ := (Iio 1).indicator fun y ↦ (1 - y ^ 2) ^ (α - 1) with hg
  have h1d : IntegrableOn (fun y : ℝ ↦ y * (1 - y ^ 2) ^ (α - 1)) (Ioc 0 1) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg
      (g := fun y ↦ -((1 - y ^ 2) ^ α) / (2 * α)) ?_ (fun y hy ↦ ?_) fun y hy ↦ ?_
    · refine (Continuous.neg ?_).continuousOn.div_const _
      exact (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hα.le
    · have h0 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      have h := ((((hasDerivAt_pow 2 y).const_sub 1).rpow_const (p := α) (Or.inl h0)).neg).div_const
        (2 * α)
      refine h.congr_deriv ?_
      have := hα.ne'
      field_simp
      ring
    · exact mul_nonneg hy.1.le (Real.rpow_nonneg (by nlinarith [hy.1, hy.2]) _)
  have h2 : Integrable fun z : ℂ ↦ g ‖z‖ := by
    rw [integrable_fun_norm_addHaar volume (f := g), Complex.finrank_real_complex]
    have e : (fun y : ℝ ↦ y ^ (2 - 1) • g y)
        = (Iio 1).indicator fun y ↦ y * (1 - y ^ 2) ^ (α - 1) := by
      funext y
      by_cases hy : y ∈ Iio (1 : ℝ) <;> simp [hg, hy]
    rw [e, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact h1d.mono_set Ioo_subset_Ioc_self
  refine h2.integrableOn.congr_fun (fun z hz ↦ ?_) measurableSet_ball
  exact indicator_of_mem (show ‖z‖ ∈ Iio (1 : ℝ) from mem_ball_zero_iff.1 hz) _

/-- A positive power of `1 - |ζ|²` is in `L^p (dm / (1 - |ζ|²))`. -/
private theorem eLpNorm_indicator_one_sub_lt_top {κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) :
    eLpNorm ((ball (0 : ℂ) 1).indicator fun z ↦ (1 - ‖z‖ ^ 2) ^ κ) p Disc.dm1 < ⊤ := by
  have hp0 : p ≠ 0 := (one_pos.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hm : Measurable ((ball (0 : ℂ) 1).indicator fun z ↦ (1 - ‖z‖ ^ 2) ^ κ) :=
    (by fun_prop : Measurable fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ κ).indicator measurableSet_ball
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp' hm.aestronglyMeasurable, Disc.dm1,
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
  have hi := (integrableOn_one_sub_norm_sq_rpow (mul_pos hκ hpr)).hasFiniteIntegral
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_) hi
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h0 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [Pi.mul_apply, indicator_of_mem hz, Real.eNorm_of_nonneg (Real.rpow_nonneg h0.le _),
    Real.eNorm_of_nonneg (Real.rpow_nonneg h0.le _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h0.le _) hpr.le,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul h0.le, Real.rpow_sub_one h0.ne',
    one_div_mul_eq_div]

/-- A disc weight stays a disc weight after adding a small multiple of `log (1 - |ζ|²)`. -/
private theorem exists_smaller_discWeight {Φ : ℂ → ℝ} {m : Measure ℂ} (hw : IsDiscWeight Φ m) :
    ∃ κ > (0 : ℝ), ∃ ν : Measure ℂ,
      IsDiscWeight (fun ζ ↦ Φ ζ + κ * Real.log (1 - ‖ζ‖ ^ 2)) ν := by
  obtain ⟨a, b, ha, hl, hu⟩ := hw.bounds
  have hA : hyperbolicArea.restrict (ball (0 : ℂ) 1) = hyperbolicArea := by
    rw [hyperbolicArea, restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, inter_self]
  obtain ⟨ν, hν, -, hl', hu'⟩ := IsSubharmonicWeight_sub_area (Ω := ball 0 1) (a := a / 2)
    (b := b) (s := a / 2) isOpen_ball Subset.rfl (half_pos ha) (half_pos ha).le hw.weight
    (by rwa [add_halves, hA]) hu
  rw [hA] at hl'
  refine ⟨a / 2 / 4, by positivity, ν, hν, a / 2, b, half_pos ha, hl', hu'⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
  [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X}

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] in
/-- Weights given on the discs of the ends are glued, by cut-offs, to a continuous weight on the
surface which agrees with them near the ends. -/
private theorem exists_glued_weight {Ψ : Fin S.numEnds → ℂ → ℝ}
    (hΨ : ∀ i, ContinuousOn (Ψ i) (ball 0 1)) :
    ∃ (φ' : X → ℝ) (r : Fin S.numEnds → ℝ), ContinuousOn φ' S.carrier ∧
      (∀ i, r i ∈ Ioo (S.inner i) 1) ∧ ∀ i, ∀ x ∈ S.funnel i (r i), φ' x = Ψ i (S.collar i x) := by
  have hin := S.inner_mem
  set t : Fin S.numEnds → ℝ := fun i ↦ (1 + S.inner i) / 2
  have ht : ∀ i, t i ∈ Ioo (S.inner i) 1 := fun i ↦ by
    simp only [t]
    constructor <;> linarith [(hin i).2]
  set s : Fin S.numEnds → ℝ := fun i ↦ 2 * TauCeti.hyperbolicDist 0 (t i : ℂ) + 1
  have hs : ∀ i, 2 * TauCeti.hyperbolicDist 0 (t i : ℂ) < s i := fun i ↦ lt_add_one _
  set φ' : X → ℝ := fun x ↦ ∑ i, S.cutOff i (s i) 1 x * Ψ i (S.collar i x) with hφ'
  have hφc : ContinuousOn φ' S.carrier := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    refine S.continuousOn_cutOff_mul (ht i) (hs i) zero_le_one ?_
    refine (hΨ i).comp ((S.collar i).continuousOn.mono fun x hx ↦ hx.1)
      fun x hx ↦ mem_ball_zero_iff.2 hx.2.2
  -- the radii where the glued weight is the weight of the disc
  set r : Fin S.numEnds → ℝ := fun i ↦ max (t i) (Real.tanh ((s i + 1) / 2))
  have hr1 : ∀ i, r i < 1 := fun i ↦ max_lt (ht i).2 (Real.tanh_lt_one _)
  have hrt : ∀ i, r i ∈ Ioo (S.inner i) 1 := fun i ↦
    ⟨(ht i).1.trans_le (le_max_left _ _), hr1 i⟩
  have hφeq : ∀ i, ∀ x ∈ S.funnel i (r i), φ' x = Ψ i (S.collar i x) := by
    intro i x hx
    have hxin : x ∈ S.funnel i (S.inner i) := ⟨hx.1, (hrt i).1.trans hx.2.1, hx.2.2⟩
    have h1 : S.cutOff i (s i) 1 x = 1 := by
      refine FiniteSurface.cutOff_eq_one one_pos hxin ?_
      have h2 : Real.tanh ((s i + 1) / 2) < ‖S.collar i x‖ :=
        (le_max_right _ _).trans_lt hx.2.1
      have h3 := Real.strictMonoOn_artanh ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
        ⟨lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _), hx.2.2⟩ h2
      rw [Real.artanh_tanh] at h3
      rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]
      linarith
    simp only [hφ']
    rw [Finset.sum_eq_single i _ (by simp), h1, one_mul]
    intro j _ hj
    rw [FiniteSurface.cutOff_of_notMem, zero_mul]
    intro hxj
    exact (S.disjoint_collar hj).ne_of_mem hxj.1 hx.1 rfl
  exact ⟨φ', r, hφc, hrt, hφeq⟩

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A holomorphic function bounded near the end `i` by `e^Φ (1 - |ψ_i|²)^κ`, restricted to the
funnel, has finite norm, if `p < ∞`. -/
private theorem norm_funnel_lt_top {N : (X → ℂ) → ℝ≥0∞} {i : Fin S.numEnds} {Φ : ℂ → ℝ}
    (hΦc : ContinuousOn Φ (ball 0 1)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hcmp : CompareNorm S i N (lpNorm (ball 0 1) Φ Disc.dm1 p)) {r : ℝ}
    (hr : r ∈ Ioo (S.inner i) 1) {κ C : ℝ} (hκ : 0 < κ) {f : X → ℂ}
    (hfd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier)
    (hfC : ∀ x ∈ S.funnel i r, ‖f x‖
      ≤ C * Real.exp (Φ (S.collar i x) + κ * Real.log (1 - ‖S.collar i x‖ ^ 2))) :
    N ((S.funnel i r).indicator f) < ⊤ := by
  have hfS : S.funnel i r ⊆ S.carrier := S.funnel_subset_carrier r
  set g : X → ℂ := (S.funnel i r).indicator f
  have hgm : MeasOn S.carrier g :=
    measOn_indicator (FiniteSurface.isOpen_funnel r) hfS (hfd.continuousOn.mono hfS)
  obtain ⟨k, hk⟩ := hcmp r hr
  refine ((hk g hgm fun x _ hx ↦ indicator_of_notMem hx _).2).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
  set A := {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1}
  set h := (ball (0 : ℂ) 1).indicator fun z ↦ (1 - ‖z‖ ^ 2) ^ κ with hh
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hAt : A ⊆ (S.collar i).target := fun ζ hζ ↦ by
    rw [S.collar_target i]
    exact ⟨hr.1.trans hζ.1,
      hζ.2.trans ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
  have hAf : ∀ ζ ∈ A, (S.collar i).symm ζ ∈ S.funnel i r ∧
      S.collar i ((S.collar i).symm ζ) = ζ := fun ζ hζ ↦ by
    have h := (S.collar i).right_inv (hAt hζ)
    exact ⟨⟨(S.collar i).map_target (hAt hζ), by rw [h]; exact hζ⟩, h⟩
  have hgA : Measurable (A.indicator (g ∘ (S.collar i).symm)) :=
    measurable_indicator_comp_symm _ hAo hAt (fun ζ hζ ↦ hfS (hAf ζ hζ).1) (hgm)
  have hwm : Measurable ((ball (0 : ℂ) 1).indicator fun z ↦ (Real.exp (-Φ z) : ℂ)) := by
    have := measOn_of_continuousOn (V := ball (0 : ℂ) 1) isOpen_ball
      (f := fun z ↦ (Real.exp (-Φ z) : ℂ)) (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn hΦc.neg))
    exact this
  have hmeas : AEStronglyMeasurable ((ball (0 : ℂ) 1).indicator fun z ↦
      A.indicator (g ∘ (S.collar i).symm) z * (Real.exp (-Φ z) : ℂ)) Disc.dm1 := by
    have e : ((ball (0 : ℂ) 1).indicator fun z ↦
        A.indicator (g ∘ (S.collar i).symm) z * (Real.exp (-Φ z) : ℂ))
        = fun z ↦ A.indicator (g ∘ (S.collar i).symm) z
          * (ball (0 : ℂ) 1).indicator (fun z ↦ (Real.exp (-Φ z) : ℂ)) z := by
      funext z
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [hz, -mem_ball, -Complex.ofReal_exp]
    rw [e]
    exact (hgA.mul hwm).aestronglyMeasurable
  have hC0 : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  have hbound : ∀ z, ‖(ball (0 : ℂ) 1).indicator (fun z ↦
      A.indicator (g ∘ (S.collar i).symm) z * (Real.exp (-Φ z) : ℂ)) z‖
        ≤ max C 0 * ‖h z‖ := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    swap
    · rw [indicator_of_notMem hz, norm_zero]
      exact mul_nonneg hC0 (norm_nonneg _)
    rw [indicator_of_mem hz, hh, indicator_of_mem hz]
    by_cases hzA : z ∈ A
    swap
    · rw [indicator_of_notMem hzA, zero_mul, norm_zero]
      exact mul_nonneg hC0 (norm_nonneg _)
    obtain ⟨hx, hψx⟩ := hAf z hzA
    have h0 : 0 < 1 - ‖z‖ ^ 2 := by
      have : ‖z‖ < 1 := hzA.2
      nlinarith [norm_nonneg z]
    have h1 := hfC _ hx
    rw [hψx] at h1
    have h2 : Real.exp (Φ z + κ * Real.log (1 - ‖z‖ ^ 2)) = Real.exp (Φ z) * (1 - ‖z‖ ^ 2) ^ κ := by
      rw [Real.rpow_def_of_pos h0, ← Real.exp_add, mul_comm (Real.log _)]
    rw [indicator_of_mem hzA, Function.comp_apply,
      show g ((S.collar i).symm z) = f ((S.collar i).symm z) from indicator_of_mem hx _,
      norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg h0.le _), Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    refine h1.trans ?_
    rw [h2, mul_assoc, mul_comm (Real.exp (Φ z))]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (.of_forall hbound) p).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact eLpNorm_indicator_one_sub_lt_top (hκ) hp hp'

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A continuous function on the surface whose restrictions to funnels of the ends have finite
norm has finite norm. -/
private theorem norm_lt_top_of_funnels (hc : IsCompact (closure S.carrier))
    {N : (X → ℂ) → ℝ≥0∞} (hN : IsWeightedNorm S.carrier N) {f : X → ℂ}
    (hfc : ContinuousOn f S.carrier) {r : Fin S.numEnds → ℝ} (hr1 : ∀ i, r i < 1)
    (hfr : ∀ i, N ((S.funnel i (r i)).indicator f) < ⊤) : N f < ⊤ := by
  have hfm : MeasOn S.carrier f := measOn_of_continuousOn S.isOpen_carrier hfc
  set g : Fin S.numEnds → X → ℂ := fun i ↦ (S.funnel i (r i)).indicator f
  have hgm : ∀ i, MeasOn S.carrier (g i) := fun i ↦
    measOn_indicator (FiniteSurface.isOpen_funnel _) (S.funnel_subset_carrier _)
      (hfc.mono (S.funnel_subset_carrier _))
  -- the part in the core
  obtain ⟨K₀, hK₀S, hK₀, hK₀f⟩ := exists_compact_compl_funnels (S := S) hc hr1
  obtain ⟨M, hM⟩ := hK₀.exists_bound_of_continuousOn (hfc.mono hK₀S)
  set g₀ : X → ℂ := f - ∑ i, g i with hg₀
  have hg₀m : MeasOn S.carrier g₀ := by
    have h := Measurable.sub hfm (MeasOn.sum (V := S.carrier) Finset.univ fun i _ ↦ hgm i)
    have e : S.carrier.indicator g₀
        = S.carrier.indicator f - S.carrier.indicator (∑ i, g i) :=
      indicator_sub' _ _ _
    rwa [MeasOn, e]
  have hK₀m : MeasOn S.carrier (K₀.indicator (1 : X → ℂ)) := by
    rw [MeasOn, indicator_indicator, inter_eq_right.2 hK₀S]
    exact measurable_const.indicator hK₀.isClosed.measurableSet
  have hg₀N : N g₀ < ⊤ := by
    have hle : ∀ x ∈ S.carrier, ‖g₀ x‖ ≤ max M 0 * ‖K₀.indicator (1 : X → ℂ) x‖ := by
      intro x hx
      by_cases h : ∃ i, x ∈ S.funnel i (r i)
      · obtain ⟨i, hi⟩ := h
        have e : g₀ x = 0 := by
          rw [hg₀, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single i _ (by simp),
            show g i x = f x from indicator_of_mem hi _, sub_self]
          intro j _ hj
          change (S.funnel j (r j)).indicator f x = 0
          exact indicator_of_notMem (fun hxj : x ∈ S.funnel j (r j) ↦
            (S.disjoint_collar hj).ne_of_mem hxj.1 hi.1 rfl) _
        rw [e, norm_zero]
        exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
      have hxK : x ∈ K₀ := by_contra fun h' ↦ h (hK₀f x hx h')
      have e : g₀ x = f x := by
        rw [hg₀, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_zero, sub_zero]
        exact fun i _ ↦ indicator_of_notMem (not_exists.1 h i) _
      rw [e, indicator_of_mem hxK, Pi.one_apply, norm_one, mul_one]
      exact (hM x hxK).trans (le_max_left _ _)
    refine (hN.le_mul (le_max_right _ _) hg₀m hK₀m hle).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact hN.finite_of_isCompact K₀ hK₀S hK₀
  have e : f = g₀ + ∑ i, g i := (sub_add_cancel _ _).symm
  rw [e]
  refine (hN.add_le _ _ hg₀m (MeasOn.sum _ fun i _ ↦ hgm i)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hg₀N, ?_⟩)
  exact (hN.sum_le _ fun i _ ↦ hgm i).trans_lt (ENNReal.sum_lt_top.2 fun i _ ↦ hfr i)

/-- M09, G5: a norm on `S` which near each end is comparable to an `L^p` norm of a disc weight,
`p < ∞`, has holomorphic functions of finite norm without zeros on a given compact set. -/
theorem hasFiniteMultiplier_of_compareNorm (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) (hd : HasCompactDbar S.carrier)
    {N : (X → ℂ) → ℝ≥0∞} (hN : IsWeightedNorm S.carrier N) (Φ : Fin S.numEnds → ℂ → ℝ)
    (m : Fin S.numEnds → Measure ℂ) (hw : ∀ i, IsDiscWeight (Φ i) (m i)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hcmp : ∀ i, CompareNorm S i N (lpNorm (ball 0 1) (Φ i) Disc.dm1 p)) :
    HasFiniteMultiplier S.carrier N := by
  classical
  intro K hKS hK
  -- the smaller weights on the discs
  choose κ hκ ν hν using fun i ↦ exists_smaller_discWeight (hw i)
  set Ψ : Fin S.numEnds → ℂ → ℝ := fun i ζ ↦ Φ i ζ + κ i * Real.log (1 - ‖ζ‖ ^ 2)
  obtain ⟨φ', r, hφc, hrt, hφeq⟩ := exists_glued_weight (S := S) (Ψ := Ψ)
    fun i ↦ (hν i).weight.continuousOn
  obtain ⟨f, hfd, ⟨C, hfC⟩, -, -, hfK⟩ := hasMultipliers_of_ends hc hf hd hφc
    (fun i ↦ ⟨Ψ i, ν i, r i, 0, hν i, (hrt i).2, fun x hx ↦ by
      rw [hφeq i x hx, sub_self, abs_zero]⟩) K hKS hK
  refine ⟨f, hfd, norm_lt_top_of_funnels hc hN hfd.continuousOn (fun i ↦ (hrt i).2) fun i ↦ ?_,
    hfK⟩
  refine norm_funnel_lt_top ((hw i).weight.continuousOn) hp hp' (hcmp i) (hrt i)
    (hκ i) hfd (C := C) fun x hx ↦ ?_
  have h := hfC x (S.funnel_subset_carrier _ hx)
  rwa [hφeq i x hx] at h

end FRS
