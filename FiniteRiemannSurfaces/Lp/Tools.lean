/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Main
public import FiniteRiemannSurfaces.LpNorm
public import FiniteRiemannSurfaces.MultiplierLp

/-!
# Tools for the `L^p` theorems: the norms and the ends (blueprint M16)

The `p`-th powers of the norms, the comparison of the norms of the surface with those of the
discs, the estimate for `∂̄` in the disc and the hypotheses of Proposition 7 in the disc and on the
surface.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS

open Disc Density

/-! ### `p`-th powers of the norms -/

/-- The `p`-th power of the `L^p` norm is the integral of the `p`-th power. -/
theorem eLpNorm_ofReal_rpow {α : Type*} [MeasurableSpace α] {σ : Measure α} {p : ℝ} (hp : 0 < p)
    {G : α → ℂ} (hG : AEStronglyMeasurable G σ) :
    eLpNorm G (ENNReal.ofReal p) σ ^ p = ∫⁻ x, ‖G x‖ₑ ^ p ∂σ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    hG, ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']

/-- The `p`-th power of the norm of `f e^{-w}` at a point. -/
theorem enorm_mul_exp_rpow (z : ℂ) (w : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ‖z * (Real.exp (-w) : ℝ)‖ₑ ^ p = ENNReal.ofReal (‖z‖ ^ p * Real.exp (-(p * w))) := by
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
    Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul]
  congr 3
  ring

/-- A bound between `p`-th powers gives a bound between the numbers. -/
theorem le_rpow_inv_mul_of_rpow_le {a b K : ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (h : a ^ p ≤ K * b ^ p) : a ≤ K ^ p⁻¹ * b := by
  rw [← ENNReal.rpow_le_rpow_iff hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.rpow_inv_rpow hp.ne']
  exact h

/-- The `p`-th power of `lpNorm`, as an integral over the set. -/
theorem lpNorm_rpow_eq_lintegral {α : Type} [MeasurableSpace α] {V : Set α} (hV : MeasurableSet V)
    {w : α → ℝ} {σ : Measure α} {p : ℝ} (hp : 0 < p) {f : α → ℂ}
    (hm : AEStronglyMeasurable (V.indicator fun x ↦ f x * (Real.exp (-w x) : ℝ)) σ) :
    lpNorm V w σ (ENNReal.ofReal p) f ^ p
      = ∫⁻ x in V, ENNReal.ofReal (‖f x‖ ^ p * Real.exp (-(p * w x))) ∂σ := by
  rw [lpNorm, eLpNorm_ofReal_rpow hp hm, ← lintegral_indicator hV]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx, indicator_of_mem hx, enorm_mul_exp_rpow _ _ hp.le]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, eNorm_zero, ENNReal.zero_rpow_of_pos hp]

/-- The `p`-th power of `lpNorm` over a countable set, as a sum. -/
theorem lpNorm_rpow_eq_tsum {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    {Λ : Set α} (hΛ : Λ.Countable) (w : α → ℝ) (σ : Measure α) {p : ℝ} (hp : 0 < p)
    (v : α → ℂ) :
    lpNorm Λ w σ (ENNReal.ofReal p) v ^ p
      = ∑' l : Λ, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-(p * w l))) * σ {(l : α)} := by
  have hm : Measurable (Λ.indicator fun x ↦ v x * (Real.exp (-w x) : ℝ)) := by
    intro s _
    have : (Λ.indicator fun x ↦ v x * (Real.exp (-w x) : ℝ)) ⁻¹' s
        = (Λ ∩ (fun x ↦ v x * (Real.exp (-w x) : ℝ)) ⁻¹' s) ∪ (Λᶜ ∩ {_x | (0 : ℂ) ∈ s}) := by
      ext x
      by_cases hx : x ∈ Λ <;> simp [hx, -Complex.ofReal_exp]
    rw [this]
    exact (hΛ.mono inter_subset_left).measurableSet.union
      (hΛ.measurableSet.compl.inter (MeasurableSet.const _))
  rw [lpNorm_rpow_eq_lintegral hΛ.measurableSet hp hm.aestronglyMeasurable,
    lintegral_countable _ hΛ]

/-- The mass of a point for the measure of the data in the disc. -/
theorem cnt1_singleton {Λ : Set ℂ} {l : ℂ} (hl : l ∈ Λ) :
    cnt1 Λ {l} = ENNReal.ofReal (1 - ‖l‖ ^ 2) := by
  rw [cnt1, withDensity_apply _ (measurableSet_singleton l),
    Measure.restrict_restrict (measurableSet_singleton l),
    inter_eq_left.2 (singleton_subset_iff.2 hl), lintegral_singleton, Measure.count_singleton,
    mul_one]

/-- The measure of the data is carried by the set. -/
theorem cnt1_compl {Λ : Set ℂ} (hΛ : Λ.Countable) : cnt1 Λ Λᶜ = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply hΛ.measurableSet.compl, compl_inter_self, measure_empty]

/-- The measure `dm1` is carried by the disc. -/
theorem dm1_compl : dm1 (ball (0 : ℂ) 1)ᶜ = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_ball.compl]
  exact measure_mono_null (fun z hz ↦ (hz.1 hz.2).elim) measure_empty

/-- On an annulus `dm1` is the area of the disc with the density `(1 - |ζ|²) / 4`. -/
theorem dm1_restrict_annulus {A : Set ℂ} (hA : MeasurableSet A) (hAD : A ⊆ ball 0 1) :
    dm1.restrict A = (areaDisc.restrict A).withDensity
      fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) / 4) := by
  have e1 : dm1.restrict A
      = (volume.restrict A).withDensity fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2)) := by
    change ((volume.restrict (ball (0 : ℂ) 1)).withDensity _).restrict A = _
    rw [restrict_withDensity hA, Measure.restrict_restrict_of_subset hAD]
  have e2 : areaDisc.restrict A = (volume.restrict A).withDensity
      fun z ↦ (4 : ℝ≥0∞) * ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) := by
    change ((4 : ℝ≥0∞) • hyperbolicArea).restrict A = _
    rw [Measure.restrict_smul, hyperbolicArea, restrict_withDensity hA,
      Measure.restrict_restrict_of_subset hAD, ← withDensity_smul _ (by fun_prop)]
    rfl
  rw [e1, e2, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hA] with z hz
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hAD hz)
  have h0 : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [Pi.mul_apply, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- An integral over a set is one over a smaller set if the function vanishes in between. -/
theorem setLIntegral_eq_of_vanish {α : Type*} [MeasurableSpace α] {μ : Measure α} {V F : Set α}
    (hV : MeasurableSet V) (hF : MeasurableSet F) (hFV : F ⊆ V) {h : α → ℝ≥0∞}
    (h0 : ∀ x ∈ V, x ∉ F → h x = 0) : ∫⁻ x in V, h x ∂μ = ∫⁻ x in F, h x ∂μ := by
  rw [← lintegral_indicator hV, ← lintegral_indicator hF]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxF : x ∈ F
  · rw [indicator_of_mem hxF, indicator_of_mem (hFV hxF)]
  by_cases hxV : x ∈ V
  · rw [indicator_of_mem hxV, indicator_of_notMem hxF, h0 x hxV hxF]
  · rw [indicator_of_notMem hxV, indicator_of_notMem hxF]

/-! ### The disc -/

/-- A disc weight is comparable with the area of the disc. -/
theorem IsDiscWeight.exists_isDW {Φ : ℂ → ℝ} {m : Measure ℂ} (h : IsDiscWeight Φ m) :
    ∃ c C : ℝ≥0, 0 < c ∧ IsDW c C Φ m := by
  obtain ⟨a, b, ha, hl, hu⟩ := h.bounds
  have h4 : ∀ t : ℝ, 0 ≤ t → (t / 4).toNNReal • areaDisc = ENNReal.ofReal t • hyperbolicArea :=
    fun t ht ↦ by
      change ((t / 4).toNNReal : ℝ≥0∞) • ((4 : ℝ≥0∞) • hyperbolicArea) = _
      rw [smul_smul, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
        show ((t / 4).toNNReal : ℝ≥0∞) = ENNReal.ofReal (t / 4) from rfl,
        ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ t four_ne_zero]
  refine ⟨(a / 4).toNNReal, (max b 0 / 4).toNNReal, Real.toNNReal_pos.2 (by positivity),
    h.weight, ?_, ?_⟩
  · rw [h4 a ha.le]
    exact hl
  · rw [h4 _ (le_max_right _ _)]
    refine hu.trans (Measure.le_iff'.2 fun s ↦ ?_)
    rw [smul_apply, smul_apply]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _

/-- M10, D6(c): the estimate for `∂̄` in the `L^p` norm of a disc weight. -/
theorem exists_hasDbarN_lpNorm_disc {Φ : ℂ → ℝ} {m : Measure ℂ} (h : IsDiscWeight Φ m) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : ∃ C, HasDbarN (ball 0 1) (lpNorm (ball 0 1) Φ dm1 p) C := by
  obtain ⟨a, b, ha, hl, hu⟩ := h.bounds
  obtain ⟨C, hC⟩ := dbar_smooth_disc (a := a) (b := b) ha dm1 rfl
  refine ⟨C * 2, fun η hη hfin ↦ ?_⟩
  have hg := contDiffOn_coeff_refl hη
  set g := η.coeff (OpenPartialHomeomorph.refl ℂ) with hgdef
  set G : ℂ → ℂ := fun z ↦ g z * ((1 - ‖z‖ ^ 2) * Real.exp (-Φ z) : ℝ)
  have hae : ∀ᵐ z ∂dm1, z ∈ ball (0 : ℂ) 1 := by
    filter_upwards [compl_mem_ae_iff.2 dm1_compl] with x hx using by simpa using hx
  have hGm : AEStronglyMeasurable G dm1 := by
    have hc : ContinuousOn G (ball 0 1) := hg.continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).mul
          (Real.continuous_exp.comp_continuousOn h.weight.continuousOn.neg)))
    have := (hc.aestronglyMeasurable (μ := dm1) measurableSet_ball)
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at this
  set L := lpNorm (ball 0 1) Φ dm1 p (η.lengthC (ball 0 1))
  have hL : L = eLpNorm (fun z ↦ η.lengthC (ball 0 1) z * (Real.exp (-Φ z) : ℝ)) p dm1 :=
    lpNorm_eq measurableSet_ball dm1_compl p _
  have hGL : eLpNorm G p dm1 ≤ 2 * L := by
    rw [hL, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hGm ?_ p
    filter_upwards [hae] with z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h3 : 0 ≤ ‖g z‖ * (1 - ‖z‖ ^ 2) / 2 := by positivity
    have e : ‖η.lengthC (ball 0 1) z‖ = ‖g z‖ * (1 - ‖z‖ ^ 2) / 2 := by
      rw [Form01.lengthC, length_ball η hz1, ← hgdef, ENNReal.toReal_ofReal h3, Complex.norm_real,
        Real.norm_of_nonneg h3]
    refine le_of_eq ?_
    simp only [G, norm_mul, Complex.norm_real, e]
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.exp_nonneg _)]
    ring
  have hGfin : eLpNorm G p dm1 < ⊤ :=
    hGL.trans_lt (ENNReal.mul_lt_top (by simp) hfin)
  obtain ⟨u, hud, hsol, hub⟩ := hC Φ m h.weight hl hu g hg ⟨p, hp, hGfin⟩
  refine ⟨u, contMDiffOn_iff_contDiffOn.2 hud, isDbarSol_ball hud hsol, ?_⟩
  rw [lpNorm_eq measurableSet_ball dm1_compl, ENNReal.coe_mul, mul_assoc, ENNReal.coe_ofNat]
  exact (hub p hp).trans (mul_le_mul_right hGL _)

/-- M13, D2, for functions holomorphic near the boundary only: Plancherel-Polya. -/
theorem exists_lpNorm_data_le {Φ : ℂ → ℝ} {m : Measure ℂ} (h : IsDiscWeight Φ m) {Λ : Set ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hΛ : Sep δ Λ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ s : ℝ, 0 ≤ s → ∀ u : ℂ → ℂ, MeasOn (ball 0 1) u →
      DifferentiableOn ℂ u {ζ | ζ ∈ ball (0 : ℂ) 1 ∧ s < dd 0 ζ} →
      lpNorm Λ Φ (cnt1 Λ) p ((Λ ∩ {l | s + 1 < dd 0 l}).indicator u)
        ≤ K * lpNorm (ball 0 1) Φ dm1 p u := by
  obtain ⟨c, C, hc, hw⟩ := h.exists_isDW
  obtain ⟨K, hK⟩ := D2_sum C hδ
  refine ⟨K, fun s hs u hu hud ↦ ?_⟩
  set Λ' := Λ ∩ {l | s + 1 < dd 0 l} with hΛ'
  have hsep : Sep δ Λ' :=
    ⟨inter_subset_left.trans hΛ.1, fun a ha b hb hab ↦ hΛ.2 a ha.1 b hb.1 hab⟩
  have hdiff : ∀ l ∈ Λ', DifferentiableOn ℂ u (𝔻 ∩ {z | dd z l < 1 / 2}) := by
    refine fun l hl ↦ hud.mono fun z hz ↦ ⟨hz.1, ?_⟩
    have h1 := dd_triangle (z := 0) (w := l) (u := z) (mem_ball_self one_pos)
      (hΛ.1 hl.1) hz.1
    have h2 : dd z l < 1 / 2 := hz.2
    have h3 : s + 1 < dd 0 l := hl.2
    linarith
  have hΛ'm : MeasurableSet Λ' := (countable_of_sep hδ hsep).measurableSet
  have hmeas : (cnt1 Λ).restrict Λ' = cnt1 Λ' := by
    rw [cnt1, restrict_withDensity hΛ'm, Measure.restrict_restrict hΛ'm,
      inter_eq_left.2 (show Λ' ⊆ Λ from inter_subset_left)]
    rfl
  have e : lpNorm Λ Φ (cnt1 Λ) p (Λ'.indicator u) = eLpNorm (wt Φ u) p (cnt1 Λ') := by
    have e1 : (Λ.indicator fun x ↦ Λ'.indicator u x * (Real.exp (-Φ x) : ℝ))
        = Λ'.indicator (wt Φ u) := by
      funext x
      by_cases hx : x ∈ Λ'
      · rw [indicator_of_mem hx.1, indicator_of_mem hx, indicator_of_mem hx]
        rfl
      · simp [hx]
    rw [lpNorm, e1, eLpNorm_indicator_eq_eLpNorm_restrict hΛ'm.nullMeasurableSet, hmeas]
  rw [e]
  refine (hK c Φ m hw Λ' hsep p hp u hdiff).trans (mul_le_mul_right ?_ _)
  rw [lpNorm]
  have hm : Measurable ((ball (0 : ℂ) 1).indicator fun x ↦ u x * (Real.exp (-Φ x) : ℝ)) :=
    measurable_indicator_mul_exp isOpen_ball h.weight.continuousOn hu
  have hWm : MeasurableSet (𝔻 ∩ {z | ∃ l ∈ Λ', dd z l < 1 / 2}) := by
    have e : 𝔻 ∩ {z | ∃ l ∈ Λ', dd z l < 1 / 2} = ⋃ l ∈ Λ', 𝔻 ∩ {z | dd z l < 1 / 2} := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
      exact ⟨fun ⟨h1, l, h2, h3⟩ ↦ ⟨l, h2, h1, h3⟩, fun ⟨l, h2, h1, h3⟩ ↦ ⟨h1, l, h2, h3⟩⟩
    rw [e]
    exact MeasurableSet.biUnion (countable_of_sep hδ hsep)
      fun l hl ↦ measurableSet_disc_dd (hsep.1 hl) _
  have e2 : (𝔻 ∩ {z | ∃ l ∈ Λ', dd z l < 1 / 2}).indicator (wt Φ u)
      = (𝔻 ∩ {z | ∃ l ∈ Λ', dd z l < 1 / 2}).indicator
        ((ball (0 : ℂ) 1).indicator fun x ↦ u x * (Real.exp (-Φ x) : ℝ)) := by
    rw [indicator_indicator, inter_eq_left.2 (show 𝔻 ∩ {z | ∃ l ∈ Λ', dd z l < 1 / 2} ⊆ ball 0 1 from
      inter_subset_left)]
    rfl
  rw [e2]
  exact eLpNorm_indicator_le _ hWm.nullMeasurableSet

/-- A separated set of the disc is uniformly separated. -/
theorem isUniformlySeparated_of_sep {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hΛ : Sep δ Λ) :
    IsUniformlySeparated (ball (0 : ℂ) 1) Λ := by
  refine ⟨δ / 2, half_pos hδ, fun a ha b hb hab ↦ disjoint_left.2 fun w hwa hwb ↦ ?_⟩
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 (hΛ.1 ha)
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.1 (hΛ.1 hb)
  have h1 : hypEDist (ball (0 : ℂ) 1) a b < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
    refine (hypEDist_triangle _ w _).trans_lt (ENNReal.add_lt_add hwa.2 ?_)
    rw [hypEDist_comm]
    exact hwb.2
  rw [hypEDist_ball_zero_one ha1 hb1, ← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le,
    add_halves, ENNReal.ofReal_lt_ofReal_iff hδ] at h1
  exact (hΛ.2 a ha b hb hab).not_gt h1

/-- The hypotheses of Proposition 7 hold in the disc for the `L^p` norms. -/
theorem isInterpSetting_lpNorm_disc {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {Φ : ℂ → ℝ} {m : Measure ℂ}
    (h : IsDiscWeight Φ m) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {Λ : Set ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hΛ : Sep δ Λ) :
    IsInterpSetting (unitDisc ρ hρ) (lpNorm (ball 0 1) Φ dm1 p) Λ (lpNorm Λ Φ (cnt1 Λ) p) := by
  have hg := isGoodPair_unitDisc hρ h
  have hN : IsWeightedNorm (ball (0 : ℂ) 1) (lpNorm (ball 0 1) Φ dm1 p) :=
    isWeightedNorm_lpNorm isOpen_ball h.weight.continuousOn isLocallyLebesgue_dm1 hp
  have hΛc := countable_of_sep hδ hΛ
  refine
    { isCompact_closure := hg.isCompact_closure
      hasFunction := hg.hasFunction
      blaschke := hg.blaschke
      norm := hN
      dbar := exists_hasDbarN_lpNorm_disc h hp
      multiplier := ?_
      subset := hΛ.1
      separated := isUniformlySeparated_of_sep hδ hΛ
      data := ?_
      pp := ?_ }
  · refine hasFiniteMultiplier_of_compareNorm (S := unitDisc ρ hρ) hg.isCompact_closure
      hg.hasFunction hg.compactDbar hN (fun _ ↦ Φ) (fun _ ↦ m) (fun _ ↦ h) hp hp' fun i t ht ↦ ?_
    refine ⟨1, fun f _ hf ↦ ?_⟩
    have e : indicator {ζ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} (f ∘ ((unitDisc ρ hρ).collar i).symm)
        = indicator {ζ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} f := rfl
    have e' : lpNorm (ball (0 : ℂ) 1) Φ dm1 p (indicator {ζ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} f)
        = lpNorm (ball 0 1) Φ dm1 p f := by
      unfold lpNorm
      congr 1
      refine indicator_congr fun x hx ↦ ?_
      congr 1
      by_cases hxA : x ∈ {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1}
      · rw [indicator_of_mem hxA]
      · rw [indicator_of_notMem hxA, hf x hx fun h' ↦ hxA h'.2]
    rw [e, e', ENNReal.coe_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · have := isDataNorm_eLpNorm hΛc (cnt1_compl hΛc) (fun l hl ↦ by
      have h1 : ‖l‖ < 1 := mem_ball_zero_iff.1 (hΛ.1 hl)
      have h0 : (0 : ℝ) < 1 - ‖l‖ ^ 2 := by nlinarith [norm_nonneg l]
      rw [cnt1_singleton hl]
      exact ⟨(ENNReal.ofReal_pos.2 h0).ne', ENNReal.ofReal_ne_top⟩) Φ hp
    have e : lpNorm Λ Φ (cnt1 Λ) p
        = fun v ↦ eLpNorm (fun x ↦ v x * ((Real.exp (-Φ x) : ℝ) : ℂ)) p (cnt1 Λ) :=
      funext fun v ↦ lpNorm_eq hΛc.measurableSet (cnt1_compl hΛc) p v
    rw [e]
    exact this
  · intro i t ht
    obtain ⟨K, hK⟩ := exists_lpNorm_data_le h hδ hΛ hp
    refine ⟨K, fun s hs u hu hud ↦ ?_⟩
    have ht0 : 0 ≤ t := hρ.1.le.trans ht.1.le
    have hs0 : 0 ≤ s := le_trans (mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg _ _)) hs
    have hfar : ∀ ζ : ℂ, ‖ζ‖ < 1 → s < dd 0 ζ → ζ ∈ farEnd (unitDisc ρ hρ) i s := by
      intro ζ h1 h2
      have h3 : t < ‖ζ‖ := lt_norm_of_two_mul_hyperbolicDist_lt ht0 ht.2 h1 (hs.trans_lt h2)
      have h4 : ρ < ‖ζ‖ := ht.1.trans h3
      exact ⟨⟨⟨h4, h1.trans ((one_lt_inv₀ hρ.1).2 hρ.2)⟩, h4, h1⟩, h2⟩
    have hdiff : DifferentiableOn ℂ u {ζ | ζ ∈ ball (0 : ℂ) 1 ∧ s < dd 0 ζ} :=
      mdifferentiableOn_iff_differentiableOn.1 (hud.mono fun ζ hζ ↦
        hfar ζ (mem_ball_zero_iff.1 hζ.1) hζ.2)
    have e : Λ ∩ farEnd (unitDisc ρ hρ) i (s + 1) = Λ ∩ {l | s + 1 < dd 0 l} := by
      ext l
      refine and_congr_right fun hl ↦ ⟨fun h' ↦ h'.2, fun h' ↦ ?_⟩
      have h1 : ‖l‖ < 1 := mem_ball_zero_iff.1 (hΛ.1 hl)
      have h2 : s < dd 0 l := by
        have : s + 1 < dd 0 l := h'
        linarith
      exact ⟨(hfar l h1 h2).1, h'⟩
    rw [e]
    exact hK s hs0 u hu hdiff

/-! ### The surface -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {S : FiniteSurface X}

omit [BorelSpace X] in
/-- The hyperbolic area is comparable with Lebesgue measure on compact sets of the charts. -/
theorem isLocallyLebesgue_area {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    {A : Measure X} (hA : IsHypArea V A) : IsLocallyLebesgue V A := by
  intro e he L hL hLc
  have hm : ((A.restrict e.source).map e).restrict L
      = (volume.restrict L).withDensity fun z ↦ hypDensity V e (e.symm z) ^ 2 := by
    rw [hA.2 e he, restrict_withDensity hLc.measurableSet, Measure.restrict_restrict_of_subset hL]
  have hPc : IsCompact (e.symm '' L) :=
    hLc.image_of_continuousOn (e.continuousOn_symm.mono fun z hz ↦ (hL hz).1)
  have hPV : e.symm '' L ⊆ V ∩ e.source := image_subset_iff.2 fun z hz ↦
    ⟨(hL hz).2, e.map_target (hL hz).1⟩
  obtain ⟨a, ha, B, hB, h⟩ := exists_hypDensity_bounds hV hf
    (IsManifold.subset_maximalAtlas he) hPc hPV
  set k : ℝ≥0 := max 1 (max (B ^ 2).toNNReal (a ^ 2).toNNReal⁻¹)
  have hk1 : 1 ≤ k := le_max_left _ _
  have ha2 : (a ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hka : k⁻¹ ≤ (a ^ 2).toNNReal :=
    inv_le_of_inv_le₀ (pos_iff_ne_zero.2 ha2) ((le_max_right _ _).trans (le_max_right _ _))
  have hkB : (B ^ 2).toNNReal ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨k, hk1, ?_, ?_⟩
  · rw [hm, show ∀ μ : Measure ℂ, k⁻¹ • μ = ((k⁻¹ : ℝ≥0) : ℝ≥0∞) • μ from fun _ ↦ rfl,
      ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hLc.measurableSet] with z hz
    refine le_trans (ENNReal.coe_le_coe.2 hka) ?_
    change ENNReal.ofReal (a ^ 2) ≤ _
    rw [ENNReal.ofReal_pow ha.le]
    exact pow_le_pow_left (h _ (mem_image_of_mem _ hz)).1 2
  · rw [hm, show ∀ μ : Measure ℂ, k • μ = (k : ℝ≥0∞) • μ from fun _ ↦ rfl, ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hLc.measurableSet] with z hz
    refine le_trans ?_ (ENNReal.coe_le_coe.2 hkB)
    change _ ≤ ENNReal.ofReal (B ^ 2)
    rw [ENNReal.ofReal_pow hB.le]
    exact pow_le_pow_left (h _ (mem_image_of_mem _ hz)).2 2

omit [IsManifold 𝓘(ℂ) 1 X] [MeasurableSpace X] [BorelSpace X] in
/-- A uniformly separated set has separated images in every end. -/
theorem exists_sep_image_collar (hc : IsCompact (closure S.carrier))
    (hH : HasFunction (closure S.carrier)) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) {i : Fin S.numEnds} {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ δ > (0 : ℝ), Sep δ (S.collar i '' (Λ ∩ S.funnel i t)) := by
  obtain ⟨ε, hε, hd⟩ := hs
  obtain ⟨c, hc0, hcd⟩ := S.hypEDist_funnel hc hH i ht
  set ε' := min c (c * ε)
  refine ⟨ε', lt_min hc0 (mul_pos hc0 hε), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 hx.2.2.2
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun e ↦ hne (congrArg _ e)
  by_contra hlt
  rw [not_le] at hlt
  have h0 : 0 ≤ TauCeti.hyperbolicDist (S.collar i x) (S.collar i y) :=
    TauCeti.hyperbolicDist_nonneg _ _
  have h2 : TauCeti.hyperbolicDist (S.collar i x) (S.collar i y) < ε' := by
    unfold dd at hlt
    linarith
  have h3 := (hcd x hx.2 y hy.2).2 (h2.le.trans (min_le_left _ _))
  have h4 : hypEDist S.carrier x y < ENNReal.ofReal ε := by
    refine h3.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
    rw [inv_mul_eq_div, div_lt_iff₀ hc0, mul_comm]
    exact h2.trans_le (min_le_right _ _)
  have hyS : y ∈ S.carrier := hΛ hy.1
  exact (show Disjoint (hypDisc S.carrier x ε) (hypDisc S.carrier y ε) from
    hd hx.1 hy.1 hxy).le_bot ⟨⟨hyS, h4⟩,
    ⟨hyS, by rw [hypEDist_self]; exact ENNReal.ofReal_pos.2 hε⟩⟩

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The bound of the weight of the disc near the boundary extends to every annulus of the end. -/
theorem exists_abs_weight_sub_le {φ : X → ℝ} (hφ : ContinuousOn φ S.carrier) {Φ : ℂ → ℝ}
    (hΦ : ContinuousOn Φ (ball 0 1)) {p : ℝ} (hp : 0 < p) {i : Fin S.numEnds} {s₀ C : ℝ}
    (hs₀ : s₀ < 1)
    (hC : ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 →
      |Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2)) / p| ≤ C)
    {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ C' : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      |p * Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C' := by
  set K : Set ℂ := closedBall 0 s₀ ∩ {ζ | t ≤ ‖ζ‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hK1 : ∀ ζ ∈ K, ‖ζ‖ < 1 := fun ζ hζ ↦ (mem_closedBall_zero_iff.1 hζ.1).trans_lt hs₀
  have hKt : ∀ ζ ∈ K, ζ ∈ (S.collar i).target := fun ζ hζ ↦
    FiniteSurface.mem_collar_target (ht.1.trans_le hζ.2) (hK1 ζ hζ)
  have hKS : MapsTo (S.collar i).symm K S.carrier := fun ζ hζ ↦ by
    refine FiniteSurface.mem_carrier_of_norm_lt ((S.collar i).map_target (hKt ζ hζ)) ?_
    rw [(S.collar i).right_inv (hKt ζ hζ)]
    exact hK1 ζ hζ
  have hcont : ContinuousOn
      (fun ζ ↦ p * Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))) K := by
    refine (continuousOn_const.mul (hΦ.mono fun ζ hζ ↦ mem_ball_zero_iff.2 (hK1 ζ hζ))).sub
      ((hφ.comp ((S.collar i).continuousOn_symm.mono hKt) hKS).add
        ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).log fun ζ hζ ↦ ?_))
    have := hK1 ζ hζ
    have : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    exact this.ne'
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max (p * C) M, fun ζ h1 h2 ↦ ?_⟩
  rcases lt_or_ge s₀ ‖ζ‖ with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have := mul_le_mul_of_nonneg_left (hC ζ h h2) hp.le
    rwa [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_div_cancel₀ _ hp.ne'] at this
  · exact (hM ζ ⟨mem_closedBall_zero_iff.2 h, h1.le⟩).trans (le_max_right _ _)

/-- M10, D6(d): near an end the `L^p` norm of the surface and that of the disc weight are
comparable. -/
theorem compareNorm_lpNorm (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {A : Measure X} (hA : IsHypArea S.carrier A)
    {φ : X → ℝ} (hφ : ContinuousOn φ S.carrier) {Φ : ℂ → ℝ} (hΦ : ContinuousOn Φ (ball 0 1))
    {p : ℝ} (hp : 0 < p) {i : Fin S.numEnds}
    (hC : ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      |p * Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C) :
    CompareNorm S i (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p))
      (lpNorm (ball 0 1) Φ dm1 (ENNReal.ofReal p)) := by
  intro t ht
  obtain ⟨C, hC⟩ := hC t ht
  obtain ⟨B, hB1, hlo, hup⟩ := S.area_collar hc hf hA i ht
  set An := {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} with hAndef
  have hAo : IsOpen An := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hAm := hAo.measurableSet
  have hAD : An ⊆ ball 0 1 := fun z hz ↦ mem_ball_zero_iff.2 hz.2
  have hAt : An ⊆ (S.collar i).target := fun ζ hζ ↦
    FiniteSurface.mem_collar_target (ht.1.trans hζ.1) hζ.2
  have hFo := FiniteSurface.isOpen_funnel (S := S) (i := i) t
  have hFS : S.funnel i t ⊆ S.carrier := S.funnel_subset_carrier t
  have hAF : MapsTo (S.collar i).symm An (S.funnel i t) := fun ζ hζ ↦
    ⟨(S.collar i).map_target (hAt hζ), by rw [(S.collar i).right_inv (hAt hζ)]; exact hζ⟩
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp C / 4)
  set d : ℝ≥0∞ := ENNReal.ofReal (4 * Real.exp C)
  set K : ℝ≥0∞ := c * B + B * d with hK
  have hKtop : K ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  refine ⟨(K ^ p⁻¹).toNNReal, fun f hfm hf0 ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp.le) hKtop)]
  set g := An.indicator (f ∘ (S.collar i).symm) with hg
  have hgm : Measurable g := measurable_indicator_comp_symm _ hAo hAt
    (fun ζ hζ ↦ hFS (hAF hζ)) hfm
  set ψ := An.indicator (fun ζ ↦ φ ((S.collar i).symm ζ)) with hψ
  have hψm : Measurable ψ := by
    classical
    have h : ContinuousOn (fun ζ ↦ φ ((S.collar i).symm ζ)) An :=
      hφ.comp ((S.collar i).continuousOn_symm.mono hAt) fun ζ hζ ↦ hFS (hAF hζ)
    exact h.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const hAm
  set G : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-ψ ζ)) with hG
  have hGm : Measurable G := by fun_prop
  -- the norm of the surface
  have hN : lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p) f ^ p
      = ∫⁻ ζ, G ζ ∂(A.restrict (S.funnel i t)).map (S.collar i) := by
    have haem : AEMeasurable (S.collar i) (A.restrict (S.funnel i t)) :=
      ((S.collar i).continuousOn.mono fun x hx ↦ hx.1).aemeasurable hFo.measurableSet
    rw [lpNorm_rpow_eq_lintegral S.isOpen_carrier.measurableSet hp
      (measurable_indicator_mul_exp S.isOpen_carrier (hφ.div_const p) hfm).aestronglyMeasurable,
      lintegral_map' hGm.aemeasurable haem,
      setLIntegral_eq_of_vanish S.isOpen_carrier.measurableSet hFo.measurableSet hFS
        fun x hx hxF ↦ by rw [hf0 x hx hxF, norm_zero, Real.zero_rpow hp.ne', zero_mul,
          ENNReal.ofReal_zero]]
    refine setLIntegral_congr_fun hFo.measurableSet fun x hx ↦ ?_
    have hx' : S.collar i x ∈ An := hx.2
    have e1 : (S.collar i).symm (S.collar i x) = x := (S.collar i).left_inv hx.1
    have e2 : p * (φ x / p) = φ x := mul_div_cancel₀ _ hp.ne'
    simp only [hG, hg, hψ, indicator_of_mem hx', Function.comp_apply, e1, e2]
  -- the norm of the disc
  have hN' : lpNorm (ball 0 1) Φ dm1 (ENNReal.ofReal p) g ^ p
      = ∫⁻ ζ in An, ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ)))
          * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) / 4) ∂areaDisc := by
    rw [lpNorm_rpow_eq_lintegral measurableSet_ball hp
      (measurable_indicator_mul_exp isOpen_ball hΦ
        (show MeasOn (ball 0 1) g from hgm.indicator measurableSet_ball)).aestronglyMeasurable]
    have e : ∫⁻ ζ in ball 0 1, ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ))) ∂dm1
        = ∫⁻ ζ in An, ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ))) ∂dm1 := by
      refine setLIntegral_eq_of_vanish measurableSet_ball hAm hAD fun ζ _ hζ ↦ ?_
      have h0 : g ζ = 0 := indicator_of_notMem hζ _
      rw [h0, norm_zero, Real.zero_rpow hp.ne', zero_mul, ENNReal.ofReal_zero]
    have hΦm : AEMeasurable (fun ζ ↦ ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ))))
        (areaDisc.restrict An) := by
      have h1 : AEMeasurable Φ (areaDisc.restrict An) :=
        (hΦ.mono hAD).aemeasurable hAm
      fun_prop
    rw [e, dm1_restrict_annulus hAm hAD,
      lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by
        refine AEMeasurable.mono_ac hΦm ?_
        exact Measure.AbsolutelyContinuous.rfl)]
    refine lintegral_congr fun ζ ↦ ?_
    rw [Pi.mul_apply, mul_comm]
  -- the integrands are comparable
  have hcmp : ∀ ζ ∈ An,
      ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ))) * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) / 4)
        ≤ c * G ζ ∧
      G ζ ≤ d * (ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ)))
        * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) / 4)) := by
    intro ζ hζ
    have h0 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, hζ.2]
    have hb := abs_le.1 (hC ζ hζ.1 hζ.2)
    have hψζ : ψ ζ = φ ((S.collar i).symm ζ) := indicator_of_mem hζ _
    set δ := p * Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2)) with hδ
    have hexp : Real.exp (-(p * Φ ζ)) * ((1 - ‖ζ‖ ^ 2) / 4)
        = Real.exp (-δ) / 4 * Real.exp (-ψ ζ) := by
      have e : Real.exp (-(p * Φ ζ)) * (1 - ‖ζ‖ ^ 2) = Real.exp (-δ) * Real.exp (-ψ ζ) := by
        conv_lhs => rw [← Real.exp_log h0]
        rw [← Real.exp_add, ← Real.exp_add, hψζ, hδ]
        congr 1
        ring
      linear_combination e / 4
    have hX : 0 ≤ ‖g ζ‖ ^ p * Real.exp (-ψ ζ) := by positivity
    have heq : ‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ)) * ((1 - ‖ζ‖ ^ 2) / 4)
        = Real.exp (-δ) / 4 * (‖g ζ‖ ^ p * Real.exp (-ψ ζ)) := by
      rw [mul_assoc, hexp]
      ring
    rw [← ENNReal.ofReal_mul (by positivity), heq]
    constructor
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hX)
      have : Real.exp (-δ) ≤ Real.exp C := Real.exp_le_exp.2 (by linarith [hb.1])
      linarith
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ Real.exp C * Real.exp (-δ) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [hb.2])
      calc ‖g ζ‖ ^ p * Real.exp (-ψ ζ)
          ≤ (Real.exp C * Real.exp (-δ)) * (‖g ζ‖ ^ p * Real.exp (-ψ ζ)) :=
            le_mul_of_one_le_left hX h1
        _ = _ := by ring
  have hres : areaDisc.restrict {ζ | t < ‖ζ‖} = areaDisc.restrict An := by
    have hD : areaDisc.restrict (ball (0 : ℂ) 1) = areaDisc := by
      change ((4 : ℝ≥0∞) • hyperbolicArea).restrict _ = (4 : ℝ≥0∞) • hyperbolicArea
      rw [Measure.restrict_smul, hyperbolicArea, restrict_withDensity measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball, inter_self]
    conv_lhs => rw [← hD]
    rw [Measure.restrict_restrict (measurableSet_lt measurable_const measurable_norm)]
    congr 1
    ext z
    simp [An]
  constructor
  · refine le_rpow_inv_mul_of_rpow_le hp ?_
    rw [hN', hN]
    refine (setLIntegral_mono' hAm fun ζ hζ ↦ (hcmp ζ hζ).1).trans ?_
    rw [lintegral_const_mul _ hGm]
    have h1 : ∫⁻ ζ in An, G ζ ∂areaDisc
        ≤ B * ∫⁻ ζ, G ζ ∂(A.restrict (S.funnel i t)).map (S.collar i) := by
      have hB0 : B ≠ 0 := (zero_lt_one.trans_le hB1).ne'
      have h2 := lintegral_mono' hlo (le_refl G)
      rw [hres, show ∀ μ : Measure ℂ, B⁻¹ • μ = ((B⁻¹ : ℝ≥0) : ℝ≥0∞) • μ from fun _ ↦ rfl,
        lintegral_smul_measure, smul_eq_mul, ENNReal.coe_inv hB0] at h2
      exact (ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hB0) ENNReal.coe_ne_top).1 h2
    refine (mul_le_mul_right h1 c).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_self_add _
  · refine le_rpow_inv_mul_of_rpow_le hp ?_
    rw [hN', hN]
    refine (lintegral_mono' hup (le_refl G)).trans ?_
    rw [hres, show ∀ μ : Measure ℂ, B • μ = (B : ℝ≥0∞) • μ from fun _ ↦ rfl,
      lintegral_smul_measure, smul_eq_mul]
    refine (mul_le_mul_right (setLIntegral_mono' (μ := areaDisc) hAm fun ζ hζ ↦
      (hcmp ζ hζ).2) _).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
    exact mul_le_mul_left le_add_self _

/-- The comparison of the norms of the data of the surface and of the disc near an end. -/
theorem exists_compare_data {Λ : Set X} (hΛ : Λ.Countable) {φ : X → ℝ} {Φ : ℂ → ℝ} {p : ℝ}
    (hp : 0 < p) {i : Fin S.numEnds} {t C : ℝ}
    (hC : ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      |p * Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C) :
    ∃ k : ℝ≥0, ∀ v : X → ℂ,
      let Λ' := S.collar i '' (Λ ∩ S.funnel i t)
      let v' := Λ'.indicator (v ∘ (S.collar i).symm)
      lpNorm Λ' Φ (cnt1 Λ') (ENNReal.ofReal p) v'
          ≤ k * lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)
            ((Λ ∩ S.funnel i t).indicator v) ∧
        lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)
            ((Λ ∩ S.funnel i t).indicator v)
          ≤ k * lpNorm Λ' Φ (cnt1 Λ') (ENNReal.ofReal p) v' := by
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.exp C) with hK
  refine ⟨(K ^ p⁻¹).toNNReal, fun v ↦ ?_⟩
  intro Λ' v'
  rw [ENNReal.coe_toNNReal
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp.le) ENNReal.ofReal_ne_top)]
  set T := Λ ∩ S.funnel i t with hT
  have hTc : T.Countable := hΛ.mono inter_subset_left
  have hΛ' : Λ'.Countable := hTc.image _
  have hinj : InjOn (S.collar i) T := (S.collar i).injOn.mono fun x hx ↦ hx.2.1
  -- the two sums over `T`
  have hD : lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p) (T.indicator v) ^ p
      = ∑' l : T, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l)) := by
    rw [lpNorm_rpow_eq_tsum hΛ _ _ hp,
      tsum_subtype Λ fun x ↦ ENNReal.ofReal
        (‖T.indicator v x‖ ^ p * Real.exp (-(p * (φ x / p)))) * Measure.count {x},
      tsum_subtype T fun x ↦ ENNReal.ofReal (‖v x‖ ^ p * Real.exp (-φ x))]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx.1, indicator_of_mem hx, indicator_of_mem hx,
        Measure.count_singleton, mul_one, mul_div_cancel₀ _ hp.ne']
    · rw [indicator_of_notMem hx]
      by_cases hxΛ : x ∈ Λ
      · rw [indicator_of_mem hxΛ, indicator_of_notMem hx, norm_zero, Real.zero_rpow hp.ne',
          zero_mul, ENNReal.ofReal_zero, zero_mul]
      · rw [indicator_of_notMem hxΛ]
  have hD' : lpNorm Λ' Φ (cnt1 Λ') (ENNReal.ofReal p) v' ^ p
      = ∑' l : T, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-(p * Φ (S.collar i l))))
          * ENNReal.ofReal (1 - ‖S.collar i l‖ ^ 2) := by
    rw [lpNorm_rpow_eq_tsum hΛ' _ _ hp,
      tsum_image (g := S.collar i) (fun z ↦ ENNReal.ofReal
        (‖v' z‖ ^ p * Real.exp (-(p * Φ z))) * cnt1 Λ' {z}) hinj]
    refine tsum_congr fun l ↦ ?_
    have hl : S.collar i l ∈ Λ' := mem_image_of_mem _ l.2
    have e : v' (S.collar i l) = v l := by
      simp only [v', indicator_of_mem hl, Function.comp_apply, (S.collar i).left_inv l.2.2.1]
    rw [e, cnt1_singleton hl]
  have hcmp : ∀ l : T,
      ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-(p * Φ (S.collar i l))))
          * ENNReal.ofReal (1 - ‖S.collar i l‖ ^ 2)
        ≤ K * ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l)) ∧
      ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l))
        ≤ K * (ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-(p * Φ (S.collar i l))))
          * ENNReal.ofReal (1 - ‖S.collar i l‖ ^ 2)) := by
    intro l
    set ζ := S.collar i l with hζ
    have h1 : t < ‖ζ‖ := l.2.2.2.1
    have h2 : ‖ζ‖ < 1 := l.2.2.2.2
    have h0 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have hb := abs_le.1 (hC ζ h1 h2)
    have e1 : (S.collar i).symm ζ = l := (S.collar i).left_inv l.2.2.1
    rw [e1] at hb
    have e : Real.exp (-(p * Φ ζ)) * (1 - ‖ζ‖ ^ 2)
        = Real.exp (-(p * Φ ζ) + Real.log (1 - ‖ζ‖ ^ 2)) := by
      rw [Real.exp_add, Real.exp_log h0]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, e]
    constructor
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [hb.1])) (by positivity))
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [hb.2])) (by positivity))
  constructor
  · refine le_rpow_inv_mul_of_rpow_le hp ?_
    rw [hD, hD', ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun l ↦ (hcmp l).1
  · refine le_rpow_inv_mul_of_rpow_le hp ?_
    rw [hD, hD', ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun l ↦ (hcmp l).2

/-- Plancherel-Polya near the ends for the `L^p` norms of the surface. -/
theorem hasPP_lpNorm (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {A : Measure X} (hA : IsHypArea S.carrier A)
    {φ : X → ℝ} (hφ : ContinuousOn φ S.carrier) (Φ : Fin S.numEnds → ℂ → ℝ)
    (m : Fin S.numEnds → Measure ℂ) (hw : ∀ i, IsDiscWeight (Φ i) (m i)) {p : ℝ} (hp : 1 ≤ p)
    (hC : ∀ i, ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      |p * Φ i ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C)
    {Λ : Set X} (hΛc : Λ.Countable) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) :
    HasPP S (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p)) Λ
      (lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)) := by
  intro i t ht
  have hp0 : 0 < p := one_pos.trans_le hp
  have hP : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  obtain ⟨δ, hδ, hsep⟩ := exists_sep_image_collar hc hf hΛ hs ht
  obtain ⟨K, hK⟩ := exists_lpNorm_data_le (hw i) hδ hsep hP
  obtain ⟨C, hCt⟩ := hC i t ht
  obtain ⟨k, hk⟩ := exists_compare_data (S := S) hΛc (φ := φ) (Φ := Φ i) hp0 hCt
  obtain ⟨k', hk'⟩ := compareNorm_lpNorm hc hf hA hφ (hw i).weight.continuousOn hp0 (hC i) t ht
  refine ⟨k * K * k', fun s hst u hu hud ↦ ?_⟩
  set N := lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p) with hN
  have hs0 : 0 ≤ s := le_trans (mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg _ _)) hst
  set An := {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} with hAndef
  have hAo : IsOpen An := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hAt : An ⊆ (S.collar i).target := fun ζ hζ ↦
    FiniteSurface.mem_collar_target (ht.1.trans hζ.1) hζ.2
  have hFo := FiniteSurface.isOpen_funnel (S := S) (i := i) t
  have hFS : S.funnel i t ⊆ S.carrier := S.funnel_subset_carrier t
  have hAF : MapsTo (S.collar i).symm An (S.funnel i t) := fun ζ hζ ↦
    ⟨(S.collar i).map_target (hAt hζ), by rw [(S.collar i).right_inv (hAt hζ)]; exact hζ⟩
  set f := (S.funnel i t).indicator u with hfdef
  have hfm : MeasOn S.carrier f := by
    unfold MeasOn
    rw [hfdef, indicator_indicator, inter_comm, ← indicator_indicator]
    exact hu.indicator hFo.measurableSet
  have hf0 : ∀ x ∈ S.carrier, x ∉ S.funnel i t → f x = 0 := fun x _ hx ↦
    indicator_of_notMem hx _
  set u' := An.indicator (f ∘ (S.collar i).symm) with hu'
  have hu'm : Measurable u' := measurable_indicator_comp_symm _ hAo hAt
    (fun ζ hζ ↦ hFS (hAF hζ)) hfm
  have hfar : farEnd S i (s + 1) ⊆ S.funnel i t :=
    farEnd_subset_funnel ht (by linarith)
  have hdiff : DifferentiableOn ℂ u' {ζ | ζ ∈ ball (0 : ℂ) 1 ∧ s < dd 0 ζ} := by
    have ht0 : 0 ≤ t := (S.inner_mem i).1.le.trans ht.1.le
    have hsub : {ζ | ζ ∈ ball (0 : ℂ) 1 ∧ s < dd 0 ζ} ⊆ An := fun ζ hζ ↦ by
      have h1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ.1
      exact ⟨lt_norm_of_two_mul_hyperbolicDist_lt ht0 ht.2 h1 (hst.trans_lt hζ.2), h1⟩
    have hmaps : MapsTo (S.collar i).symm {ζ | ζ ∈ ball (0 : ℂ) 1 ∧ s < dd 0 ζ}
        (farEnd S i s) := fun ζ hζ ↦ by
      have hA' := hsub hζ
      have hx := hAF hA'
      refine ⟨⟨hx.1, ht.1.trans hx.2.1, hx.2.2⟩, ?_⟩
      rw [(S.collar i).right_inv (hAt hA')]
      exact hζ.2
    have h1 := hud.comp (((contMDiffOn_symm_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
      one_ne_zero).mono (hsub.trans hAt)) hmaps
    refine (mdifferentiableOn_iff_differentiableOn.1 h1).congr fun ζ hζ ↦ ?_
    have hA' := hsub hζ
    rw [hu', indicator_of_mem hA', Function.comp_apply, hfdef, indicator_of_mem (hAF hA'),
      Function.comp_apply]
  set Λf := Λ ∩ farEnd S i (s + 1) with hΛf
  set v := Λf.indicator u with hv
  have hTv : (Λ ∩ S.funnel i t).indicator v = v := by
    rw [hv, indicator_indicator, inter_eq_right.2 fun x (hx : x ∈ Λf) ↦ ⟨hx.1, hfar hx.2⟩]
  have h1 := (hk v).2
  rw [hTv] at h1
  set Λi := S.collar i '' (Λ ∩ S.funnel i t) with hΛi
  have e : lpNorm Λi (Φ i) (cnt1 Λi) (ENNReal.ofReal p) (Λi.indicator (v ∘ (S.collar i).symm))
      = lpNorm Λi (Φ i) (cnt1 Λi) (ENNReal.ofReal p)
        ((Λi ∩ {l | s + 1 < dd 0 l}).indicator u') := by
    unfold lpNorm
    congr 1
    refine indicator_congr fun z hz ↦ ?_
    congr 1
    rw [indicator_of_mem hz]
    obtain ⟨x, hx, rfl⟩ := hz
    have ex : (S.collar i).symm (S.collar i x) = x := (S.collar i).left_inv hx.2.1
    have hzΛ : S.collar i x ∈ Λi := mem_image_of_mem _ hx
    rw [Function.comp_apply, ex]
    by_cases h : s + 1 < dd 0 (S.collar i x)
    · have hxf : x ∈ Λf := ⟨hx.1, ⟨hx.2.1, ht.1.trans hx.2.2.1, hx.2.2.2⟩, h⟩
      have hxA : S.collar i x ∈ An := hx.2.2
      rw [hv, indicator_of_mem hxf, indicator_of_mem (show S.collar i x ∈ Λi ∩ _ from ⟨hzΛ, h⟩),
        hu', indicator_of_mem hxA, Function.comp_apply, ex, hfdef, indicator_of_mem hx.2]
    · have hxf : x ∉ Λf := fun h' ↦ h h'.2.2
      rw [hv, indicator_of_notMem hxf,
        indicator_of_notMem (show S.collar i x ∉ Λi ∩ _ from fun h' ↦ h h'.2)]
  rw [e] at h1
  have h2 := hK s hs0 u' (show MeasOn (ball 0 1) u' from hu'm.indicator measurableSet_ball) hdiff
  have h3 := (hk' f hfm hf0).1
  have h4 : N f ≤ N u := by
    have hNn : IsWeightedNorm S.carrier N := isWeightedNorm_lpNorm S.isOpen_carrier
      (hφ.div_const p) (isLocallyLebesgue_area S.isOpen_carrier hf hA) hP
    refine hNn.mono _ _ hfm fun x _ ↦ ?_
    exact norm_indicator_le_norm_self _ _
  refine h1.trans ((mul_le_mul_right (h2.trans (mul_le_mul_right (h3.trans
    (mul_le_mul_right h4 _)) _)) _).trans_eq ?_)
  push_cast
  ring

end FRS
