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
# Tools for the `L^p` theorems: the norms and the disc (blueprint M16)

The `p`-th powers of the norms, the estimate for `∂̄` in the disc and the hypotheses of
Proposition 7 in the disc. The ends of the surface are in `Lp/Surface.lean`.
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
  obtain ⟨c, C, _, hw⟩ := h.exists_isDW
  obtain ⟨K, hK⟩ := exists_eLpNorm_cnt1_le_local C hδ
  refine ⟨K, fun s _ u _ hud ↦ ?_⟩
  set Λ' := Λ ∩ {l | s + 1 < dd 0 l}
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
    have hsub : 𝔻 ∩ {z | ∃ l ∈ Λ', dd z l < 1 / 2} ⊆ ball 0 1 := inter_subset_left
    rw [indicator_indicator, inter_eq_left.2 hsub]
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
      hg.hasFunction hg.compactDbar hN (fun _ ↦ Φ) (fun _ ↦ m) (fun _ ↦ h) hp hp' fun i t _ ↦ ?_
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

end FRS
