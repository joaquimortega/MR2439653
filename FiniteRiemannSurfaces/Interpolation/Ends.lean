/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Interpolation.Setting

/-!
# Proposition 7 for a norm (blueprint M11)

The lemma I3 and `proposition7N`: a set is interpolating if and only if its parts in the ends
are.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
/-- The length of `∂̄` of a finite sum is at most the sum of the lengths. -/
private theorem length_dbar_sum_le {ι : Type} (s : Finset ι) {V : Set X} (hV : IsOpen V)
    {g : ι → X → ℂ} (hg : ∀ i ∈ s, IsSmoothOn V (g i)) {x : X} (hx : x ∈ V) :
    (Form01.dbar fun y ↦ ∑ i ∈ s, g i y).length V x
      ≤ ∑ i ∈ s, (Form01.dbar (g i)).length V x := by
  set e := chartAt ℂ x
  have he : e ∈ charts X := IsManifold.chart_mem_maximalAtlas x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (g i ∘ e.symm) (e x) := fun i hi ↦
    ((IsSmoothOn.isDbarSol hV (hg i hi)) e he x ⟨hxe, hx⟩).1
  have hco : (Form01.dbar fun y ↦ ∑ i ∈ s, g i y).coeff e x
      = ∑ i ∈ s, (Form01.dbar (g i)).coeff e x := by
    change AnalysisToolkit.dbar (fun z ↦ ∑ i ∈ s, (g i ∘ e.symm) z) (e x)
      = ∑ i ∈ s, AnalysisToolkit.dbar (g i ∘ e.symm) (e x)
    simp only [AnalysisToolkit.dbar, fderiv_fun_sum hd, _root_.sum_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Form01.length_eq he hxe, hco, ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)) _

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] in
/-- Disjointness of the collars, for points of the ends. -/
private theorem notMem_funnel_of_ne [TopologicalSpace X] [ChartedSpace ℂ X]
    (S : FiniteSurface X) {i j : Fin S.numEnds} (hij : j ≠ i) {x : X} {s t : ℝ}
    (hx : x ∈ S.funnel i s) : x ∉ S.funnel j t := fun hj ↦
  (S.disjoint_collar hij).le_bot ⟨hj.1, hx.1⟩

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The norm `N (1_V ·)` on the open set `V`. -/
private theorem IsWeightedNorm.restrict {V W : Set X} {N : (X → ℂ) → ℝ≥0∞}
    (hN : IsWeightedNorm W N) (hVW : V ⊆ W) :
    IsWeightedNorm V fun f ↦ N (V.indicator f) := by
  have hm : ∀ f : X → ℂ, MeasOn V f → MeasOn W (V.indicator f) := fun f hf ↦ by
    unfold MeasOn
    rwa [indicator_indicator, inter_eq_right.2 hVW]
  have hi : ∀ (U : Set X), U ⊆ V → ∀ f : X → ℂ, V.indicator (U.indicator f) = U.indicator f :=
    fun U hU f ↦ by rw [indicator_indicator, inter_eq_right.2 hU]
  refine
    { mono := fun f g hf h ↦ hN.mono _ _ (hm f hf) fun x _ ↦ ?_
      smul_le := fun c f hf ↦ ?_
      add_le := fun f g hf hg ↦ ?_
      fatou := fun F f hF hf h ↦ hN.fatou _ _ (fun n ↦ hm _ (hF n)) (hm f hf) fun x _ ↦ ?_
      finite_of_isCompact := fun K hK hKc ↦ ?_
      exists_le := fun U hUV hU K hKU hKc ↦ ?_ }
  · by_cases hx : x ∈ V
    · simpa [hx] using h x hx
    · simp [hx]
  · rw [indicator_complex_smul]
    exact hN.smul_le c _ (hm f hf)
  · rw [indicator_add']
    exact hN.add_le _ _ (hm f hf) (hm g hg)
  · by_cases hx : x ∈ V
    · simpa [hx] using h x hx
    · simp [hx]
  · rw [hi K hK]
    exact hN.finite_of_isCompact K (hK.trans hVW) hKc
  · obtain ⟨C, hC⟩ := hN.exists_le U (hUV.trans hVW) hU K hKU hKc
    refine ⟨C, fun f hf x hx ↦ ?_⟩
    simpa only [hi U hUV] using hC f hf x hx

omit [T2Space X] in
/-- The length of a smooth form is measurable. -/
theorem measOn_lengthC_of_isOpen
    {V : Set X} (hV : IsOpen V) (hc : IsCompact (closure V)) {η : Form01 X}
    (hη : η.IsSmoothOn V) : MeasOn V (η.lengthC V) := by
  have e : V.indicator (η.lengthC V)
      = fun x ↦ (((V.indicator (η.length V) x).toReal : ℝ) : ℂ) := by
    funext x
    by_cases hx : x ∈ V <;> simp [hx, Form01.lengthC]
  unfold MeasOn
  rw [e]
  exact Complex.measurable_ofReal.comp (hη.measurable_length hV hc).ennreal_toReal

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- A pointwise bound of the length of a form by functions gives a bound of its norm. -/
private theorem IsWeightedNorm.lengthC_le {ι : Type} [Fintype ι] {V : Set X}
    {N : (X → ℂ) → ℝ≥0∞} (hN : IsWeightedNorm V N) (η : Form01 X) (F : ι → X → ℂ) (r : ℝ≥0)
    (hη : MeasOn V (η.lengthC V)) (hF : ∀ i, MeasOn V (F i))
    (h : ∀ x ∈ V, η.length V x ≤ ∑ i, ENNReal.ofReal (r * ‖F i x‖)) :
    N (η.lengthC V) ≤ r * ∑ i, N (F i) := by
  set q : ℂ := ((r : ℝ) : ℂ) with hq
  have hq' : ‖q‖ₑ = (r : ℝ≥0∞) := by
    rw [hq, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  have hm : ∀ i, MeasOn V (q • fun x ↦ (‖F i x‖ : ℂ)) := fun i ↦
    (hF i).ofReal_norm.const_smul q
  refine (hN.le_sum Finset.univ hη (fun i _ ↦ hm i) fun x hx ↦ ?_).trans ?_
  · have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.ofReal_ne_top)
      (h x hx)
    rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.ofReal_ne_top] at h1
    rw [Form01.lengthC, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [ENNReal.toReal_ofReal (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)),
      Pi.smul_apply, norm_smul, hq, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (NNReal.coe_nonneg _), norm_norm]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ (hN.smul_le q _ (hF i).ofReal_norm).trans ?_
    rw [hq']
    exact mul_le_mul_right (hN.mono _ _ (hF i).ofReal_norm fun x _ ↦ by simp) _

omit [T2Space X] in
/-- Interpolation in the funnel of one end, with a constant and with the norm of the surface. -/
private theorem IsInterpSetting.exists_const_funnel {N D : (X → ℂ) → ℝ≥0∞}
    (h : IsInterpSetting S N Λ D) (i : Fin S.numEnds) (t : ℝ)
    (hI : IsInterpN (S.funnel i t) N (Λ ∩ S.funnel i t) D) :
    ∃ K : ℝ≥0, ∀ v : X → ℂ, D ((Λ ∩ S.funnel i t).indicator v) < ⊤ →
      ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (S.funnel i t) ∧ (∀ l ∈ Λ ∩ S.funnel i t, f l = v l) ∧
        N ((S.funnel i t).indicator f) ≤ K * D ((Λ ∩ S.funnel i t).indicator v) := by
  have h1 : IsInterpN (S.funnel i t) (fun f ↦ N ((S.funnel i t).indicator f))
      (Λ ∩ S.funnel i t) D := fun v hv ↦ by
    obtain ⟨f, hf, hfN, hfv⟩ := hI v hv
    exact ⟨f, hf, by simpa only [indicator_indicator, inter_self] using hfN, hfv⟩
  obtain ⟨K, hK⟩ := IsInterpN.exists_const (S.isOpen_funnel _)
    (h.norm.restrict (S.funnel_subset_carrier _)) h.data inter_subset_left inter_subset_right h1
  exact ⟨K, fun v hv ↦ by simpa only [indicator_indicator, inter_self] using hK v hv⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Gluing functions holomorphic in the funnels of the ends by cut-offs of width `T`: the glued
function is dominated by them, has `∂̄` of size `c / T`, and equals `f i` far in the end `i`. -/
private theorem exists_glue_funnels (hf : HasFunction (closure S.carrier))
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) :
    ∃ c : ℝ≥0, ∀ T : ℝ≥0, 0 < T → ∀ f : Fin S.numEnds → X → ℂ,
      (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f i) (S.funnel i (t i))) →
      ∃ p : X → ℂ, IsSmoothOn S.carrier p ∧
        (∀ x, ‖p x‖ ≤ ∑ i, ‖(S.funnel i (t i)).indicator (f i) x‖) ∧
        (∀ x ∈ S.carrier, (Form01.dbar p).length S.carrier x
          ≤ ∑ i, ENNReal.ofReal ((c / T : ℝ≥0) * ‖(S.funnel i (t i)).indicator (f i) x‖)) ∧
        ∀ i, ∀ x ∈ farEnd S i (2 * TauCeti.hyperbolicDist 0 (t i : ℂ) + 1 + T), p x = f i x := by
  have hSo := S.isOpen_carrier
  choose ci _ hci using fun i ↦ FiniteSurface.exists_length_dbar_cutOff_mul_le hf i (ht i)
  refine ⟨∑ i, (ci i).toNNReal, fun T hT0 f hfd ↦ ?_⟩
  have hT : (0 : ℝ) < T := NNReal.coe_pos.2 hT0
  set c : ℝ≥0 := ∑ i, (ci i).toNNReal
  set τ : Fin S.numEnds → ℝ := fun i ↦ 2 * TauCeti.hyperbolicDist 0 (t i : ℂ)
  set σ : Fin S.numEnds → ℝ := fun i ↦ τ i + 1
  have hτσ : ∀ i, τ i < σ i := fun i ↦ lt_add_one _
  set g : Fin S.numEnds → X → ℂ := fun i y ↦ (S.cutOff i (σ i) T y : ℂ) * f i y with hg
  have hgs : ∀ i, IsSmoothOn S.carrier (g i) := fun i ↦
    FiniteSurface.isSmoothOn_cutOff_mul (ht i) (hτσ i) T.coe_nonneg (hfd i)
  have hgF : ∀ i x, ‖g i x‖ ≤ ‖(S.funnel i (t i)).indicator (f i) x‖ := by
    intro i x
    by_cases hx : x ∈ S.funnel i (t i)
    · simp only [hg, indicator_of_mem hx, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (S.norm_cutOff_le _ _ _ _)
    · simp only [hg, FiniteSurface.cutOff_of_notMem_funnel (ht i) (hτσ i) T.coe_nonneg hx,
        Complex.ofReal_zero, zero_mul, norm_zero]
      exact norm_nonneg _
  refine ⟨fun y ↦ ∑ i, g i y, contMDiffOn_finsetSum fun i _ ↦ hgs i,
    fun x ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hgF i x), fun x hx ↦ ?_,
    fun i x hx ↦ ?_⟩
  · refine (length_dbar_sum_le _ hSo (fun i _ ↦ hgs i) hx).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (hci i (σ i) T (hτσ i) hT (f i) (hfd i) x hx).trans
      (indicator_le' (g := fun y ↦ ENNReal.ofReal
          ((c / T : ℝ≥0) * ‖(S.funnel i (t i)).indicator (f i) y‖))
        (fun y hy ↦ ?_) (fun _ _ ↦ zero_le) x)
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [indicator_of_mem hy.1, NNReal.coe_div]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ T.coe_nonneg)
      (norm_nonneg _)
    refine (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 ?_)
    exact Finset.single_le_sum (f := fun i ↦ (ci i).toNNReal) (fun _ _ ↦ zero_le)
      (Finset.mem_univ i)
  · have hxV : x ∈ S.funnel i (t i) := farEnd_subset_funnel (ht i)
      (by have := hτσ i; change τ i ≤ _; linarith) hx
    change ∑ j, g j x = f i x
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun hi ↦ (hi (Finset.mem_univ i)).elim]
    · have h1 : S.cutOff i (σ i) T x = 1 := by
        rw [FiniteSurface.cutOff, indicator_of_mem hx.1]
        refine Real.smoothTransition.one_of_one_le ((one_le_div hT).2 ?_)
        have h2 : σ i + T < 2 * TauCeti.hyperbolicDist 0 (S.collar i x) := hx.2
        linarith
      simp only [hg, h1, Complex.ofReal_one, one_mul]
    · simp only [hg, FiniteSurface.cutOff_of_notMem_funnel (ht j) (hτσ j) T.coe_nonneg
        (notMem_funnel_of_ne S hj hxV), Complex.ofReal_zero, zero_mul]

omit [T2Space X] in
/-- A smooth function whose `∂̄` is bounded by functions of bounded norm is close in norm to a
holomorphic function. -/
private theorem exists_holo_correction (hc : IsCompact (closure S.carrier))
    {N : (X → ℂ) → ℝ≥0∞} (hN : IsWeightedNorm S.carrier N) {C₆ : ℝ≥0}
    (h6 : HasDbarN S.carrier N C₆) {ι : Type} [Fintype ι] {p : X → ℂ}
    (hp : IsSmoothOn S.carrier p) {F : ι → X → ℂ} (hF : ∀ i, MeasOn S.carrier (F i))
    {r M : ℝ≥0} {D₀ : ℝ≥0∞} (hD₀ : D₀ < ⊤) (hsum : ∑ i, N (F i) ≤ M * D₀)
    (hlen : ∀ x ∈ S.carrier,
      (Form01.dbar p).length S.carrier x ≤ ∑ i, ENNReal.ofReal (r * ‖F i x‖)) :
    ∃ u : X → ℂ, MeasOn S.carrier u ∧ N u ≤ (C₆ * r * M : ℝ≥0) * D₀ ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (p - u) S.carrier := by
  have hSo := S.isOpen_carrier
  have hηs := Form01.isSmoothOn_dbar hSo hp
  have hηN : N ((Form01.dbar p).lengthC S.carrier) ≤ r * (M * D₀) :=
    (hN.lengthC_le _ F r (measOn_lengthC_of_isOpen hSo hc hηs) hF hlen).trans
      (mul_le_mul_right hsum _)
  obtain ⟨u, hus, hsol, huN⟩ := h6 _ hηs (hηN.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hD₀)))
  refine ⟨u, measOn_of_continuousOn hSo hus.continuousOn,
    huN.trans ((mul_le_mul_right hηN _).trans_eq ?_), (isDbarSol_zero_iff hSo).1 ?_⟩
  · push_cast
    ring
  · simpa only [sub_self] using (IsSmoothOn.isDbarSol hSo hp).sub hsol

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- If `p - u` is holomorphic and `p` interpolates far in the ends, then the error of `p - u` on
the data far in the ends is controlled by the norm of `u`, by Plancherel-Polya. -/
private theorem IsInterpSetting.data_sub_le {N D : (X → ℂ) → ℝ≥0∞}
    (h : IsInterpSetting S N Λ D) {t s : Fin S.numEnds → ℝ} (ht : ∀ i, t i ∈ Ioo (S.inner i) 1)
    (hs : ∀ i, 2 * TauCeti.hyperbolicDist 0 (t i : ℂ) ≤ s i) {f : Fin S.numEnds → X → ℂ}
    (hfd : ∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f i) (S.funnel i (t i))) {p u v : X → ℂ}
    (hum : MeasOn S.carrier u) (hH : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (p - u) S.carrier)
    (hpf : ∀ i, ∀ x ∈ farEnd S i (s i), p x = f i x)
    (hfv : ∀ i, ∀ l ∈ Λ ∩ farEnd S i (s i + 1), f i l = v l) {P : ℝ≥0}
    (hP : ∀ i, ∀ w : X → ℂ, MeasOn S.carrier w → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) w (farEnd S i (s i)) →
      D ((Λ ∩ farEnd S i (s i + 1)).indicator w) ≤ P * N w) :
    D ((Λ ∩ ⋃ i, farEnd S i (s i + 1)).indicator (v - (p - u)))
      ≤ S.numEnds * (P * N u) := by
  set Λf := Λ ∩ ⋃ i, farEnd S i (s i + 1)
  have hPP : ∀ i, D ((Λ ∩ farEnd S i (s i + 1)).indicator u) ≤ P * N u := by
    intro i
    have hsub := (farEnd_subset_funnel (ht i) (hs i)).trans (S.funnel_subset_carrier _)
    have hud : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (farEnd S i (s i)) := by
      refine (((hfd i).mono (farEnd_subset_funnel (ht i) (hs i))).sub (hH.mono hsub)).congr
        fun x hx ↦ ?_
      rw [Pi.sub_apply, ← hpf i x hx, Pi.sub_apply, sub_sub_cancel]
    exact hP i u hum hud
  have h1 : D (Λf.indicator (v - (p - u)))
      ≤ ∑ i, D ((Λ ∩ farEnd S i (s i + 1)).indicator u) := by
    refine h.data.le_sum _ fun x hx ↦ ?_
    by_cases hxf : x ∈ Λf
    swap
    · rw [indicator_of_notMem hxf, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxf.2
    have hi' : x ∈ farEnd S i (s i) := ⟨hi.1, (lt_add_one _).trans hi.2⟩
    have e : (v - (p - u)) x = u x := by
      rw [Pi.sub_apply, Pi.sub_apply, hpf i x hi', hfv i x ⟨hx, hi⟩, sub_sub_cancel]
    rw [indicator_of_mem hxf, e]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j ↦ ‖(Λ ∩ farEnd S j (s j + 1)).indicator u x‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    rw [indicator_of_mem (show x ∈ Λ ∩ farEnd S i (s i + 1) from ⟨hx, hi⟩)]
  refine h1.trans ((Finset.sum_le_sum fun i _ ↦ hPP i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **I3**: if all the ends are interpolating, so is the part of `Λ` far enough in the ends. -/
private theorem IsInterpSetting.exists_isInterpN_far {N D : (X → ℂ) → ℝ≥0∞}
    (h : IsInterpSetting S N Λ D) (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1)
    (hI : ∀ i, IsInterpN (S.funnel i (t i)) N (Λ ∩ S.funnel i (t i)) D) :
    ∃ s : Fin S.numEnds → ℝ, IsInterpN S.carrier N (Λ ∩ ⋃ i, farEnd S i (s i)) D := by
  have hSo := S.isOpen_carrier
  have hVo : ∀ i, IsOpen (S.funnel i (t i)) := fun i ↦ S.isOpen_funnel _
  have hVS : ∀ i, S.funnel i (t i) ⊆ S.carrier := fun i ↦ S.funnel_subset_carrier _
  -- the constants: interpolation in the ends, gluing, Plancherel-Polya, `∂̄`
  choose Ki hKi using fun i ↦ h.exists_const_funnel i (t i) (hI i)
  obtain ⟨c, hglue⟩ := exists_glue_funnels h.hasFunction t ht
  choose CPi hPi using fun i ↦ h.pp i (t i) (ht i)
  obtain ⟨C₆, h6⟩ := h.dbar
  set n : ℝ≥0 := ((S.numEnds : ℕ) : ℝ≥0) with hn
  set K : ℝ≥0 := ∑ i, Ki i
  set P : ℝ≥0 := 1 + ∑ i, CPi i
  set T : ℝ≥0 := 1 + 2 * n ^ 2 * P * C₆ * c * K with hTdef
  have hT : 0 < T := lt_add_of_pos_of_le zero_lt_one zero_le
  set τ : Fin S.numEnds → ℝ := fun i ↦ 2 * TauCeti.hyperbolicDist 0 (t i : ℂ)
  set σ : Fin S.numEnds → ℝ := fun i ↦ τ i + 1
  have hτs : ∀ i, τ i ≤ σ i + T := fun i ↦
    (lt_add_one _).le.trans (le_add_of_nonneg_right T.coe_nonneg)
  refine ⟨fun i ↦ σ i + T + 1, ?_⟩
  set Λf := Λ ∩ ⋃ i, farEnd S i (σ i + T + 1)
  refine IsInterpN.of_approx hSo h.norm h.data inter_subset_left
    (inter_subset_left.trans h.subset) (n * K + C₆ * n * c * K) fun v hv ↦ ?_
  set D₀ := D (Λf.indicator v)
  -- interpolation in the ends
  have hf : ∀ i, ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (S.funnel i (t i)) ∧
      (∀ l ∈ Λ ∩ S.funnel i (t i), f l = Λf.indicator v l) ∧
      N ((S.funnel i (t i)).indicator f) ≤ K * D₀ := by
    intro i
    have hle : D ((Λ ∩ S.funnel i (t i)).indicator (Λf.indicator v)) ≤ D₀ :=
      h.data.mono _ _ trivial fun x _ ↦ norm_indicator_le_norm_self _ _
    obtain ⟨f, hf, hfv, hfN⟩ := hKi i _ (hle.trans_lt hv)
    refine ⟨f, hf, hfv, hfN.trans (mul_le_mul' (ENNReal.coe_le_coe.2 ?_) hle)⟩
    exact Finset.single_le_sum (f := Ki) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  choose f hfd hfv hfN using hf
  set F : Fin S.numEnds → X → ℂ := fun i ↦ (S.funnel i (t i)).indicator (f i) with hF
  have hFm : ∀ i, MeasOn S.carrier (F i) := fun i ↦ by
    unfold MeasOn
    rw [hF, indicator_indicator, inter_eq_right.2 (hVS i)]
    exact measOn_of_holo (hVo i) (hfd i)
  have hsumF : ∑ i, N (F i) ≤ (n * K : ℝ≥0) * D₀ := by
    refine (Finset.sum_le_sum fun i _ ↦ hfN i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn, ENNReal.coe_mul,
      ENNReal.coe_natCast, mul_assoc]
  -- the cut-offs and the correction by `∂̄`
  obtain ⟨p, hps, hpF, hlen, hpf⟩ := hglue T hT f hfd
  obtain ⟨u, hum, huN, hHd⟩ := exists_holo_correction h.isCompact_closure h.norm h6 hps hFm hv
    hsumF hlen
  have huN' : N u ≤ (C₆ * (c / T) * n * K : ℝ≥0) * D₀ := by
    rwa [mul_assoc (C₆ * (c / T))]
  refine ⟨p - u, hHd, ?_, ?_⟩
  · have hHm : MeasOn S.carrier (S.carrier.indicator (p - u)) :=
      measOn_of_holo hSo (hHd.congr fun x hx ↦ indicator_of_mem hx _)
    have h1 : N (S.carrier.indicator (p - u))
        ≤ ∑ j : Option (Fin S.numEnds), N (j.elim u F) := by
      refine h.norm.le_sum _ hHm (fun j _ ↦ ?_) fun x hx ↦ ?_
      · cases j
        exacts [hum, hFm _]
      · rw [indicator_of_mem hx, Fintype.sum_option, Pi.sub_apply, add_comm]
        exact (norm_sub_le _ _).trans (add_le_add_left (hpF x) _)
    rw [Fintype.sum_option] at h1
    refine h1.trans ?_
    have h2 : N u ≤ (C₆ * n * c * K : ℝ≥0) * D₀ := by
      refine huN'.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _)
      have : c / T ≤ c := div_le_self zero_le le_self_add
      calc C₆ * (c / T) * n * K ≤ C₆ * c * n * K := by gcongr
        _ = C₆ * n * c * K := by ring
    refine (add_le_add h2 hsumF).trans_eq ?_
    push_cast
    ring
  · have hPP : ∀ i, ∀ w : X → ℂ, MeasOn S.carrier w →
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) w (farEnd S i (σ i + T)) →
        D ((Λ ∩ farEnd S i (σ i + T + 1)).indicator w) ≤ P * N w := fun i w hwm hwd ↦ by
      refine (hPi i _ (hτs i) w hwm hwd).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _)
      exact (Finset.single_le_sum (f := CPi) (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans
        le_add_self
    have hfv' : ∀ i, ∀ l ∈ Λ ∩ farEnd S i (σ i + T + 1), f i l = v l := fun i l hl ↦ by
      have h2 := hfv i l ⟨hl.1, farEnd_subset_funnel (ht i)
        ((hτs i).trans (lt_add_one _).le) hl.2⟩
      rwa [indicator_of_mem (show l ∈ Λf from ⟨hl.1, mem_iUnion_of_mem i hl.2⟩)] at h2
    refine (h.data_sub_le ht hτs hfd hum hHd hpf hfv' hPP).trans
      ((mul_le_mul_right (mul_le_mul_right huN' _) _).trans ?_)
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    have key : n * P * (C₆ * (c / T) * n * K) ≤ 2⁻¹ := by
      have e : n * P * (C₆ * (c / T) * n * K) = n ^ 2 * P * C₆ * c * K / T := by
        field_simp
      rw [e, div_le_iff₀ hT, le_inv_mul_iff₀ two_pos]
      calc 2 * (n ^ 2 * P * C₆ * c * K) = 2 * n ^ 2 * P * C₆ * c * K := by ring
        _ ≤ T := by
          rw [hTdef]
          exact le_add_self
    have := ENNReal.coe_le_coe.2 key
    rw [ENNReal.coe_inv two_ne_zero] at this
    push_cast [hn] at this ⊢
    exact this

/-! ### Proposition 7 -/

/-- **Proposition 7** for a norm. -/
theorem proposition7N {N D : (X → ℂ) → ℝ≥0∞} (h : IsInterpSetting S N Λ D)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) :
    IsInterpN S.carrier N Λ D ↔
      ∀ i, IsInterpN (S.funnel i (t i)) N (Λ ∩ S.funnel i (t i)) D := by
  constructor
  · intro hI i v hv
    set V := S.funnel i (t i)
    have hVS : V ⊆ S.carrier := S.funnel_subset_carrier _
    have e : Λ.indicator ((Λ ∩ V).indicator v) = (Λ ∩ V).indicator v := by
      rw [indicator_indicator, inter_eq_right.2 inter_subset_left]
    obtain ⟨f, hf, hfN, hfv⟩ := hI ((Λ ∩ V).indicator v) (by rwa [e])
    have hfV := hf.mono hVS
    have hm : MeasOn S.carrier (V.indicator f) := by
      unfold MeasOn
      rw [indicator_indicator, inter_eq_right.2 hVS]
      exact measOn_of_holo (S.isOpen_funnel _) hfV
    refine ⟨f, hfV, lt_of_le_of_lt (h.norm.mono _ _ hm fun x hx ↦ ?_) hfN, fun l hl ↦ ?_⟩
    · rw [indicator_of_mem hx]
      exact norm_indicator_le_norm_self _ _
    · rw [hfv l hl.1, indicator_of_mem hl]
  · intro hI
    obtain ⟨s, hs⟩ := h.exists_isInterpN_far t ht hI
    set Λf := Λ ∩ ⋃ i, farEnd S i (s i)
    obtain ⟨K, hKS, hKc, hK⟩ := exists_isCompact_diff_farEnd h.isCompact_closure s
    have hfin : (Λ \ Λf).Finite := by
      refine (h.separated.finite_inter_of_isCompact S.isOpen_carrier h.hasFunction hKc
        hKS).subset fun x hx ↦ ⟨hx.1, by_contra fun hxK ↦ hx.2 ⟨hx.1, ?_⟩⟩
      exact mem_iUnion.2 (hK x (h.subset hx.1) hxK)
    have key : ∀ F : Set X, F.Finite → F ⊆ Λ → IsInterpN S.carrier N (Λf ∪ F) D := by
      intro F hF
      induction F, hF using Set.Finite.induction_on with
      | empty =>
        intro _
        rwa [union_empty]
      | @insert a F _ _ ih =>
        intro hsub
        have hFΛ := (subset_insert _ _).trans hsub
        rw [union_insert]
        exact IsInterpN.insert h (union_subset inter_subset_left hFΛ)
          (hsub (mem_insert _ _)) (ih hFΛ)
    have := key _ hfin sdiff_subset
    rwa [union_sdiff_cancel inter_subset_left] at this

end FRS
