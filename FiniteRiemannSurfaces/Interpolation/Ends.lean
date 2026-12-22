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
private theorem measOn_lengthC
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
  have hm : ∀ i, MeasOn V (q • fun x ↦ (‖F i x‖ : ℂ)) := fun i ↦ by
    unfold MeasOn
    rw [indicator_complex_smul]
    exact ((hF i).ofReal_norm).const_smul q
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

/-- **I3**: if all the ends are interpolating, so is the part of `Λ` far enough in the ends. -/
private theorem IsInterpSetting.exists_isInterpN_far {N D : (X → ℂ) → ℝ≥0∞}
    (h : IsInterpSetting S N Λ D) (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1)
    (hI : ∀ i, IsInterpN (S.funnel i (t i)) N (Λ ∩ S.funnel i (t i)) D) :
    ∃ s : Fin S.numEnds → ℝ, IsInterpN S.carrier N (Λ ∩ ⋃ i, farEnd S i (s i)) D := by
  have hSo := S.isOpen_carrier
  have hVo : ∀ i, IsOpen (S.funnel i (t i)) := fun i ↦ S.isOpen_funnel _
  have hVS : ∀ i, S.funnel i (t i) ⊆ S.carrier := fun i ↦ S.funnel_subset_carrier _
  -- the constants: interpolation in the ends, cut-offs, Plancherel-Polya, `∂̄`
  have hK : ∀ i, ∃ K : ℝ≥0, ∀ v : X → ℂ, D ((Λ ∩ S.funnel i (t i)).indicator v) < ⊤ →
      ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (S.funnel i (t i)) ∧
        (∀ l ∈ Λ ∩ S.funnel i (t i), f l = v l) ∧
        N ((S.funnel i (t i)).indicator f) ≤ K * D ((Λ ∩ S.funnel i (t i)).indicator v) := by
    intro i
    have h1 : IsInterpN (S.funnel i (t i)) (fun f ↦ N ((S.funnel i (t i)).indicator f))
        (Λ ∩ S.funnel i (t i)) D := fun v hv ↦ by
      obtain ⟨f, hf, hfN, hfv⟩ := hI i v hv
      exact ⟨f, hf, by simpa only [indicator_indicator, inter_self] using hfN, hfv⟩
    obtain ⟨K, hK⟩ := IsInterpN.exists_const (hVo i) (h.norm.restrict (hVS i)) h.data
      inter_subset_left inter_subset_right h1
    exact ⟨K, fun v hv ↦ by simpa only [indicator_indicator, inter_self] using hK v hv⟩
  choose Ki hKi using hK
  choose ci _ hci using fun i ↦ FiniteSurface.exists_length_dbar_cutOff_mul_le
    h.isCompact_closure h.hasFunction i (ht i)
  choose CPi hPi using fun i ↦ h.pp i (t i) (ht i)
  obtain ⟨C₆, h6⟩ := h.dbar
  set n : ℝ≥0 := ((S.numEnds : ℕ) : ℝ≥0) with hn
  set K : ℝ≥0 := ∑ i, Ki i
  set c : ℝ≥0 := ∑ i, (ci i).toNNReal
  set P : ℝ≥0 := 1 + ∑ i, CPi i
  set T : ℝ≥0 := 1 + 2 * n ^ 2 * P * C₆ * c * K with hTdef
  have hT : (0 : ℝ) < T := by
    rw [hTdef]
    push_cast
    positivity
  set τ : Fin S.numEnds → ℝ := fun i ↦ 2 * TauCeti.hyperbolicDist 0 (t i : ℂ)
  set σ : Fin S.numEnds → ℝ := fun i ↦ τ i + 1
  have hτσ : ∀ i, τ i < σ i := fun i ↦ lt_add_one _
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
  -- the cut-offs
  set g : Fin S.numEnds → X → ℂ := fun i y ↦ (S.cutOff i (σ i) T y : ℂ) * f i y with hg
  have hgs : ∀ i, IsSmoothOn S.carrier (g i) := fun i ↦
    FiniteSurface.isSmoothOn_cutOff_mul (ht i) (hτσ i) T.coe_nonneg (hfd i)
  set p : X → ℂ := fun y ↦ ∑ i, g i y
  have hps : IsSmoothOn S.carrier p := contMDiffOn_finsetSum fun i _ ↦ hgs i
  have hgF : ∀ i x, ‖g i x‖ ≤ ‖F i x‖ := by
    intro i x
    by_cases hx : x ∈ S.funnel i (t i)
    · rw [hF, hg]
      simp only [indicator_of_mem hx, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (S.norm_cutOff_le _ _ _ _)
    · simp only [hg, FiniteSurface.cutOff_of_notMem_funnel (ht i) (hτσ i) T.coe_nonneg hx,
        Complex.ofReal_zero, zero_mul, norm_zero]
      exact norm_nonneg _
  set η := Form01.dbar p with hη
  have hηs : η.IsSmoothOn S.carrier := Form01.isSmoothOn_dbar hSo hps
  have hlen : ∀ x ∈ S.carrier, η.length S.carrier x
      ≤ ∑ i, ENNReal.ofReal ((c / T : ℝ≥0) * ‖F i x‖) := by
    intro x hx
    refine (length_dbar_sum_le _ hSo (fun i _ ↦ hgs i) hx).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (hci i (σ i) T (hτσ i) hT (f i) (hfd i) x hx).trans
      (indicator_le' (g := fun y ↦ ENNReal.ofReal ((c / T : ℝ≥0) * ‖F i y‖))
        (fun y hy ↦ ?_) (fun _ _ ↦ zero_le) x)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hF]
    simp only [indicator_of_mem hy.1, NNReal.coe_div]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ T.coe_nonneg)
      (norm_nonneg _)
    refine (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 ?_)
    exact Finset.single_le_sum (f := fun i ↦ (ci i).toNNReal) (fun _ _ ↦ zero_le)
      (Finset.mem_univ i)
  have hηm : MeasOn S.carrier (η.lengthC S.carrier) :=
    measOn_lengthC hSo h.isCompact_closure hηs
  -- the norm of `∂̄p`
  have hsumF : ∑ i, N (F i) ≤ n * (K * D₀) := by
    refine (Finset.sum_le_sum fun i _ ↦ hfN i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn,
      ENNReal.coe_natCast]
  have hηN : N (η.lengthC S.carrier) ≤ (c / T : ℝ≥0) * (n * (K * D₀)) :=
    (h.norm.lengthC_le η F (c / T) hηm hFm hlen).trans (mul_le_mul_right hsumF _)
  have hηfin : N (η.lengthC S.carrier) < ⊤ := hηN.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hv)))
  obtain ⟨u, hus, hsol, huN⟩ := h6 η hηs hηfin
  have huN' : N u ≤ (C₆ * (c / T) * n * K : ℝ≥0) * D₀ := by
    refine huN.trans ((mul_le_mul_right hηN _).trans_eq ?_)
    push_cast
    ring
  have hum : MeasOn S.carrier u := measOn_of_continuousOn hSo hus.continuousOn
  set H : X → ℂ := p - u with hH
  have hHd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H S.carrier := by
    refine (isDbarSol_zero_iff hSo).1 ?_
    have := (IsSmoothOn.isDbarSol hSo hps).sub hsol
    rwa [← hη, sub_self] at this
  -- far in the ends `p` is the interpolating function of the end
  have hpf : ∀ i, ∀ x ∈ farEnd S i (σ i + T), p x = f i x := by
    intro i x hx
    have hxV : x ∈ S.funnel i (t i) := farEnd_subset_funnel (ht i)
      (by have := hτσ i; have := hT; change τ i ≤ _; linarith) hx
    change ∑ j, g j x = f i x
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun hi ↦ (hi (Finset.mem_univ i)).elim]
    · have h1 : S.cutOff i (σ i) T x = 1 := by
        rw [FiniteSurface.cutOff, indicator_of_mem hx.1]
        refine Real.smoothTransition.one_of_one_le ((one_le_div hT).2 ?_)
        linarith [hx.2]
      simp only [hg, h1, Complex.ofReal_one, one_mul]
    · simp only [hg, FiniteSurface.cutOff_of_notMem_funnel (ht j) (hτσ j) T.coe_nonneg
        (notMem_funnel_of_ne S hj hxV), Complex.ofReal_zero, zero_mul]
  have hPP : ∀ i, D ((Λ ∩ farEnd S i (σ i + T + 1)).indicator u) ≤ P * N u := by
    intro i
    have hs : τ i ≤ σ i + T := by
      have := hτσ i
      linarith
    have hsub := (farEnd_subset_funnel (ht i) hs).trans (hVS i)
    have hud : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (farEnd S i (σ i + T)) := by
      refine (((hfd i).mono (farEnd_subset_funnel (ht i) hs)).sub (hHd.mono hsub)).congr
        fun x hx ↦ ?_
      rw [Pi.sub_apply, ← hpf i x hx, hH, Pi.sub_apply, sub_sub_cancel]
    refine (hPi i _ hs u hum hud).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _)
    exact (Finset.single_le_sum (f := CPi) (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans
      le_add_self
  refine ⟨H, hHd, ?_, ?_⟩
  · have hHm : MeasOn S.carrier (S.carrier.indicator H) :=
      measOn_of_holo hSo (hHd.congr fun x hx ↦ indicator_of_mem hx _)
    have h1 : N (S.carrier.indicator H) ≤ ∑ j : Option (Fin S.numEnds), N (j.elim u F) := by
      refine h.norm.le_sum _ hHm (fun j _ ↦ ?_) fun x hx ↦ ?_
      · cases j
        exacts [hum, hFm _]
      · rw [indicator_of_mem hx, Fintype.sum_option, hH, Pi.sub_apply, add_comm]
        refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hgF i x)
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
  · have h1 : D (Λf.indicator (v - H)) ≤ ∑ i, D ((Λ ∩ farEnd S i (σ i + T + 1)).indicator u) := by
      refine h.data.le_sum _ fun x hx ↦ ?_
      by_cases hxf : x ∈ Λf
      swap
      · rw [indicator_of_notMem hxf, norm_zero]
        exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxf.2
      have hi' : x ∈ farEnd S i (σ i + T) := ⟨hi.1, (lt_add_one _).trans hi.2⟩
      have hxV : x ∈ S.funnel i (t i) := farEnd_subset_funnel (ht i)
        (by have := hτσ i; have := hT; change τ i ≤ _; linarith) hi'
      have e : (v - H) x = u x := by
        have h2 := hfv i x ⟨hx, hxV⟩
        rw [indicator_of_mem hxf] at h2
        rw [Pi.sub_apply, hH, Pi.sub_apply, hpf i x hi', h2, sub_sub_cancel]
      rw [indicator_of_mem hxf, e]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j ↦ ‖(Λ ∩ farEnd S j (σ j + T + 1)).indicator u x‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
      rw [indicator_of_mem (show x ∈ Λ ∩ farEnd S i (σ i + T + 1) from ⟨hx, hi⟩)]
    refine h1.trans ((Finset.sum_le_sum fun i _ ↦ (hPP i).trans (mul_le_mul_right huN' _)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← mul_assoc]
    refine mul_le_mul_left ?_ _
    have key : n * P * (C₆ * (c / T) * n * K) ≤ 2⁻¹ := by
      have hT0 : T ≠ 0 := by
        rw [hTdef]
        positivity
      have e : n * P * (C₆ * (c / T) * n * K) = n ^ 2 * P * C₆ * c * K / T := by
        field_simp
      rw [e, div_le_iff₀ (pos_iff_ne_zero.2 hT0), le_inv_mul_iff₀ two_pos]
      calc 2 * (n ^ 2 * P * C₆ * c * K) = 2 * n ^ 2 * P * C₆ * c * K := by ring
        _ ≤ T := by
          rw [hTdef]
          exact le_add_self
    have := ENNReal.coe_le_coe.2 key
    rw [ENNReal.coe_inv two_ne_zero] at this
    push_cast at this ⊢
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
