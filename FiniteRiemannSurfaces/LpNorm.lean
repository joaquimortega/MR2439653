/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Interpolation
public import FiniteRiemannSurfaces.Disc.Necessity
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import OrtegaCerdaMultipliers.ModelKernelsBase

/-!
# The `L^p` norms (blueprint M10, D6 and M11)

The norm `‖f e^{-w}‖_{L^p(σ)}`, for a measure `σ` comparable with Lebesgue measure in the charts,
is a weighted norm, and data with compact support can be reduced to bounded data
(`coreReduction_lpNorm`). For the local solutions of `∂̄` this uses the Cauchy transform of the
data multiplied by a cut-off, which is bounded in `L^p` by the Schur test.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-- `σ` is comparable to Lebesgue measure in the charts, on compact sets. -/
def IsLocallyLebesgue (V : Set X) (σ : Measure X) : Prop :=
  ∀ e ∈ atlas ℂ X, ∀ L ⊆ e.target ∩ e.symm ⁻¹' V, IsCompact L → ∃ k : ℝ≥0, 1 ≤ k ∧
    k⁻¹ • volume.restrict L ≤ ((σ.restrict e.source).map e).restrict L ∧
    ((σ.restrict e.source).map e).restrict L ≤ k • volume.restrict L

/-- The norm `‖f e^{-w}‖_{L^p(σ)}` on `V`. -/
noncomputable def lpNorm (V : Set X) (w : X → ℝ) (σ : Measure X) (p : ℝ≥0∞) (f : X → ℂ) : ℝ≥0∞ :=
  eLpNorm (V.indicator fun x ↦ f x * (Real.exp (-w x) : ℝ)) p σ

/-! ### Changes of measure -/

/-- Multiplying the measure by a constant costs at most that constant in the `L^p` norm. -/
private theorem eLpNorm_smul_measure_le {α : Type*} [MeasurableSpace α] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c : ℝ≥0) (F : α → ℂ) (m : Measure α) :
    eLpNorm F p ((c : ℝ≥0∞) • m) ≤ (max 1 c : ℝ≥0) * eLpNorm F p m := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.2 hc), smul_eq_mul]
  refine mul_le_mul_left ?_ _
  have h1 : (1 / p).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.div_le_of_le_mul (a := 1) (b := 1)
      (c := p) (by rwa [one_mul]))
    simpa using this
  have h2 : (1 : ℝ≥0∞) ≤ (max 1 c : ℝ≥0) := by exact_mod_cast le_max_left 1 c
  calc (c : ℝ≥0∞) ^ (1 / p).toReal ≤ ((max 1 c : ℝ≥0) : ℝ≥0∞) ^ (1 / p).toReal :=
        ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 (le_max_right _ _)) ENNReal.toReal_nonneg
    _ ≤ ((max 1 c : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le h2 h1
    _ = (max 1 c : ℝ≥0) := ENNReal.rpow_one _

/-- The `L^p` norm after an affine change of variable `ζ ↦ c + r ζ`, `r > 0`. -/
private theorem exists_eLpNorm_comp_affine_le (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ p : ℝ≥0∞, 1 ≤ p → ∀ (s : Set ℂ) (F : ℂ → ℂ),
      eLpNorm (fun ζ ↦ F (c + r * ζ)) p (volume.restrict ((fun ζ : ℂ ↦ c + r * ζ) ⁻¹' s))
        ≤ C * eLpNorm F p (volume.restrict s) := by
  set A : ℂ → ℂ := fun ζ ↦ c + r * ζ with hA
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hAe : MeasurableEmbedding A :=
    ((Homeomorph.mulLeft₀ (r : ℂ) hr0).trans (Homeomorph.addLeft c)).measurableEmbedding
  set d : ℝ≥0 := ((r ^ 2)⁻¹).toNNReal
  have hmap : Measure.map A volume = (d : ℝ≥0∞) • volume := by
    have e : A = (fun z ↦ c + z) ∘ fun z : ℂ ↦ r • z := by
      funext z
      simp [hA, Complex.real_smul]
    rw [e, ← Measure.map_map (measurable_const_add c) (measurable_const_smul r),
      Measure.map_addHaar_smul volume hr.ne', Complex.finrank_real_complex,
      abs_of_nonneg (by positivity), Measure.map_smul, map_add_left_eq_self]
    · rfl
    · exact (measurable_const_add c).aemeasurable
  refine ⟨max 1 d, fun p hp s F ↦ ?_⟩
  change eLpNorm (F ∘ A) p _ ≤ _
  rw [← hAe.eLpNorm_map_measure, ← hAe.restrict_map, hmap, Measure.restrict_smul]
  exact eLpNorm_smul_measure_le hp d F _

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- In a chart, on a compact set, the `L^p` norms for `σ` and for Lebesgue measure are
comparable. -/
private theorem IsLocallyLebesgue.exists_eLpNorm_le {V : Set X} {σ : Measure X}
    (hσ : IsLocallyLebesgue V σ) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X)
    {L : Set ℂ} (hL : L ⊆ e.target ∩ e.symm ⁻¹' V) (hLc : IsCompact L) :
    σ (e.source ∩ e ⁻¹' L) < ⊤ ∧ ∃ k : ℝ≥0, ∀ p : ℝ≥0∞, 1 ≤ p → ∀ G : X → ℂ, Measurable G →
      eLpNorm (G ∘ e.symm) p (volume.restrict L) ≤ k * eLpNorm G p σ ∧
        eLpNorm ((e.source ∩ e ⁻¹' L).indicator G) p σ
          ≤ k * eLpNorm (G ∘ e.symm) p (volume.restrict L) := by
  obtain ⟨k, hk1, hlo, hhi⟩ := hσ e he L hL hLc
  set s := e.source ∩ e ⁻¹' L
  have hsm : MeasurableSet s := measurableSet_source_inter_preimage e hLc.measurableSet
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk1).ne'
  have hae : AEMeasurable e (σ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hm : Measure.map e (σ.restrict s)
      = (Measure.map e (σ.restrict e.source)).restrict L := by
    rw [Measure.restrict_map_of_aemeasurable hae hLc.measurableSet,
      Measure.restrict_restrict' e.open_source.measurableSet, inter_comm]
  have hfin : σ s < ⊤ := by
    have h1 := hhi univ
    rw [Measure.restrict_apply_univ, smul_apply, Measure.restrict_apply_univ,
      map_restrict_source_apply e σ hLc.measurableSet] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hLc.measure_lt_top)
  refine ⟨hfin, k, fun p hp G hG ↦ ?_⟩
  have hHm : AEStronglyMeasurable (G ∘ e.symm) (volume.restrict L) :=
    (hG.comp_aemeasurable ((e.continuousOn_symm.mono fun z hz ↦ (hL hz).1).aemeasurable
      hLc.measurableSet)).aestronglyMeasurable
  have hle : Measure.map e (σ.restrict s) ≤ (k : ℝ≥0∞) • volume.restrict L := by
    rw [hm]
    exact hhi
  have heq : eLpNorm (G ∘ e.symm) p (Measure.map e (σ.restrict s))
      = eLpNorm G p (σ.restrict s) := by
    rw [eLpNorm_map_measure ((hHm.smul_measure _).mono_measure hle)
      ((e.continuousOn.mono inter_subset_left).aemeasurable hsm)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hsm] with x hx
    simp only [Function.comp_apply, e.left_inv hx.1]
  have hmax : max 1 k = k := max_eq_right hk1
  constructor
  · have hge : volume.restrict L ≤ (k : ℝ≥0∞) • Measure.map e (σ.restrict s) := by
      rw [hm]
      refine Measure.le_iff'.2 fun t ↦ ?_
      have h1 := hlo t
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hk0,
        ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hk0) ENNReal.coe_ne_top] at h1
      exact h1
    refine (eLpNorm_mono_measure _ hge).trans ((eLpNorm_smul_measure_le hp k _ _).trans ?_)
    rw [heq, hmax]
    exact mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hsm.nullMeasurableSet, ← heq]
    refine (eLpNorm_mono_measure _ hle).trans ((eLpNorm_smul_measure_le hp k _ _).trans_eq ?_)
    rw [hmax]

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- A point of an open set has a closed disc around its image in the chart, over that set. -/
private theorem exists_closedBall_chartAt {W : Set X} (hW : IsOpen W) {x : X} (hx : x ∈ W) :
    ∃ r > (0 : ℝ), closedBall (chartAt ℂ x x) r
      ⊆ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' W := by
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have h : e x ∈ e.target ∩ e.symm ⁻¹' W :=
    ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  exact nhds_basis_closedBall.mem_iff.1 ((e.isOpen_inter_preimage_symm hW).mem_nhds h)

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The function `f e^{-w}`, extended by zero off `V`, is measurable. -/
private theorem measurable_indicator_mul_exp {V : Set X} (hV : IsOpen V)
    {w : X → ℝ} (hw : ContinuousOn w V) {f : X → ℂ} (hf : MeasOn V f) :
    Measurable (V.indicator fun x ↦ f x * (Real.exp (-w x) : ℝ)) := by
  have h : MeasOn V fun x ↦ ((Real.exp (-w x) : ℝ) : ℂ) :=
    measOn_of_continuousOn hV (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hw.neg))
  have e : (V.indicator fun x ↦ f x * (Real.exp (-w x) : ℝ))
      = fun x ↦ V.indicator f x * V.indicator (fun x ↦ ((Real.exp (-w x) : ℝ) : ℂ)) x := by
    funext x
    by_cases hx : x ∈ V <;> simp [hx]
  rw [e]
  exact Measurable.mul hf h

omit [ChartedSpace ℂ X] [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- On a compact set of `V` the weight is bounded. -/
private theorem exists_exp_abs_le {V K : Set X} {w : X → ℝ} (hw : ContinuousOn w V)
    (hKV : K ⊆ V) (hK : IsCompact K) :
    ∃ E : ℝ, 0 < E ∧ ∀ x ∈ K, Real.exp (w x) ≤ E ∧ Real.exp (-w x) ≤ E := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hw.mono hKV)
  refine ⟨Real.exp M, Real.exp_pos _, fun x hx ↦ ?_⟩
  have h := abs_le.1 (Real.norm_eq_abs (w x) ▸ hM x hx)
  exact ⟨Real.exp_le_exp.2 h.2, Real.exp_le_exp.2 (by linarith [h.1])⟩

/-- The modulus of `f` is controlled by the modulus of `f e^{-w}`. -/
private theorem norm_le_mul_norm_mul_exp {a E : ℝ} (ha : Real.exp a ≤ E) (z : ℂ) :
    ‖z‖ ≤ E * ‖z * (Real.exp (-a) : ℝ)‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc ‖z‖ = Real.exp a * (‖z‖ * Real.exp (-a)) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ E * (‖z‖ * Real.exp (-a)) := by gcongr

/-! ### The norm on a surface -/

/-- M10, D6(a): the `L^p` norm with a continuous weight, for a measure comparable to Lebesgue
measure in the charts, is a weighted norm. -/
theorem isWeightedNorm_lpNorm {V : Set X} (hV : IsOpen V) {w : X → ℝ} (hw : ContinuousOn w V)
    {σ : Measure X} (hσ : IsLocallyLebesgue V σ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsWeightedNorm V (lpNorm V w σ p) := by
  have hg : ∀ f : X → ℂ, MeasOn V f →
      AEStronglyMeasurable (V.indicator fun x ↦ f x * (Real.exp (-w x) : ℝ)) σ := fun f hf ↦
    (measurable_indicator_mul_exp hV hw hf).aestronglyMeasurable
  refine
    { mono := fun f g hf h ↦ eLpNorm_mono (hg f hf) fun x ↦ ?_
      smul_le := fun c f _ ↦ ?_
      add_le := fun f g _ _ ↦ ?_
      fatou := fun F f hF hf h ↦
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hg _ (hF n)) _ (hg f hf)
          (Eventually.of_forall fun x ↦ ?_)
      finite_of_isCompact := fun K hKV hK ↦ ?_
      exists_le := fun W hWV hW K hKW hK ↦ ?_ }
  · by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)
    · simp [hx]
  · have e : (V.indicator fun x ↦ (c • f) x * (Real.exp (-w x) : ℝ))
        = c • V.indicator fun x ↦ f x * (Real.exp (-w x) : ℝ) := by
      rw [← indicator_complex_smul]
      congr 1
      funext x
      simp [mul_assoc]
    change eLpNorm _ p σ ≤ _
    rw [e]
    exact eLpNorm_const_smul_le
  · have e : (V.indicator fun x ↦ (f + g) x * (Real.exp (-w x) : ℝ))
        = (V.indicator fun x ↦ f x * (Real.exp (-w x) : ℝ))
          + V.indicator fun x ↦ g x * (Real.exp (-w x) : ℝ) := by
      rw [← indicator_add']
      congr 1
      funext x
      simp [add_mul]
    change eLpNorm _ p σ ≤ _
    rw [e]
    exact eLpNorm_add_le hp
  · by_cases hx : x ∈ V
    · simp only [indicator_of_mem hx]
      exact (h x hx).mul_const _
    · simp only [indicator_of_notMem hx]
      exact tendsto_const_nhds
  · have hσK : σ K < ⊤ := by
      refine hK.measure_lt_top_of_nhdsWithin fun x hx ↦ ?_
      obtain ⟨r, hr, hsub⟩ := exists_closedBall_chartAt hV (hKV hx)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds ?_, (hσ.exists_eLpNorm_le (chart_mem_atlas ℂ x) hsub
        (isCompact_closedBall _ _)).1⟩
      exact inter_mem (chart_source_mem_nhds ℂ x) (((chartAt ℂ x).continuousAt
        (mem_chart_source ℂ x)).preimage_mem_nhds (closedBall_mem_nhds _ hr))
    obtain ⟨E, -, hEb⟩ := exists_exp_abs_le hw hKV hK
    have hb : ∀ x, ‖V.indicator (fun x ↦ K.indicator (1 : X → ℂ) x * (Real.exp (-w x) : ℝ)) x‖
        ≤ K.indicator (fun _ ↦ E) x := by
      intro x
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem (hKV hxK), indicator_of_mem hxK, indicator_of_mem hxK, Pi.one_apply,
          one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (hEb x hxK).2
      · by_cases hx : x ∈ V <;> simp [hx, hxK]
    have hKm : MeasOn V (K.indicator 1) := by
      unfold MeasOn
      rw [indicator_indicator, inter_eq_right.2 hKV]
      exact (measurable_const (a := (1 : ℂ))).indicator hK.measurableSet
    refine (eLpNorm_mono_real (hg _ hKm) hb).trans_lt
      ((eLpNorm_indicator_const_le E p hK.measurableSet.nullMeasurableSet).trans_lt
        (ENNReal.mul_lt_top eNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hσK.ne)))
  · have key : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, ∀ f : X → ℂ,
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f W → ∀ y ∈ U,
          ‖f y‖ₑ ≤ C * lpNorm V w σ p (W.indicator f) := by
      intro x hx
      obtain ⟨R, hR, hsub⟩ := exists_closedBall_chartAt hW (hKW hx)
      set e := chartAt ℂ x
      set L := closedBall (e x) R
      set r := R / 2 with hr
      have hr0 : 0 < r := half_pos hR
      obtain ⟨-, k, hk⟩ := hσ.exists_eLpNorm_le (chart_mem_atlas ℂ x)
        (hsub.trans (inter_subset_inter_right _ (preimage_mono hWV))) (isCompact_closedBall _ _)
      obtain ⟨E, -, hEb⟩ := exists_exp_abs_le hw (K := e.symm '' L)
        (image_subset_iff.2 fun z hz ↦ hWV (hsub hz).2)
        ((isCompact_closedBall _ _).image_of_continuousOn
          (e.continuousOn_symm.mono fun z hz ↦ (hsub hz).1))
      set v : ℝ≥0∞ := volume (ball (0 : ℂ) r) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) with hv
      set c₁ : ℝ≥0∞ := ENNReal.ofReal (max 1 (Real.pi * r ^ 2)⁻¹)
      have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
        rw [ENNReal.toReal_one, div_one, sub_nonneg, one_div]
        rcases eq_or_ne p ∞ with h | h
        · simp [h]
        refine inv_le_one_of_one_le₀ ?_
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono h hp
      have hvt : v ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hexp measure_ball_lt_top.ne).ne
      set C : ℝ≥0∞ := c₁ * v * ENNReal.ofReal E * k with hC
      have hCt : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top hvt) ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
      refine ⟨e.source ∩ e ⁻¹' ball (e x) r, inter_mem (chart_source_mem_nhds ℂ x)
        ((e.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds (ball_mem_nhds _ hr0)),
        C.toNNReal, fun f hf y hy ↦ ?_⟩
      rw [ENNReal.coe_toNNReal hCt]
      have hball : ball (e y) r ⊆ L := fun z hz ↦ by
        have h1 := mem_ball.1 hz
        have h2 := mem_ball.1 hy.2
        exact mem_closedBall.2 ((dist_triangle z (e y) (e x)).trans (by linarith))
      set F := f ∘ e.symm with hF
      have hFd : DifferentiableOn ℂ F (ball (e y) r) := fun z hz ↦
        (differentiableAt_comp_symm (IsManifold.chart_mem_maximalAtlas x) hW hf
          (hsub (hball hz)).1 (hsub (hball hz)).2).differentiableWithinAt
      have h1 := enorm_le_max_mul_eLpNorm_ball (q := 1) le_rfl ENNReal.one_ne_top hr0 hFd
      have hFm : AEStronglyMeasurable F (volume.restrict (ball (e y) r)) :=
        hFd.continuousOn.aestronglyMeasurable measurableSet_ball
      have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hFm
      have hvol : volume (ball (e y) r) = volume (ball (0 : ℂ) r) := by
        rw [Complex.volume_ball, Complex.volume_ball]
      rw [Measure.restrict_apply_univ, hvol, ← hv] at h2
      set G := V.indicator fun x ↦ W.indicator f x * (Real.exp (-w x) : ℝ) with hG
      have hGm : Measurable G := by
        refine measurable_indicator_mul_exp hV hw ?_
        unfold MeasOn
        rw [indicator_indicator, inter_eq_right.2 hWV]
        exact measOn_of_holo hW hf
      have h3 : eLpNorm F p (volume.restrict (ball (e y) r))
          ≤ ENNReal.ofReal E * (k * eLpNorm G p σ) := by
        refine (eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)).trans ?_
        have hFL : AEStronglyMeasurable F (volume.restrict L) :=
          (show ContinuousOn F L from hf.continuousOn.comp
            (e.continuousOn_symm.mono fun z hz ↦ (hsub hz).1)
            fun z hz ↦ (hsub hz).2).aestronglyMeasurable measurableSet_closedBall
        refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := G ∘ e.symm) (c := E) hFL ?_ p).trans
          (mul_le_mul_right (hk p hp G hGm).1 _)
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
        have hzW : e.symm z ∈ W := (hsub hz).2
        rw [Function.comp_apply, hG, indicator_of_mem (hWV hzW), indicator_of_mem hzW]
        exact norm_le_mul_norm_mul_exp (hEb _ (mem_image_of_mem _ hz)).1 _
      have hFy : F (e y) = f y := by rw [hF, Function.comp_apply, e.left_inv hy.1]
      rw [hFy] at h1
      refine h1.trans ((mul_le_mul_right (h2.trans (mul_le_mul_left h3 _)) _).trans_eq ?_)
      change c₁ * (ENNReal.ofReal E * (k * eLpNorm G p σ) * v) = C * eLpNorm G p σ
      rw [hC]
      ring
    choose! U hU C hC using key
    obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U hU
    refine ⟨∑ x ∈ t, C x, fun f hf y hy ↦ ?_⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    refine (hC x (htK x hx) f hf y hyx).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _)
    exact Finset.single_le_sum (f := C) (fun _ _ ↦ zero_le) hx

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- If `σ` is carried by `V`, the restriction to `V` in `lpNorm` may be dropped. -/
theorem lpNorm_eq {V : Set X} (hV : MeasurableSet V) {w : X → ℝ} {σ : Measure X} (hσ : σ Vᶜ = 0)
    (p : ℝ≥0∞) (f : X → ℂ) :
    lpNorm V w σ p f = eLpNorm (fun x ↦ f x * ((Real.exp (-w x) : ℝ) : ℂ)) p σ := by
  refine eLpNorm_congr_ae ?_
  have h : ∀ᵐ x ∂σ, x ∈ V := by
    filter_upwards [compl_mem_ae_iff.2 hσ] with x hx using by simpa using hx
  filter_upwards [h] with x hx
  rw [indicator_of_mem hx]

/-- The measure `dm1` of the disc is comparable to Lebesgue measure on compact sets. -/
theorem isLocallyLebesgue_dm1 : IsLocallyLebesgue Disc.𝔻 Disc.dm1 := by
  intro e he L hL hLc
  obtain rfl : e = OpenPartialHomeomorph.refl ℂ := by simpa using he
  have hL1 : L ⊆ Disc.𝔻 := fun z hz ↦ (hL hz).2
  have hm : ((Disc.dm1.restrict (OpenPartialHomeomorph.refl ℂ).source).map
      (OpenPartialHomeomorph.refl ℂ)).restrict L
      = (volume.restrict L).withDensity fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2)) := by
    have e1 : (Disc.dm1.restrict (OpenPartialHomeomorph.refl ℂ).source).map
        (OpenPartialHomeomorph.refl ℂ) = Disc.dm1 := by simp
    rw [e1, Disc.dm1, restrict_withDensity hLc.measurableSet,
      Measure.restrict_restrict_of_subset hL1]
  obtain ⟨M, hM⟩ := hLc.exists_bound_of_continuousOn
    (f := fun z : ℂ ↦ 1 / (1 - ‖z‖ ^ 2)) fun z hz ↦ by
      have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hL1 hz)
      have h0 : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      exact (continuousAt_const.div (continuousAt_const.sub (continuous_norm.continuousAt.pow 2))
        h0.ne').continuousWithinAt
  set k : ℝ≥0 := max 1 M.toNNReal
  have hk1 : 1 ≤ k := le_max_left _ _
  have hlo : volume.restrict L
      ≤ (volume.restrict L).withDensity fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2)) := by
    conv_lhs => rw [← withDensity_one (μ := volume.restrict L)]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hLc.measurableSet] with z hz
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hL1 hz)
    have h0 : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [Pi.one_apply, ENNReal.one_le_ofReal, le_div_iff₀ h0]
    nlinarith [sq_nonneg ‖z‖]
  refine ⟨k, hk1, ?_, ?_⟩
  · rw [hm]
    refine le_trans (Measure.le_iff'.2 fun t ↦ ?_) hlo
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    refine mul_le_of_le_one_left' (ENNReal.coe_le_one_iff.2 ?_)
    exact inv_le_one_of_one_le₀ hk1
  · rw [hm, ENNReal.smul_def, ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hLc.measurableSet] with z hz
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.coe_toReal]
    exact ((Real.le_norm_self _).trans (hM z hz)).trans
      ((Real.le_coe_toNNReal M).trans (NNReal.coe_le_coe.2 (le_max_right _ _)))

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The weighted `L^p` norm for a measure with atoms at the points of a countable set is a norm of
data. -/
theorem isDataNorm_eLpNorm [MeasurableSingletonClass X] {Λ : Set X} (hΛ : Λ.Countable)
    {m : Measure X} (hm : m Λᶜ = 0) (h0 : ∀ l ∈ Λ, m {l} ≠ 0 ∧ m {l} ≠ ⊤) (w : X → ℝ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    IsDataNorm Λ fun v ↦ eLpNorm (fun x ↦ v x * ((Real.exp (-w x) : ℝ) : ℂ)) p m := by
  have hm' : ∀ v : X → ℂ,
      AEStronglyMeasurable (fun x ↦ v x * ((Real.exp (-w x) : ℝ) : ℂ)) m := fun v ↦
    aestronglyMeasurable_of_countable hΛ hm _
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine
    { mono := fun f g _ h ↦ eLpNorm_mono_ae (hm' f) ?_
      smul_le := fun c f _ ↦ ?_
      add_le := fun f g _ _ ↦ ?_
      fatou := fun F f _ _ h ↦ Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hm' _) _ (hm' f) ?_
      finite_single := fun l hl ↦ ?_
      exists_le := fun l hl ↦ ?_ }
  · have hae : ∀ᵐ x ∂m, x ∈ Λ := by
      filter_upwards [compl_mem_ae_iff.2 hm] with x hx using by simpa using hx
    filter_upwards [hae] with x hx
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)
  · have e : (fun x ↦ (c • f) x * ((Real.exp (-w x) : ℝ) : ℂ))
        = c • fun x ↦ f x * ((Real.exp (-w x) : ℝ) : ℂ) := by
      funext x
      simp [mul_assoc]
    rw [e]
    exact eLpNorm_const_smul_le
  · have e : (fun x ↦ (f + g) x * ((Real.exp (-w x) : ℝ) : ℂ))
        = (fun x ↦ f x * ((Real.exp (-w x) : ℝ) : ℂ))
          + fun x ↦ g x * ((Real.exp (-w x) : ℝ) : ℂ) := by
      funext x
      simp [add_mul]
    rw [e]
    exact eLpNorm_add_le hp
  · have hae : ∀ᵐ x ∂m, x ∈ Λ := by
      filter_upwards [compl_mem_ae_iff.2 hm] with x hx using by simpa using hx
    filter_upwards [hae] with x hx
    exact (h x hx).mul_const _
  · have e : (fun x ↦ indicator {l} 1 x * ((Real.exp (-w x) : ℝ) : ℂ))
        = indicator {l} fun _ ↦ ((Real.exp (-w l) : ℝ) : ℂ) := by
      funext x
      by_cases hx : x = l
      · simp [hx]
      · rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa using hx),
          zero_mul]
    rw [e]
    exact (eLpNorm_indicator_const_le _ p
      (measurableSet_singleton l).nullMeasurableSet).trans_lt (ENNReal.mul_lt_top eNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (h0 l hl).2))
  · set a : ℝ≥0∞ := m {l} ^ (1 / p.toReal) with ha
    set b : ℝ≥0∞ := ‖((Real.exp (-w l) : ℝ) : ℂ)‖ₑ with hb
    have ha0 : a ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 (h0 l hl).1) (h0 l hl).2).ne'
    have hat : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (h0 l hl).2
    have hb0 : b ≠ 0 := by
      simp [hb, eNorm_eq_zero]
    have hbt : b ≠ ⊤ := eNorm_ne_top
    have hC : (b * a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (mul_ne_zero hb0 ha0)
    refine ⟨(b * a)⁻¹.toNNReal, fun v ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hC]
    have h1 : ‖v l‖ₑ * (b * a)
        ≤ eLpNorm (fun x ↦ v x * ((Real.exp (-w x) : ℝ) : ℂ)) p m := by
      refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := {l})))
      have e : (fun x ↦ v x * ((Real.exp (-w x) : ℝ) : ℂ)) =ᵐ[m.restrict {l}]
          fun _ ↦ v l * ((Real.exp (-w l) : ℝ) : ℂ) := by
        filter_upwards [ae_restrict_mem (measurableSet_singleton l)] with x hx
        rw [mem_singleton_iff.1 hx]
      rw [eLpNorm_congr_ae e, eLpNorm_const _ hp0 (by
          rw [Ne, Measure.restrict_eq_zero]
          exact (h0 l hl).1), Measure.restrict_apply_univ, eNorm_mul, ← hb, ← ha, mul_assoc]
    calc ‖v l‖ₑ = (b * a)⁻¹ * (‖v l‖ₑ * (b * a)) := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel (mul_ne_zero hb0 ha0)
            (ENNReal.mul_ne_top hbt hat), mul_one]
      _ ≤ _ := mul_le_mul_right h1 _

/-! ### Local solutions of `∂̄` -/

/-- A solution of `∂̄u = g` on the disc of radius `3/4`, for `g` smooth near the closed unit disc,
bounded in `L^p` by the `L^p` norm of `g`: the Cauchy transform of `g` times a cut-off. -/
private theorem exists_cauchy_solution : ∃ A : ℝ≥0, ∀ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U →
    closedBall (0 : ℂ) 1 ⊆ U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
    ∃ u : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) u ∧ (∀ z ∈ ball (0 : ℂ) (3 / 4), dbar u z = g z) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm u p (volume.restrict (ball 0 (3 / 4)))
        ≤ A * eLpNorm g p (volume.restrict (closedBall 0 1)) := by
  set κ := TauCeti.truncatedCauchyKernel 2 with hκ
  set M : ℝ≥0∞ := ∫⁻ z, ‖κ z‖ₑ with hM
  have hMt : M ≠ ⊤ := (TauCeti.integrable_truncatedCauchyKernel 2).hasFiniteIntegral.ne
  have hκm : Measurable κ := TauCeti.measurable_truncatedCauchyKernel 2
  set c : ℝ≥0 := (Real.pi⁻¹).toNNReal
  refine ⟨c * M.toNNReal, fun g U hU h1U hg ↦ ?_⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  set G : ℂ → ℂ := fun z ↦ (χ z : ℂ) * g z with hG
  have hχ0 : ∀ z : ℂ, z ∉ closedBall (0 : ℂ) (7 / 8) → χ z = 0 := fun z hz ↦
    χ.zero_of_le_dist (by
      rw [mem_closedBall, not_le] at hz
      exact hz.le)
  have h78 : closedBall (0 : ℂ) (7 / 8) ⊆ closedBall 0 1 := closedBall_subset_closedBall (by norm_num)
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z χ.contDiffAt).mul
        (hg.contDiffAt (hU.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have : z ∉ closedBall (0 : ℂ) (7 / 8) := fun h ↦ hz (h1U (h78 h))
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds this] with y hy
      simp [hG, hχ0 y hy]
  have hsupp : support G ⊆ closedBall (0 : ℂ) 1 := fun z hz ↦ by
    by_contra h
    exact hz (by simp [hG, hχ0 z fun h' ↦ h (h78 h')])
  have hGc : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp
  have hus : ContDiff ℝ (⊤ : ℕ∞) (TauCeti.cauchyTransform G) := hGc.contDiff_cauchyTransform hGs
  refine ⟨TauCeti.cauchyTransform G, hus, fun z hz ↦ ?_, fun p hp ↦ ?_⟩
  · rw [dbar_cauchyTransform (hGs.of_le (by exact_mod_cast le_top)) hGc]
    have h1 : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [hG, h1]
  set T : ℂ → ℝ≥0∞ := fun z ↦ ∫⁻ y, ‖κ (z - y)‖ₑ * ‖G y‖ₑ with hT
  have hpt : ∀ z ∈ ball (0 : ℂ) (3 / 4), ‖TauCeti.cauchyTransform G z‖ₑ ≤ c * ‖T z‖ₑ := by
    intro z hz
    rw [TauCeti.cauchyTransform_apply, eNorm_smul, eNorm_eq_self]
    have hc : ‖(Real.pi : ℂ)⁻¹‖ₑ = c := by
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rfl
    rw [hc]
    refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun y ↦ ?_)) _
    rw [eNorm_smul]
    by_cases hy : G y = 0
    · simp [hy]
    have hzy : z - y ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff]
      have h1 := mem_closedBall_zero_iff.1 (hsupp hy)
      have h2 := mem_ball_zero_iff.1 hz
      exact (norm_sub_le _ _).trans (by linarith)
    rw [hκ, TauCeti.truncatedCauchyKernel_def, indicator_of_mem hzy]
  have hum : AEStronglyMeasurable (TauCeti.cauchyTransform G)
      (volume.restrict (ball (0 : ℂ) (3 / 4))) := hus.continuous.aestronglyMeasurable
  have hschur : eLpNorm T p volume ≤ M * eLpNorm (fun y ↦ ‖G y‖ₑ) p volume := by
    refine OC.schur_test_le_max (ν := volume) (k := fun x y ↦ ‖κ (x - y)‖ₑ)
      ((hκm.comp (measurable_fst.sub measurable_snd)).enorm)
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun y ↦ ?_)
      hGs.continuous.enorm.aemeasurable hp
    · exact (lintegral_sub_left_eq_self (fun z ↦ ‖κ z‖ₑ) x).le
    · exact (lintegral_sub_right_eq_self (fun z ↦ ‖κ z‖ₑ) y).le
  have hGle : eLpNorm G p volume ≤ eLpNorm g p (volume.restrict (closedBall 0 1)) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
    refine eLpNorm_mono hGs.continuous.aestronglyMeasurable fun z ↦ ?_
    rw [hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := T) (c := c) hum
    ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hpt)) p).trans ?_
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc, ENNReal.coe_toNNReal hMt]
  refine mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (hschur.trans (mul_le_mul_right ?_ _))) _
  rwa [eLpNorm_eNorm hGs.continuous.aestronglyMeasurable]

/-- Local solutions of `∂̄w = η` on a disc of a chart, bounded in the `L^p` norm by the norm of the
form. -/
private theorem exists_chart_solution {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    (hc : IsCompact (closure V)) {w : X → ℝ} (hw : ContinuousOn w V)
    {σ : Measure X} (hσ : IsLocallyLebesgue V σ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall a r ⊆ e.target ∩ e.symm ⁻¹' V) :
    ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn V → lpNorm V w σ p (η.lengthC V) < ⊤ →
      ∃ v : X → ℂ, IsSmoothOn (e.source ∩ e ⁻¹' ball a (3 / 4 * r)) v ∧
        IsDbarSol (e.source ∩ e ⁻¹' ball a (3 / 4 * r)) v η ∧
        lpNorm V w σ p ((e.source ∩ e ⁻¹' ball a (3 / 4 * r)).indicator v)
          ≤ C * lpNorm V w σ p (η.lengthC V) := by
  set W := e.source ∩ e ⁻¹' ball a (3 / 4 * r) with hW
  have hWo : IsOpen W := e.isOpen_inter_preimage isOpen_ball
  have h34 : closedBall a (3 / 4 * r) ⊆ closedBall a r := closedBall_subset_closedBall (by linarith)
  have hWV : W ⊆ V := fun x hx ↦ by
    have h := (hsub (h34 (ball_subset_closedBall hx.2))).2
    rwa [mem_preimage, e.left_inv hx.1] at h
  have heM : e ∈ charts X := IsManifold.subset_maximalAtlas he
  set L' := e.symm '' closedBall a r with hL'
  have hL'c : IsCompact L' := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono fun z hz ↦ (hsub hz).1)
  have hL'V : L' ⊆ V ∩ e.source := image_subset_iff.2 fun z hz ↦
    ⟨(hsub hz).2, e.map_target (hsub hz).1⟩
  obtain ⟨d, -, D, hD, hdens⟩ := exists_hypDensity_bounds hV hf heM hL'c hL'V
  obtain ⟨E, hE, hEb⟩ := exists_exp_abs_le hw (hL'V.trans inter_subset_left) hL'c
  obtain ⟨-, k, hk⟩ := hσ.exists_eLpNorm_le he hsub (isCompact_closedBall _ _)
  obtain ⟨-, k₂, hk₂⟩ := hσ.exists_eLpNorm_le he (h34.trans hsub) (isCompact_closedBall _ _)
  obtain ⟨A, hA⟩ := exists_cauchy_solution
  obtain ⟨Ca, hCa⟩ := exists_eLpNorm_comp_affine_le a hr
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set b : ℂ := -a / r with hb
  obtain ⟨Cb, hCb⟩ := exists_eLpNorm_comp_affine_le b (inv_pos.2 hr)
  have hBz : ∀ z : ℂ, b + ((r⁻¹ : ℝ) : ℂ) * z = (z - a) / r := fun z ↦ by
    rw [hb, Complex.ofReal_inv]
    ring
  refine ⟨(E.toNNReal * Cb * A * (r * D * E).toNNReal * Ca * k) * k₂, fun η hη hfin ↦ ?_⟩
  set N := lpNorm V w σ p (η.lengthC V) with hN
  -- the coefficient of `η` in the rescaled chart
  set g : ℂ → ℂ := fun ζ ↦ (r : ℂ) * η.coeff e (e.symm (a + r * ζ)) with hg
  set U := (fun ζ : ℂ ↦ a + r * ζ) ⁻¹' (e.target ∩ e.symm ⁻¹' V) with hU
  have hUo : IsOpen U := (e.isOpen_inter_preimage_symm hV).preimage (by fun_prop)
  have hAff : ∀ ζ ∈ closedBall (0 : ℂ) 1, a + r * ζ ∈ closedBall a r := fun ζ hζ ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hζ)
  have h1U : closedBall (0 : ℂ) 1 ⊆ U := fun ζ hζ ↦ hsub (hAff ζ hζ)
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g U := by
    have haff : ContDiff ℝ (⊤ : ℕ∞) fun ζ : ℂ ↦ a + r * ζ :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    exact contDiffOn_const.mul ((hη e heM).comp haff.contDiffOn fun ζ hζ ↦ hζ)
  obtain ⟨u, hus, hud, hub⟩ := hA g U hUo h1U hgs
  set v : X → ℂ := fun y ↦ u ((e y - a) / r) with hv
  have hζ : ∀ y ∈ W, (e y - a) / r ∈ ball (0 : ℂ) (3 / 4) := fun y hy ↦ by
    have h := mem_ball.1 hy.2
    rw [dist_eq_norm] at h
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr]
    exact h
  have hvs : IsSmoothOn W v := by
    have hzd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ (e y - a) / r) W := by
      have h1 : Differentiable ℂ fun z : ℂ ↦ (z - a) / r := by fun_prop
      exact h1.differentiableOn.mdifferentiableOn.comp
        (((contMDiffOn_of_mem_maximalAtlas heM).mdifferentiableOn one_ne_zero).mono
          inter_subset_left) (mapsTo_univ _ _) |>.congr fun _ _ ↦ rfl
    exact hus.contMDiff.comp_contMDiffOn (hzd.isSmoothOn hWo)
  -- the equation in the chart `e`
  have hchart : ∀ y ∈ W, (Form01.dbar v).coeff e y = η.coeff e y := by
    intro y hy
    set h : ℂ → ℂ := fun z ↦ (z - a) / r with hh
    have hhd : HasDerivAt h (1 / r) (e y) := ((hasDerivAt_id (e y)).sub_const a).div_const _
    have hev : v ∘ e.symm =ᶠ[𝓝 (e y)] u ∘ h := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hy.1)] with z hz
      simp only [hv, hh, Function.comp_apply, e.right_inv hz]
    change dbar (v ∘ e.symm) (e y) = _
    rw [dbar_congr hev, dbar_comp_of_differentiableAt (hus.differentiable (by simp) _)
      hhd.differentiableAt, hhd.deriv, hud _ (hζ y hy)]
    have h1 : a + r * ((e y - a) / r) = e y := by
      rw [mul_div_cancel₀ _ hr', add_sub_cancel]
    rw [hg, map_div₀, map_one, Complex.conj_ofReal]
    simp only [hh, h1, e.left_inv hy.1]
    field_simp
  have hsol : IsDbarSol W v η := by
    intro e' he' x hx
    have h := IsSmoothOn.isDbarSol hWo hvs e' he' x hx
    refine ⟨h.1, h.2.trans ?_⟩
    have h1 := (Form01.dbar v).change e heM e' he' x hx.2.1 hx.1
    have h2 := η.change e heM e' he' x hx.2.1 hx.1
    rw [hchart x hx.2, h2] at h1
    exact (mul_right_cancel₀ (star_ne_zero.2 (deriv_transition_ne_zero heM he' hx.2.1 hx.1))
      h1).symm
  refine ⟨v, hvs, hsol, ?_⟩
  -- the norm of the data in the rescaled chart
  set H₀ := V.indicator fun x ↦ η.lengthC V x * (Real.exp (-w x) : ℝ) with hH₀
  have hH₀m : Measurable H₀ := measurable_indicator_mul_exp hV hw (measOn_lengthC hV hc hη)
  have hgle : eLpNorm g p (volume.restrict (closedBall 0 1))
      ≤ (r * D * E).toNNReal * (Ca * (k * N)) := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (closedBall (0 : ℂ) 1)) :=
      (hgs.continuousOn.mono h1U).aestronglyMeasurable measurableSet_closedBall
    have hpre : closedBall (0 : ℂ) 1 ⊆ (fun ζ : ℂ ↦ a + r * ζ) ⁻¹' closedBall a r := hAff
    have h1 : eLpNorm g p (volume.restrict (closedBall 0 1))
        ≤ (r * D * E).toNNReal * eLpNorm (fun ζ ↦ (H₀ ∘ e.symm) (a + r * ζ)) p
          (volume.restrict (closedBall 0 1)) := by
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hmeas ?_ p).trans_eq
        (by rw [ENNReal.smul_def, smul_eq_mul])
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ1
      set x := e.symm (a + r * ζ) with hx
      have hxL : x ∈ L' := mem_image_of_mem _ (hAff ζ hζ1)
      have hxV := (hL'V hxL).1
      have hco : ‖η.coeff e x‖ ≤ D * ‖η.lengthC V x‖ := by
        have hxe := (hL'V hxL).2
        have h0 : hypDensity V e x ≠ 0 := fun h ↦ by
          have := (hdens x hxL).1
          rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
          linarith
        have ht : hypDensity V e x ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdens x hxL).2
        have hmul : ENNReal.ofReal ‖η.coeff e x‖ = η.length V x * hypDensity V e x := by
          rw [Form01.length_eq heM hxe, ENNReal.div_mul_cancel h0 ht]
        have h2 := congrArg ENNReal.toReal hmul
        rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul] at h2
        rw [h2, Form01.lengthC, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          mul_comm (D : ℝ)]
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hD.le (hdens x hxL).2)
          ENNReal.toReal_nonneg
      have hH : ‖η.lengthC V x‖ ≤ E * ‖H₀ x‖ := by
        rw [hH₀, indicator_of_mem hxV]
        exact norm_le_mul_norm_mul_exp (hEb x hxL).1 _
      rw [Function.comp_apply, ← hx, hg]
      change ‖(r : ℂ) * η.coeff e x‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Real.coe_toNNReal _ (by positivity), mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hco.trans (mul_le_mul_of_nonneg_left hH hD.le)) hr.le
    refine h1.trans (mul_le_mul_right ?_ _)
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hpre le_rfl)).trans
      ((hCa p hp _ _).trans (mul_le_mul_right ((hk p hp H₀ hH₀m).1.trans
        (mul_le_mul_right (le_of_eq ?_) _)) _))
    rfl
  -- the norm of the solution
  set H := V.indicator fun x ↦ W.indicator v x * (Real.exp (-w x) : ℝ) with hH
  have hHm : Measurable H := by
    refine measurable_indicator_mul_exp hV hw ?_
    unfold MeasOn
    rw [indicator_indicator, inter_eq_right.2 hWV]
    exact measOn_of_continuousOn hWo hvs.continuousOn
  set L₂ := closedBall a (3 / 4 * r) with hL₂
  have hH2 : (e.source ∩ e ⁻¹' L₂).indicator H = H := by
    refine indicator_eq_self.2 fun x hx ↦ ?_
    by_contra hne
    refine hx ?_
    have : x ∉ W := fun h ↦ hne ⟨h.1, ball_subset_closedBall h.2⟩
    simp [hH, this]
  have h3 := (hk₂ p hp H hHm).2
  rw [hH2] at h3
  have h4 : eLpNorm (H ∘ e.symm) p (volume.restrict L₂)
      ≤ E.toNNReal * (Cb * eLpNorm u p (volume.restrict (ball 0 (3 / 4)))) := by
    set F : ℂ → ℂ := (ball a (3 / 4 * r)).indicator fun z ↦ u ((z - a) / r) with hF
    have h5 : eLpNorm (H ∘ e.symm) p (volume.restrict L₂)
        ≤ E.toNNReal * eLpNorm F p (volume.restrict L₂) := by
      have hm : AEStronglyMeasurable (H ∘ e.symm) (volume.restrict L₂) :=
        (hHm.comp_aemeasurable ((e.continuousOn_symm.mono fun z hz ↦
          (hsub (h34 hz)).1).aemeasurable measurableSet_closedBall)).aestronglyMeasurable
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := F) (c := E.toNNReal) hm ?_
        p).trans_eq (by rw [ENNReal.smul_def, smul_eq_mul])
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      have hzt := (hsub (h34 hz))
      have hxV : e.symm z ∈ V := hzt.2
      rw [Function.comp_apply, hH, indicator_of_mem hxV, Real.coe_toNNReal _ hE.le]
      by_cases hzb : z ∈ ball a (3 / 4 * r)
      · have hxW : e.symm z ∈ W := ⟨e.map_target hzt.1, by rwa [mem_preimage, e.right_inv hzt.1]⟩
        rw [indicator_of_mem hxW, hF, indicator_of_mem hzb, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
        have hxL : e.symm z ∈ L' := mem_image_of_mem _ (h34 hz)
        rw [hv]
        simp only [e.right_inv hzt.1]
        exact mul_le_mul_of_nonneg_right (hEb _ hxL).2 (norm_nonneg _)
      · have hxW : e.symm z ∉ W := fun h ↦ hzb (by
          have := h.2
          rwa [mem_preimage, e.right_inv hzt.1] at this)
        rw [indicator_of_notMem hxW, zero_mul, norm_zero]
        positivity
    refine h5.trans (mul_le_mul_right ?_ _)
    have h6 : eLpNorm F p (volume.restrict L₂) ≤ eLpNorm (fun z ↦ u ((z - a) / r)) p
        (volume.restrict (ball a (3 / 4 * r))) := by
      rw [hF, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
        Measure.restrict_restrict measurableSet_ball]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
    have hpre : (fun z : ℂ ↦ b + ((r⁻¹ : ℝ) : ℂ) * z) ⁻¹' ball 0 (3 / 4)
        = ball a (3 / 4 * r) := by
      ext z
      rw [mem_preimage, hBz, mem_ball_zero_iff, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr.le, div_lt_iff₀ hr, mem_ball, dist_eq_norm]
    have h7 := hCb p hp (ball 0 (3 / 4)) u
    rw [hpre] at h7
    simp only [hBz] at h7
    exact h6.trans h7
  have e1 : lpNorm V w σ p (W.indicator v) = eLpNorm H p σ := rfl
  rw [e1]
  refine h3.trans ?_
  have h8 := h4.trans (mul_le_mul_right (mul_le_mul_right ((hub p hp).trans
    (mul_le_mul_right hgle _)) _) _)
  refine (mul_le_mul_right h8 _).trans_eq ?_
  push_cast
  ring

/-- Where the length of a form vanishes, so do its coefficients. -/
private theorem coeff_eq_zero_of_length {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    {η : Form01 X} {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {x : X} (hxV : x ∈ V)
    (hxe : x ∈ e.source) (h : η.length V x = 0) : η.coeff e x = 0 := by
  obtain ⟨d, -, D, -, hdens⟩ := exists_hypDensity_bounds hV hf he (isCompact_singleton (x := x))
    (singleton_subset_iff.2 ⟨hxV, hxe⟩)
  have ht : hypDensity V e x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdens x rfl).2
  rw [Form01.length_eq he hxe, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · rwa [ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h
  · exact (ht h).elim

/-- M10, D6(b): for the `L^p` norm, data with compact support are reduced to bounded data. -/
theorem coreReduction_lpNorm {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    (hc : IsCompact (closure V)) {w : X → ℝ} (hw : ContinuousOn w V)
    {σ : Measure X} (hσ : IsLocallyLebesgue V σ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    CoreReduction V (lpNorm V w σ p) := by
  intro K hKV hK
  -- a finite cover of `K` by discs in charts
  have hdisc : ∀ x ∈ K, ∃ r > (0 : ℝ), closedBall (chartAt ℂ x x) r
      ⊆ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' V := fun x hx ↦
    exists_closedBall_chartAt hV (hKV hx)
  choose! r hr hsub using hdisc
  set U : X → Set X := fun x ↦
    (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (r x / 2) with hU
  have hUo : ∀ x, IsOpen (U x) := fun x ↦ (chartAt ℂ x).isOpen_inter_preimage isOpen_ball
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U fun x hx ↦
    (hUo x).mem_nhds ⟨mem_chart_source ℂ x, mem_ball_self (half_pos (hr x hx))⟩
  set ι := {x // x ∈ t}
  have hιK : ∀ i : ι, i.1 ∈ K := fun i ↦ htK _ i.2
  set e : ι → OpenPartialHomeomorph X ℂ := fun i ↦ chartAt ℂ i.1 with he
  set c : ι → ℂ := fun i ↦ chartAt ℂ i.1 i.1
  set W : ι → Set X := fun i ↦ (e i).source ∩ e i ⁻¹' ball (c i) (3 / 4 * r i.1) with hW
  set P : ι → Set X := fun i ↦ (e i).symm '' closedBall (c i) (r i.1 / 2) with hP
  have heM : ∀ i, e i ∈ charts X := fun i ↦ IsManifold.chart_mem_maximalAtlas _
  have hWo : ∀ i, IsOpen (W i) := fun i ↦ (e i).isOpen_inter_preimage isOpen_ball
  have h12 : ∀ i : ι, closedBall (c i) (r i.1 / 2) ⊆ closedBall (c i) (r i.1) := fun i ↦
    closedBall_subset_closedBall (by linarith [hr _ (hιK i)])
  have hPc : ∀ i, IsCompact (P i) := fun i ↦ (isCompact_closedBall _ _).image_of_continuousOn
    ((e i).continuousOn_symm.mono fun z hz ↦ (hsub _ (hιK i) (h12 i hz)).1)
  have hPV : ∀ i, P i ⊆ V ∩ (e i).source := fun i ↦ image_subset_iff.2 fun z hz ↦
    ⟨(hsub _ (hιK i) (h12 i hz)).2, (e i).map_target (hsub _ (hιK i) (h12 i hz)).1⟩
  have hWV : ∀ i, W i ⊆ V := fun i x hx ↦ by
    have hz : e i x ∈ closedBall (c i) (r i.1) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by linarith [hr _ (hιK i)]))) hx.2
    have h := (hsub _ (hιK i) hz).2
    rwa [mem_preimage, (e i).left_inv hx.1] at h
  have hUP : ∀ i : ι, U i.1 ⊆ P i := fun i x hx ↦
    ⟨e i x, ball_subset_closedBall hx.2, (e i).left_inv hx.1⟩
  have hPW : ∀ i, P i ⊆ W i := by
    rintro i _ ⟨z, hz, rfl⟩
    have hzt := (hsub _ (hιK i) (h12 i hz)).1
    refine ⟨(e i).map_target hzt, ?_⟩
    rw [mem_preimage, (e i).right_inv hzt]
    exact closedBall_subset_ball (by linarith [hr _ (hιK i)]) hz
  -- the cut-offs
  obtain ⟨χ, hχs, hχ0, hχ1, hχt, O, hOo, hKO, hO1⟩ := exists_partition_of_isCompact hK
    (U := fun i : ι ↦ U i.1) (fun i ↦ hUo _) (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩)
  have hTP : ∀ i, tsupport (χ i) ⊆ P i := fun i ↦ (hχt i).trans (hUP i)
  have hTc : ∀ i, IsCompact (tsupport (χ i)) := fun i ↦
    (hPc i).of_isClosed_subset (isClosed_tsupport _) (hTP i)
  have hTW : ∀ i, tsupport (χ i) ⊆ W i := fun i ↦ (hTP i).trans (hPW i)
  -- the constants
  have hN := isWeightedNorm_lpNorm hV hw hσ hp
  have hsol : ∀ i, ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn V →
      lpNorm V w σ p (η.lengthC V) < ⊤ → ∃ v : X → ℂ, IsSmoothOn (W i) v ∧ IsDbarSol (W i) v η ∧
        lpNorm V w σ p ((W i).indicator v) ≤ C * lpNorm V w σ p (η.lengthC V) := fun i ↦
    exists_chart_solution hV hf hc hw hσ hp (chart_mem_atlas ℂ i.1) (hr _ (hιK i))
      (hsub _ (hιK i))
  choose C hC using hsol
  have hE : ∀ i j, ∃ E : ℝ≥0, ∀ g, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (W i ∩ W j) →
      ∀ x ∈ tsupport (χ i) ∩ tsupport (χ j),
        ‖g x‖ₑ ≤ E * lpNorm V w σ p ((W i ∩ W j).indicator g) := fun i j ↦
    hN.exists_le _ (inter_subset_left.trans (hWV i)) ((hWo i).inter (hWo j)) _
      (inter_subset_inter (hTW i) (hTW j)) ((hTc i).inter_right (isClosed_tsupport _))
  choose E hE using hE
  have hF : ∀ i, ∃ F : ℝ≥0, ∀ g, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (W i \ K) →
      ∀ x ∈ tsupport (χ i) \ O, ‖g x‖ₑ ≤ F * lpNorm V w σ p ((W i \ K).indicator g) := fun i ↦
    hN.exists_le _ (sdiff_subset.trans (hWV i)) ((hWo i).sdiff hK.isClosed) _
      (fun x hx ↦ ⟨hTW i hx.1, fun h ↦ hx.2 (hKO h)⟩) ((hTc i).diff hOo)
  choose F hF using hF
  have hdens : ∀ i, ∃ d > (0 : ℝ), ∃ D > (0 : ℝ), ∀ x ∈ P i,
      ENNReal.ofReal d ≤ hypDensity V (e i) x ∧ hypDensity V (e i) x ≤ ENNReal.ofReal D :=
    fun i ↦ exists_hypDensity_bounds hV hf (heM i) (hPc i) (hPV i)
  choose d hd D _ hdD using hdens
  have hχd : ∀ j, ∀ f' ∈ charts X, ContDiffOn ℝ (⊤ : ℕ∞) ((fun x ↦ (χ j x : ℂ)) ∘ f'.symm)
      f'.target := fun j f' hf' ↦ by
    have h := (isSmoothOn_iff isOpen_univ).1 (hχs j) f' hf'
    rwa [preimage_univ, inter_univ] at h
  have hM : ∀ i j, ∃ M : ℝ, ∀ x ∈ P i,
      ‖dbar ((fun x ↦ (χ j x : ℂ)) ∘ (e i).symm) (e i x)‖ ≤ M := fun i j ↦ by
    refine (hPc i).exists_bound_of_continuousOn ?_
    have h1 := (contDiffOn_dbar (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (e i).open_target
      (hχd j _ (heM i)) le_rfl).continuousOn
    exact h1.comp ((e i).continuousOn.mono fun x hx ↦ (hPV i hx).2) fun x hx ↦
      (e i).map_source (hPV i hx).2
  choose M hM using hM
  set Q : ℝ≥0 := (∑ i, ∑ j, E i j * (C i + C j)) + ∑ i, F i * C i with hQ
  set Cf : ℝ≥0 := ∑ i, Q * (∑ j, (M i j).toNNReal) / (d i).toNNReal
  refine ⟨⋃ i, P i, iUnion_subset fun i ↦ (hPV i).trans inter_subset_left,
    isCompact_iUnion hPc, Cf + ∑ i, C i, fun η hη h0 hfin ↦ ?_⟩
  set B := lpNorm V w σ p (η.lengthC V) with hB
  choose v hvs hvd hvN using fun i ↦ hC i η hη hfin
  -- the glued solution
  set g : ι → X → ℂ := fun i y ↦ (χ i y : ℂ) * v i y with hg
  have hgs : ∀ i, IsSmoothOn V (g i) := by
    intro i y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hyW : y ∈ W i
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (fun x ↦ (χ i x : ℂ)) y :=
        (hχs i).contMDiffAt univ_mem
      have h2 := (hvs i).contMDiffAt ((hWo i).mem_nhds hyW)
      exact (contDiff_mul : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        fun q : ℂ × ℂ ↦ q.1 * q.2).contMDiff.contMDiffAt.comp y (h1.prodMk_space h2)
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have : y ∉ tsupport (χ i) := fun h ↦ hyW (hTW i h)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with z hz
      simp [hg, hz]
  set V' : X → ℂ := fun y ↦ ∑ i, g i y with hV'
  have hVs : IsSmoothOn V V' := contMDiffOn_finsetSum fun i _ ↦ hgs i
  have hvm : ∀ i, MeasOn V ((W i).indicator (v i)) := fun i ↦ by
    unfold MeasOn
    rw [indicator_indicator, inter_eq_right.2 (hWV i)]
    exact measOn_of_continuousOn (hWo i) (hvs i).continuousOn
  have hVN : lpNorm V w σ p V' ≤ (∑ i, C i : ℝ≥0) * B := by
    refine (hN.le_sum Finset.univ (measOn_of_continuousOn hV hVs.continuousOn)
      (fun i _ ↦ hvm i) fun y _ ↦ ?_).trans ?_
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      by_cases hy : y ∈ W i
      · rw [indicator_of_mem hy, hg]
        refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
        rw [Complex.norm_real, Real.norm_of_nonneg (hχ0 i y)]
        exact (Finset.single_le_sum (f := fun j ↦ χ j y) (fun j _ ↦ hχ0 j y)
          (Finset.mem_univ i)).trans (hχ1 y)
      · have : χ i y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hTW i h)
        simp [hg, this]
    · rw [ENNReal.coe_finsetSum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ hvN i
  set η' := η - Form01.dbar V' with hη'
  refine ⟨V', η', hVs, hη.sub (Form01.isSmoothOn_dbar hV hVs), hVN.trans
    (mul_le_mul_left (ENNReal.coe_le_coe.2 le_add_self) _), fun f' _ x _ ↦ ?_, ?_, ?_⟩
  · change η.coeff f' x = _ + (η.coeff f' x - (Form01.dbar V').coeff f' x)
    change _ = dbar (V' ∘ f'.symm) (f' x) + (η.coeff f' x - dbar (V' ∘ f'.symm) (f' x))
    ring
  · -- `η'` vanishes off the compact set
    intro x hxV hxK'
    have hxT : ∀ i, x ∉ tsupport (χ i) := fun i h ↦ hxK' (mem_iUnion.2 ⟨i, hTP i h⟩)
    have hxK : x ∉ K := fun h ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht h)
      exact hxK' (mem_iUnion.2 ⟨⟨y, hy⟩, hUP ⟨y, hy⟩ hxy⟩)
    have hz : V' =ᶠ[𝓝 x] 0 := by
      have : ∀ᶠ y in 𝓝 x, ∀ i, χ i y = 0 :=
        eventually_all.2 fun i ↦ notMem_tsupport_iff_eventuallyEq.1 (hxT i)
      filter_upwards [this] with y hy
      simp [hV', hg, hy]
    have hco : η'.coeff (chartAt ℂ x) x = η.coeff (chartAt ℂ x) x := by
      have e1 : V' ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] fun _ ↦ 0 := by
        have hxc := mem_chart_source ℂ x
        have hc' : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
          (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hxc)
        have h' : ∀ᶠ y in 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)), V' y = 0 := by
          rw [(chartAt ℂ x).left_inv hxc]
          exact hz
        exact hc'.eventually h'
      change η.coeff (chartAt ℂ x) x - dbar (V' ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = _
      rw [dbar_congr e1, dbar_const, sub_zero]
    have h1 := h0 x hxV hxK
    unfold Form01.length at h1 ⊢
    rwa [hco]
  · -- `η'` is bounded
    intro x hxV
    by_cases hxK' : x ∈ ⋃ i, P i
    swap
    · have hxT : ∀ i, x ∉ tsupport (χ i) := fun i h ↦ hxK' (mem_iUnion.2 ⟨i, hTP i h⟩)
      have hxK : x ∉ K := fun h ↦ by
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht h)
        exact hxK' (mem_iUnion.2 ⟨⟨y, hy⟩, hUP ⟨y, hy⟩ hxy⟩)
      have hz : V' =ᶠ[𝓝 x] 0 := by
        have : ∀ᶠ y in 𝓝 x, ∀ i, χ i y = 0 :=
          eventually_all.2 fun i ↦ notMem_tsupport_iff_eventuallyEq.1 (hxT i)
        filter_upwards [this] with y hy
        simp [hV', hg, hy]
      have hco : η'.coeff (chartAt ℂ x) x = 0 := by
        have hxc := mem_chart_source ℂ x
        have e1 : V' ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] fun _ ↦ 0 := by
          have hc' : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
            (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hxc)
          have h' : ∀ᶠ y in 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)), V' y = 0 := by
            rw [(chartAt ℂ x).left_inv hxc]
            exact hz
          exact hc'.eventually h'
        change η.coeff (chartAt ℂ x) x - dbar (V' ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0
        rw [dbar_congr e1, dbar_const, sub_zero]
        exact coeff_eq_zero_of_length hV hf (IsManifold.chart_mem_maximalAtlas x) hxV hxc
          (h0 x hxV hxK)
      rw [Form01.length, hco, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_div]
      exact zero_le
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxK'
    have hxe : x ∈ (e i).source := (hPV i hi).2
    set D' : ι → ℂ := fun j ↦ dbar ((fun x ↦ (χ j x : ℂ)) ∘ (e i).symm) (e i x) with hD'
    have hzt : e i x ∈ (e i).target := (e i).map_source hxe
    have hχdiff : ∀ j, DifferentiableAt ℝ ((fun x ↦ (χ j x : ℂ)) ∘ (e i).symm) (e i x) := fun j ↦
      ((hχd j _ (heM i)).contDiffAt ((e i).open_target.mem_nhds hzt)).differentiableAt (by simp)
    have hgdiff : ∀ j, DifferentiableAt ℝ (g j ∘ (e i).symm) (e i x) := fun j ↦
      (IsSmoothOn.isDbarSol hV (hgs j) _ (heM i) x ⟨hxe, hxV⟩).1
    have hterm : ∀ j, dbar (g j ∘ (e i).symm) (e i x)
        = (χ j x : ℂ) * η.coeff (e i) x + v j x * D' j := by
      intro j
      by_cases hxT : x ∈ tsupport (χ j)
      · have h1 := hvd j (e i) (heM i) x ⟨hxe, hTW j hxT⟩
        change dbar (fun z ↦ ((fun x ↦ (χ j x : ℂ)) ∘ (e i).symm) z * (v j ∘ (e i).symm) z)
          (e i x) = _
        rw [dbar_mul (hχdiff j) h1.1, h1.2, Function.comp_apply, Function.comp_apply,
          (e i).left_inv hxe, add_comm, mul_comm (D' j)]
        ring
      · have hz : ∀ᶠ y in 𝓝 x, χ j y = 0 := notMem_tsupport_iff_eventuallyEq.1 hxT
        have hz' : ∀ᶠ z in 𝓝 (e i x), χ j ((e i).symm z) = 0 := by
          have hc' : ContinuousAt (e i).symm (e i x) := (e i).continuousAt_symm hzt
          have h' : ∀ᶠ y in 𝓝 ((e i).symm (e i x)), χ j y = 0 := by
            rw [(e i).left_inv hxe]
            exact hz
          exact hc'.eventually h'
        have e1 : g j ∘ (e i).symm =ᶠ[𝓝 (e i x)] fun _ ↦ 0 := by
          filter_upwards [hz'] with z hz
          simp [hg, hz]
        have e2 : (fun x ↦ (χ j x : ℂ)) ∘ (e i).symm =ᶠ[𝓝 (e i x)] fun _ ↦ 0 := by
          filter_upwards [hz'] with z hz
          simp [hz]
        rw [dbar_congr e1, dbar_const, hD']
        simp only [dbar_congr e2, dbar_const, hz.self_of_nhds, Complex.ofReal_zero, zero_mul,
          mul_zero, add_zero]
    have hsum : ∀ (a : ι → ℂ → ℂ), (∀ j, DifferentiableAt ℝ (a j) (e i x)) →
        dbar (fun z ↦ ∑ j, a j z) (e i x) = ∑ j, dbar (a j) (e i x) := fun a ha ↦ by
      simp only [dbar, fderiv_fun_sum fun j _ ↦ ha j, _root_.sum_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
    have hco : η'.coeff (e i) x
        = η.coeff (e i) x * (1 - ∑ j, (χ j x : ℂ)) - ∑ j, v j x * D' j := by
      have h1 : dbar (V' ∘ (e i).symm) (e i x) = ∑ j, dbar (g j ∘ (e i).symm) (e i x) :=
        hsum (fun j ↦ g j ∘ (e i).symm) hgdiff
      change η.coeff (e i) x - dbar (V' ∘ (e i).symm) (e i x) = _
      rw [h1, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    -- each term is bounded
    have key : ‖η'.coeff (e i) x‖ₑ ≤ ∑ j, Q * B * ENNReal.ofReal (M i j) := by
      have hD'le : ∀ j, ‖D' j‖ₑ ≤ ENNReal.ofReal (M i j) := fun j ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM i j x hi)
      have hD'0 : ∀ j, x ∉ tsupport (χ j) → D' j = 0 := fun j hxT ↦ by
        have hz : ∀ᶠ y in 𝓝 x, χ j y = 0 := notMem_tsupport_iff_eventuallyEq.1 hxT
        have e2 : (fun x ↦ (χ j x : ℂ)) ∘ (e i).symm =ᶠ[𝓝 (e i x)] fun _ ↦ 0 := by
          have hc' : ContinuousAt (e i).symm (e i x) := (e i).continuousAt_symm hzt
          have h' : ∀ᶠ y in 𝓝 ((e i).symm (e i x)), χ j y = 0 := by
            rw [(e i).left_inv hxe]
            exact hz
          filter_upwards [hc'.eventually h'] with z hz
          simp [hz]
        rw [hD']
        simp only [dbar_congr e2, dbar_const]
      -- it is enough to bound the functions multiplying the derivatives
      have hfin' : ∀ a : ι → ℂ, η'.coeff (e i) x = -∑ j, a j * D' j →
          (∀ j, x ∈ tsupport (χ j) → ‖a j‖ₑ ≤ Q * B) →
          ‖η'.coeff (e i) x‖ₑ ≤ ∑ j, Q * B * ENNReal.ofReal (M i j) := by
        intro a ha hb
        rw [ha, eNorm_neg]
        refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        by_cases hxT : x ∈ tsupport (χ j)
        · rw [eNorm_mul]
          exact mul_le_mul' (hb j hxT) (hD'le j)
        · rw [hD'0 j hxT, mul_zero, eNorm_zero]
          exact zero_le
      by_cases hxO : x ∈ O
      · have h1 : ∑ j, (χ j x : ℂ) = 1 := by
          rw [← Complex.ofReal_sum, hO1 x hxO, Complex.ofReal_one]
        have h2 : ∑ j, D' j = 0 := by
          have e3 : (fun z ↦ ∑ j, ((fun x ↦ (χ j x : ℂ)) ∘ (e i).symm) z)
              =ᶠ[𝓝 (e i x)] fun _ ↦ 1 := by
            have hc' : ContinuousAt (e i).symm (e i x) := (e i).continuousAt_symm hzt
            have h' : ∀ᶠ y in 𝓝 ((e i).symm (e i x)), y ∈ O := by
              rw [(e i).left_inv hxe]
              exact hOo.mem_nhds hxO
            filter_upwards [hc'.eventually h'] with z hz
            simp only [Function.comp_apply, ← Complex.ofReal_sum, hO1 _ hz, Complex.ofReal_one]
          rw [← hsum (fun j ↦ (fun x ↦ (χ j x : ℂ)) ∘ (e i).symm) hχdiff, dbar_congr e3,
            dbar_const]
        obtain ⟨k, hk⟩ : ∃ k, χ k x ≠ 0 := by
          by_contra h
          push_neg at h
          simp [h] at h1
        have hxk : x ∈ tsupport (χ k) := subset_tsupport _ hk
        refine hfin' (fun j ↦ v j x - v k x) ?_ fun j hxj ↦ ?_
        · rw [hco, h1, sub_self, mul_zero, zero_sub]
          simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, mul_zero, sub_zero]
        have hhol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v j - v k) (W j ∩ W k) := by
          refine (isDbarSol_zero_iff ((hWo j).inter (hWo k))).1 ?_
          have h3 : IsDbarSol (W j ∩ W k) (v j) η := fun f' hf' y hy ↦
            hvd j f' hf' y ⟨hy.1, hy.2.1⟩
          have h4 : IsDbarSol (W j ∩ W k) (v k) η := fun f' hf' y hy ↦
            hvd k f' hf' y ⟨hy.1, hy.2.2⟩
          have := h3.sub h4
          rwa [sub_self] at this
        refine (hE j k _ hhol x ⟨hxj, hxk⟩).trans ?_
        have hle : lpNorm V w σ p ((W j ∩ W k).indicator (v j - v k)) ≤ (C j + C k) * B := by
          have hm : MeasOn V ((W j ∩ W k).indicator (v j - v k)) := by
            unfold MeasOn
            rw [indicator_indicator, inter_eq_right.2 (inter_subset_left.trans (hWV j))]
            exact measOn_of_holo ((hWo j).inter (hWo k)) hhol
          have h5 : lpNorm V w σ p ((W j ∩ W k).indicator (v j - v k))
              ≤ ∑ m : Fin 2, lpNorm V w σ p (![(W j).indicator (v j), (W k).indicator (v k)] m) := by
            refine hN.le_sum _ hm (fun m _ ↦ ?_) fun y _ ↦ ?_
            · fin_cases m
              exacts [hvm j, hvm k]
            rw [Fin.sum_univ_two]
            by_cases hy : y ∈ W j ∩ W k
            · rw [indicator_of_mem hy]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, indicator_of_mem hy.1,
                indicator_of_mem hy.2]
              exact norm_sub_le _ _
            · rw [indicator_of_notMem hy, norm_zero]
              positivity
          rw [Fin.sum_univ_two] at h5
          rw [add_mul]
          exact h5.trans (add_le_add (hvN j) (hvN k))
        refine (mul_le_mul_right hle _).trans ?_
        rw [← ENNReal.coe_add, ← mul_assoc, ← ENNReal.coe_mul]
        refine mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _
        refine le_trans ?_ le_self_add
        exact (Finset.single_le_sum (f := fun m ↦ E j m * (C j + C m)) (fun _ _ ↦ zero_le)
          (Finset.mem_univ k)).trans (Finset.single_le_sum
            (f := fun n ↦ ∑ m, E n m * (C n + C m)) (fun _ _ ↦ zero_le) (Finset.mem_univ j))
      · have hxK : x ∉ K := fun h ↦ hxO (hKO h)
        have hηc : η.coeff (e i) x = 0 :=
          coeff_eq_zero_of_length hV hf (heM i) hxV hxe (h0 x hxV hxK)
        refine hfin' (fun j ↦ v j x) (by rw [hco, hηc, zero_mul, zero_sub]) fun j hxj ↦ ?_
        have hhol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v j) (W j \ K) := by
          refine (isDbarSol_zero_iff ((hWo j).sdiff hK.isClosed)).1 fun f' hf' y hy ↦ ?_
          have h3 := hvd j f' hf' y ⟨hy.1, hy.2.1⟩
          refine ⟨h3.1, h3.2.trans ?_⟩
          exact coeff_eq_zero_of_length hV hf hf' (hWV j hy.2.1) hy.1
            (h0 y (hWV j hy.2.1) hy.2.2)
        refine (hF j _ hhol x ⟨hxj, hxO⟩).trans ?_
        have hle : lpNorm V w σ p ((W j \ K).indicator (v j)) ≤ C j * B := by
          have hm : MeasOn V ((W j \ K).indicator (v j)) := by
            unfold MeasOn
            rw [indicator_indicator, inter_eq_right.2 (sdiff_subset.trans (hWV j))]
            exact measOn_of_holo ((hWo j).sdiff hK.isClosed) hhol
          refine (hN.mono _ _ hm fun y _ ↦ ?_).trans (hvN j)
          exact norm_indicator_le_of_subset sdiff_subset _ _
        refine (mul_le_mul_right hle _).trans ?_
        rw [← mul_assoc, ← ENNReal.coe_mul]
        refine mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _
        refine le_trans ?_ le_add_self
        exact Finset.single_le_sum (f := fun n ↦ F n * C n) (fun _ _ ↦ zero_le)
          (Finset.mem_univ j)
    -- conclusion
    have hd0 : (d i).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (hd i)).ne'
    rw [Form01.length_eq (heM i) hxe, ofReal_norm]
    refine (ENNReal.div_le_div key (hdD i x hi).1).trans ?_
    have e4 : (∑ j, (Q : ℝ≥0∞) * B * ENNReal.ofReal (M i j)) / ENNReal.ofReal (d i)
        = ((Q * (∑ j, (M i j).toNNReal) / (d i).toNNReal : ℝ≥0) : ℝ≥0∞) * B := by
      change _ / ((d i).toNNReal : ℝ≥0∞) = _
      rw [ENNReal.coe_div hd0, ENNReal.coe_mul, ENNReal.coe_finsetSum, ← Finset.mul_sum,
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      change _ * (Q * B * ∑ j, ((M i j).toNNReal : ℝ≥0∞)) = _
      ring
    rw [e4]
    refine mul_le_mul_left (ENNReal.coe_le_coe.2 (le_trans ?_ le_self_add)) _
    exact Finset.single_le_sum (f := fun n ↦ Q * (∑ j, (M n j).toNNReal) / (d n).toNNReal)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)

end FRS
