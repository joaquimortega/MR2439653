/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Interpolation

/-!
# The `L^p` norms are weighted norms (blueprint M10, D6(a) and M11)

The norm `‖f e^{-w}‖_{L^p(σ)}`, for a measure `σ` comparable with Lebesgue measure in the charts,
is a weighted norm (`isWeightedNorm_lpNorm`).
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X]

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
theorem eLpNorm_smul_measure_le {α : Type*} [MeasurableSpace α] {p : ℝ≥0∞} (hp : 1 ≤ p)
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
theorem exists_eLpNorm_comp_affine_le (c : ℂ) {r : ℝ} (hr : 0 < r) :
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
theorem IsLocallyLebesgue.exists_eLpNorm_le {V : Set X} {σ : Measure X}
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
theorem exists_closedBall_chartAt {W : Set X} (hW : IsOpen W) {x : X} (hx : x ∈ W) :
    ∃ r > (0 : ℝ), closedBall (chartAt ℂ x x) r
      ⊆ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' W := by
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have h : e x ∈ e.target ∩ e.symm ⁻¹' W :=
    ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  exact nhds_basis_closedBall.mem_iff.1 ((e.isOpen_inter_preimage_symm hW).mem_nhds h)

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The function `f e^{-w}`, extended by zero off `V`, is measurable. -/
theorem measurable_indicator_mul_exp {V : Set X} (hV : IsOpen V)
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
theorem exists_exp_abs_le {V K : Set X} {w : X → ℝ} (hw : ContinuousOn w V)
    (hKV : K ⊆ V) (hK : IsCompact K) :
    ∃ E : ℝ, 0 < E ∧ ∀ x ∈ K, Real.exp (w x) ≤ E ∧ Real.exp (-w x) ≤ E := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hw.mono hKV)
  refine ⟨Real.exp M, Real.exp_pos _, fun x hx ↦ ?_⟩
  have h := abs_le.1 (Real.norm_eq_abs (w x) ▸ hM x hx)
  exact ⟨Real.exp_le_exp.2 h.2, Real.exp_le_exp.2 (by linarith [h.1])⟩

/-- The modulus of `f` is controlled by the modulus of `f e^{-w}`. -/
theorem norm_le_mul_norm_mul_exp {a E : ℝ} (ha : Real.exp a ≤ E) (z : ℂ) :
    ‖z‖ ≤ E * ‖z * (Real.exp (-a) : ℝ)‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc ‖z‖ = Real.exp a * (‖z‖ * Real.exp (-a)) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ E * (‖z‖ * Real.exp (-a)) := by gcongr

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A measure comparable to Lebesgue measure in the charts is finite on compact sets. -/
private theorem IsLocallyLebesgue.measure_lt_top {V K : Set X} (hV : IsOpen V) {σ : Measure X}
    (hσ : IsLocallyLebesgue V σ) (hKV : K ⊆ V) (hK : IsCompact K) : σ K < ⊤ := by
  refine hK.measure_lt_top_of_nhdsWithin fun x hx ↦ ?_
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_chartAt hV (hKV hx)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ?_, (hσ.exists_eLpNorm_le (chart_mem_atlas ℂ x) hsub
    (isCompact_closedBall _ _)).1⟩
  exact inter_mem (chart_source_mem_nhds ℂ x) (((chartAt ℂ x).continuousAt
    (mem_chart_source ℂ x)).preimage_mem_nhds (closedBall_mem_nhds _ hr))

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The indicator of a compact set has finite weighted `L^p` norm. -/
private theorem lpNorm_indicator_one_lt_top {V K : Set X} (hV : IsOpen V) {w : X → ℝ}
    (hw : ContinuousOn w V) {σ : Measure X} (hσ : IsLocallyLebesgue V σ) (p : ℝ≥0∞)
    (hKV : K ⊆ V) (hK : IsCompact K) : lpNorm V w σ p (K.indicator 1) < ⊤ := by
  have hσK := hσ.measure_lt_top hV hKV hK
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
  refine (eLpNorm_mono_real
    (measurable_indicator_mul_exp hV hw hKm).aestronglyMeasurable hb).trans_lt
    ((eLpNorm_indicator_const_le E p hK.measurableSet.nullMeasurableSet).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hσK.ne)))

omit [T2Space X] in
/-- Interior estimate near a point: the values of a holomorphic function near `x` are bounded by
its weighted `L^p` norm. -/
private theorem exists_nhds_enorm_le_lpNorm {V W : Set X} (hV : IsOpen V) {w : X → ℝ}
    (hw : ContinuousOn w V) {σ : Measure X} (hσ : IsLocallyLebesgue V σ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hWV : W ⊆ V) (hW : IsOpen W) {x : X} (hx : x ∈ W) :
    ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, ∀ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f W → ∀ y ∈ U,
      ‖f y‖ₑ ≤ C * lpNorm V w σ p (W.indicator f) := by
  obtain ⟨R, hR, hsub⟩ := exists_closedBall_chartAt hW hx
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
  · exact lpNorm_indicator_one_lt_top hV hw hσ p hKV hK
  · choose! U hU C hC using fun x (hx : x ∈ K) ↦
      exists_nhds_enorm_le_lpNorm hV hw hσ hp hWV hW (hKW hx)
    obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U hU
    refine ⟨∑ x ∈ t, C x, fun f hf y hy ↦ ?_⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    refine (hC x (htK x hx) f hf y hyx).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _)
    exact Finset.single_le_sum (f := C) (fun _ _ ↦ zero_le) hx

end FRS
