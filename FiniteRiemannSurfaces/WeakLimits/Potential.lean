/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Defs
public import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Potentials of measures of bounded density on the disc (blueprint M12, C1)

For a measure `ν ≤ b • hyperbolicArea` the potential `discPotential ν` is a subharmonic weight
with measure `ν`, it is bounded on the discs `‖z‖ ≤ s < 1` by a constant which depends only on
`s` and `b`, and it depends continuously on `ν` for vague convergence.

The vague limit must be assumed to be carried by the disc and finite on its compact subsets:
`VagueDisc` does not see the mass outside the disc, and the integral of a function which is not
integrable is zero.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped ENNReal NNReal ComplexConjugate
open TauCeti (pseudoHyperbolicExpr)

namespace FRS

variable {ν : Measure ℂ} {b : ℝ≥0}

/-! ### Vague compactness on the disc -/

/-- Vague compactness on the unit disc: a sequence of measures with uniformly bounded masses on
each compact subset of the disc has a vaguely convergent subsequence, whose limit is carried by
the disc and finite on its compact subsets. -/
theorem exists_subseq_vagueDisc (ν : ℕ → Measure ℂ)
    (hν : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ⨆ n, ν n K ≠ ∞) :
    ∃ (ν' : Measure ℂ) (k : ℕ → ℕ), StrictMono k ∧ ν' (ball 0 1)ᶜ = 0 ∧
      (∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ν' K < ∞) ∧ VagueDisc (fun j ↦ ν (k j)) ν' := by
  set D : Set ℂ := ball 0 1
  have hDm : MeasurableSet D := measurableSet_ball
  have : LocallyCompactSpace D := isOpen_ball.locallyCompactSpace
  have he : MeasurableEmbedding (Subtype.val : D → ℂ) := MeasurableEmbedding.subtypeVal hDm
  set σ : ℕ → Measure D := fun n ↦ (ν n).comap Subtype.val with hσ
  have hσK : ∀ (n) (K : Set D), σ n K = ν n (Subtype.val '' K) := fun n K ↦
    he.comap_apply _ _
  obtain ⟨σ', k, hσ', hk, -, hlim⟩ :=
    TauCeti.exists_subseq_tendsto_integral_of_iSup_measure_ne_top σ (S := range σ)
      (fun K hK ↦ by
        rw [iSup_range]
        simp only [hσK]
        exact hν _ (Subtype.coe_image_subset _ _) (hK.image continuous_subtypeVal))
      (Frequently.of_forall fun n ↦ mem_range_self n)
  refine ⟨σ'.map Subtype.val, k, hk, ?_, fun K hK hKc ↦ ?_, fun χ hχ hc hs ↦ ?_⟩
  · rw [he.map_apply]
    have : (Subtype.val ⁻¹' (ball 0 1)ᶜ : Set D) = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hx x.property
    rw [this, measure_empty]
  · rw [he.map_apply]
    refine IsCompact.measure_lt_top ?_
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hKc
    · rwa [Subtype.range_coe]
  · have hcs : HasCompactSupport (fun x : D ↦ χ x) := by
      have h1 : IsCompact (Subtype.val ⁻¹' tsupport χ : Set D) := by
        rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
        · exact hc
        · rwa [Subtype.range_coe]
      exact HasCompactSupport.of_support_subset_isCompact h1 fun x hx ↦ subset_tsupport χ hx
    have h2 := hlim ⟨⟨fun x : D ↦ χ x, hχ.comp continuous_subtypeVal⟩, hcs⟩
    have h3 : ∀ m : Measure ℂ, ∫ x : D, χ x ∂(m.comap Subtype.val) = ∫ x, χ x ∂m := by
      intro m
      rw [integral_subtype_comap hDm χ, setIntegral_eq_integral_of_forall_compl_eq_zero]
      exact fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h)
    rw [he.integral_map]
    simpa only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, hσ, h3] using h2

/-! ### Measures of bounded density -/

/-- The weight `(1 - |ζ|²)⁻²` of the hyperbolic area. -/
private noncomputable def areaWeight (ζ : ℂ) : ℝ := (1 - ‖ζ‖ ^ 2)⁻¹ ^ 2

private theorem areaWeight_nonneg (ζ : ℂ) : 0 ≤ areaWeight ζ := sq_nonneg _

private theorem one_sub_sq_pos {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖ζ‖ ^ 2 := by
  have := pow_lt_one₀ (norm_nonneg ζ) (mem_ball_zero_iff.1 hζ) two_ne_zero
  linarith

/-- A measure of bounded hyperbolic density is carried by the disc. -/
theorem measure_compl_ball_of_le (h : ν ≤ b • hyperbolicArea) : ν (ball 0 1)ᶜ = 0 := by
  have h0 : hyperbolicArea (ball (0 : ℂ) 1)ᶜ = 0 := by
    have := ae_iff.1 ae_mem_ball_hyperbolicArea
    exact this
  exact le_antisymm ((h _).trans (by simp [h0])) zero_le

private theorem lintegral_le_of_le (h : ν ≤ b • hyperbolicArea) (f : ℂ → ℝ≥0∞) :
    ∫⁻ ζ, f ζ ∂ν ≤ b * ∫⁻ ζ in ball (0 : ℂ) 1, ENNReal.ofReal (areaWeight ζ) * f ζ := by
  refine (lintegral_mono' h le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, lintegral_hyperbolicArea]
  rfl

private theorem integrable_and_norm_le (h : ν ≤ b • hyperbolicArea) {f : ℂ → ℝ}
    (hf : Measurable f) (hfi : IntegrableOn (fun ζ ↦ f ζ * areaWeight ζ) (ball 0 1)) :
    Integrable f ν ∧ |∫ ζ, f ζ ∂ν| ≤ b * ∫ ζ in ball (0 : ℂ) 1, |f ζ * areaWeight ζ| := by
  have h1 : ∫⁻ ζ, ‖f ζ‖ₑ ∂ν ≤
      ENNReal.ofReal (b * ∫ ζ in ball (0 : ℂ) 1, |f ζ * areaWeight ζ|) := by
    refine (lintegral_le_of_le h _).trans_eq ?_
    rw [ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    congr 1
    simp only [← Real.norm_eq_abs]
    rw [ofReal_integral_norm_eq_lintegral_eNorm hfi]
    refine lintegral_congr fun ζ ↦ ?_
    rw [eNorm_mul, mul_comm, Real.eNorm_of_nonneg (areaWeight_nonneg ζ)]
  have h2 : Integrable f ν := ⟨hf.aestronglyMeasurable, h1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h2, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg b.coe_nonneg
    (integral_nonneg fun _ ↦ abs_nonneg _)), ← Real.norm_eq_abs, ofReal_norm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans h1

private theorem measure_lt_top_of_le (h : ν ≤ b • hyperbolicArea) {K : Set ℂ}
    (hK : K ⊆ ball (0 : ℂ) 1) (hKc : IsCompact K) : ν K < ∞ := by
  have h1 : ContinuousOn areaWeight K := by
    refine ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_) 2
    exact (one_sub_sq_pos (hK hx)).ne'
  have h2 : hyperbolicArea K < ∞ := by
    rw [hyperbolicArea_apply_of_subset hKc.measurableSet hK]
    exact (h1.integrableOn_compact hKc).lintegral_lt_top
  refine (h K).trans_lt ?_
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top h2

/-- A measure of bounded density is bounded on each compact subset of the disc, uniformly in the
measure: a sequence of such measures has a vaguely convergent subsequence. -/
theorem exists_subseq_vagueDisc_of_le {ν : ℕ → Measure ℂ} (h : ∀ n, ν n ≤ b • hyperbolicArea) :
    ∃ (ν' : Measure ℂ) (k : ℕ → ℕ), StrictMono k ∧ ν' (ball 0 1)ᶜ = 0 ∧
      (∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ν' K < ∞) ∧ VagueDisc (fun j ↦ ν (k j)) ν' := by
  refine exists_subseq_vagueDisc ν fun K hK hKc ↦ ?_
  have h1 := measure_lt_top_of_le (ν := b • hyperbolicArea) le_rfl hK hKc
  exact ((iSup_le fun n ↦ h n K).trans_lt h1).ne

/-! ### The kernel against the hyperbolic area -/

/-- The bound of the kernel times the density: `(4/π) (1-s)⁻² (1 + log 2 + |log |u||)`. -/
private noncomputable def kernelBound (s : ℝ) (u : ℂ) : ℝ :=
  4 / Real.pi * (1 - s)⁻¹ ^ 2 * (1 + Real.log 2 + |Real.log ‖u‖|)

private theorem measurable_kernelBound (s : ℝ) : Measurable (kernelBound s) := by
  unfold kernelBound
  fun_prop

private theorem kernelBound_nonneg (s : ℝ) (u : ℂ) : 0 ≤ kernelBound s u := by
  have := Real.log_pos (one_lt_two (α := ℝ))
  unfold kernelBound
  positivity

private theorem integrableOn_kernelBound (s r : ℝ) (z : ℂ) :
    IntegrableOn (fun ζ ↦ kernelBound s (ζ - z)) (closedBall 0 r) := by
  obtain ⟨M, hM⟩ := exists_setIntegral_abs_log_norm_sub_le (μ := volume)
    (isCompact_closedBall (0 : ℂ) r) (isCompact_singleton (x := z))
  exact ((integrableOn_const measure_closedBall_lt_top.ne).add
    (hM z rfl).1.abs).const_mul _

private theorem abs_kernel_mul_le {s : ℝ} (hs : s < 1) {z ζ : ℂ} (hz : ‖z‖ ≤ s)
    (hζ : ζ ∈ ball (0 : ℂ) 1) (hne : ζ ≠ z) :
    |discPotentialKernel z ζ * areaWeight ζ| ≤ kernelBound s (ζ - z) := by
  have hzd : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.trans_lt hs)
  have hζ1 := mem_ball_zero_iff.1 hζ
  have hD : 0 < ‖1 - conj ζ * z‖ :=
    norm_pos_iff.2 (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hzd hζ)
  have hD1 : 1 - s ≤ ‖1 - conj ζ * z‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (conj ζ * z)
    rw [norm_one, norm_mul, Complex.norm_conj] at h1
    have h2 : ‖ζ‖ * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) hζ1.le
    linarith
  have hD2 : ‖1 - conj ζ * z‖ ≤ 2 := by
    have h1 := norm_sub_le (1 : ℂ) (conj ζ * z)
    rw [norm_one, norm_mul, Complex.norm_conj] at h1
    have h2 : ‖ζ‖ * ‖z‖ ≤ 1 * 1 :=
      mul_le_mul hζ1.le (hz.trans hs.le) (norm_nonneg z) zero_le_one
    linarith
  have hn : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hlog : 1 + Real.log (1 / pseudoHyperbolicExpr ζ z) ≤
      1 + Real.log 2 + |Real.log ‖ζ - z‖| := by
    rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
      one_div_div, norm_sub_rev z ζ, Real.log_div hD.ne' hn.ne']
    linarith [Real.log_le_log hD hD2, neg_le_abs (Real.log ‖ζ - z‖)]
  have hw := one_sub_sq_pos hζ
  have : 0 < 1 - s := by linarith
  have : 0 ≤ 1 + Real.log 2 + |Real.log ‖ζ - z‖| := by
    have := Real.log_pos (one_lt_two (α := ℝ))
    positivity
  have key := (abs_discPotentialKernel_le hzd hζ).trans
    (mul_le_mul_of_nonneg_left hlog (by positivity))
  rw [abs_mul, abs_of_nonneg (areaWeight_nonneg ζ)]
  refine (mul_le_mul_of_nonneg_right key (areaWeight_nonneg ζ)).trans ?_
  have e : 4 / Real.pi * ((1 - ‖ζ‖ ^ 2) / ‖1 - conj ζ * z‖) ^ 2 *
      (1 + Real.log 2 + |Real.log ‖ζ - z‖|) * areaWeight ζ =
      4 / Real.pi * (‖1 - conj ζ * z‖)⁻¹ ^ 2 * (1 + Real.log 2 + |Real.log ‖ζ - z‖|) := by
    unfold areaWeight
    field_simp
  rw [e]
  unfold kernelBound
  gcongr

private theorem measurable_kernel_mul (z : ℂ) :
    Measurable fun ζ ↦ discPotentialKernel z ζ * areaWeight ζ := by
  refine measurable_discPotentialKernel.of_uncurry_left.mul ?_
  unfold areaWeight
  fun_prop

private theorem ae_abs_kernel_mul_le {s : ℝ} (hs : s < 1) {z : ℂ} (hz : ‖z‖ ≤ s) :
    ∀ᵐ ζ ∂volume.restrict (ball (0 : ℂ) 1),
      |discPotentialKernel z ζ * areaWeight ζ| ≤ kernelBound s (ζ - z) := by
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (Measure.ae_ne volume z)] with ζ hζ hne
  exact abs_kernel_mul_le hs hz hζ hne

private theorem integrableOn_kernel_mul {s : ℝ} (hs : s < 1) {z : ℂ} (hz : ‖z‖ ≤ s) :
    IntegrableOn (fun ζ ↦ discPotentialKernel z ζ * areaWeight ζ) (ball 0 1) := by
  refine Integrable.mono' ((integrableOn_kernelBound s 1 z).mono_set ball_subset_closedBall)
    (measurable_kernel_mul z).aestronglyMeasurable ?_
  exact ae_abs_kernel_mul_le hs hz

private theorem continuousAt_kernel {z₀ ζ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) (hne : ζ ≠ z₀) :
    ContinuousAt (fun z ↦ discPotentialKernel z ζ) z₀ := by
  have hD := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz₀ hζ
  have hD' := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ hz₀
  have h0 : pseudoHyperbolicExpr ζ z₀ ≠ 0 := fun h ↦
    hne ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_den_ne_zero hD').1 h)
  have h1 : ContinuousAt (fun z ↦ pseudoHyperbolicExpr ζ z) z₀ := by
    simp only [TauCeti.pseudoHyperbolicExpr_comm ζ, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
    exact ((continuousAt_id.sub continuousAt_const).norm).div
      (by fun_prop) (norm_ne_zero_iff.2 hD)
  unfold discPotentialKernel
  refine (continuousAt_const.mul (h1.log h0)).add
    (continuousAt_const.mul (continuousAt_const.mul ?_))
  exact Complex.continuous_re.continuousAt.comp
    (ContinuousAt.div (by fun_prop) (by fun_prop) hD)

/-- Small discs around the singularity carry little of the bound. -/
private theorem tendsto_setIntegral_kernelBound (s : ℝ) :
    Tendsto (fun δ ↦ ∫ u in closedBall (0 : ℂ) δ, kernelBound s u) (𝓝[>] 0) (𝓝 0) := by
  have h1 : IntegrableOn (kernelBound s) (closedBall (0 : ℂ) 1) := by
    simpa only [sub_zero] using integrableOn_kernelBound s 1 0
  have h2 : Tendsto (fun δ : ℝ ↦ (volume.restrict (closedBall (0 : ℂ) 1)) (closedBall 0 δ))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := 0)) ?_
      (fun _ ↦ zero_le) fun δ ↦ Measure.restrict_apply_le _ _
    have h3 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal δ ^ 2 * (NNReal.pi : ℝ≥0∞)) (𝓝 0)
        (𝓝 (ENNReal.ofReal 0 ^ 2 * (NNReal.pi : ℝ≥0∞))) :=
      ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (ENNReal.continuous_ofReal.tendsto 0))
        (Or.inr ENNReal.coe_ne_top)
    simp only [Complex.volume_closedBall]
    simpa using h3.mono_left nhdsWithin_le_nhds
  refine (h1.tendsto_setIntegral_nhds_zero h2).congr' ?_
  have h4 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [h4] with δ hδ
  rw [Measure.restrict_restrict measurableSet_closedBall,
    inter_eq_self_of_subset_left (closedBall_subset_closedBall hδ.le)]

/-- The kernel is continuous in `z` with values in `L¹` of the hyperbolic area. -/
private theorem tendsto_integral_abs_kernel_sub {s : ℝ} (hs : s < 1) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ s) :
    Tendsto (fun z ↦ ∫ ζ in ball (0 : ℂ) 1, |discPotentialKernel z ζ * areaWeight ζ -
      discPotentialKernel z₀ ζ * areaWeight ζ|) (𝓝[closedBall 0 s] z₀) (𝓝 0) := by
  have hz₀d : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz₀.trans_lt hs)
  set F : ℂ → ℂ → ℝ := fun z ζ ↦ discPotentialKernel z ζ * areaWeight ζ
  have hint : ∀ z, ‖z‖ ≤ s → IntegrableOn (F z) (ball 0 1) := fun z hz ↦
    integrableOn_kernel_mul hs hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the part near the singularity
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0,
      (∫ u in closedBall (0 : ℂ) (2 * δ), kernelBound s u) < ε / 4 := by
    have h1 := (tendsto_setIntegral_kernelBound s).eventually_lt_const (show (0 : ℝ) < ε / 4 by
      positivity)
    obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
    refine ⟨t / 2, half_pos ht0, ?_⟩
    rwa [mul_div_cancel₀ t two_ne_zero]
  -- the rest
  have hfar : Tendsto (fun z ↦ ∫ ζ in ball (0 : ℂ) 1 \ ball z₀ δ, |F z ζ - F z₀ ζ|)
      (𝓝[closedBall 0 s] z₀) (𝓝 0) := by
    set c : ℝ := 4 / Real.pi * (1 - s)⁻¹ ^ 2
    have h0 : (0 : ℝ) = ∫ _ in ball (0 : ℂ) 1 \ ball z₀ δ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ζ ↦ c * (1 + Real.log 2 + (|Real.log (δ / 2)| + Real.log 2)) +
        |F z₀ ζ|) ?_ ?_ ?_ ?_
    · exact .of_forall fun z ↦ ((measurable_kernel_mul z).sub
        (measurable_kernel_mul z₀)).abs.aestronglyMeasurable
    · have h2 : ∀ᶠ z in 𝓝[closedBall 0 s] z₀, dist z z₀ < δ / 2 :=
        nhdsWithin_le_nhds (ball_mem_nhds _ (half_pos hδ))
      filter_upwards [h2, self_mem_nhdsWithin] with z hz hzs
      rw [mem_closedBall_zero_iff] at hzs
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with ζ hζ
      have hζ1 := mem_ball_zero_iff.1 hζ.1
      have h3 : δ ≤ dist ζ z₀ := not_lt.1 hζ.2
      have h4 : δ / 2 ≤ ‖ζ - z‖ := by
        rw [← dist_eq_norm]
        linarith [dist_triangle ζ z z₀]
      have h5 : ‖ζ - z‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have h6 : |Real.log ‖ζ - z‖| ≤ |Real.log (δ / 2)| + Real.log 2 := by
        have l2 := Real.log_pos (one_lt_two (α := ℝ))
        have a := Real.log_le_log (half_pos hδ) h4
        have a' := Real.log_le_log ((half_pos hδ).trans_le h4) h5
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log (δ / 2))]
        · linarith [abs_nonneg (Real.log (δ / 2))]
      have hne : ζ ≠ z := by
        rintro rfl
        rw [sub_self, norm_zero] at h4
        linarith
      have h7 := abs_kernel_mul_le hs hzs hζ.1 hne
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans (add_le_add (h7.trans ?_) le_rfl)
      unfold kernelBound
      have : 0 < 1 - s := by linarith
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1 \ ball z₀ δ)) :=
        isFiniteMeasure_restrict.2
          ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
      exact (integrable_const _).add ((hint z₀ hz₀).mono_set sdiff_subset).abs
    · filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with ζ hζ
      have hne : ζ ≠ z₀ := by
        rintro rfl
        exact hζ.2 (mem_ball_self hδ)
      have h1 : ContinuousAt (fun z ↦ |F z ζ - F z₀ ζ|) z₀ :=
        (((continuousAt_kernel hz₀d hζ.1 hne).mul continuousAt_const).sub continuousAt_const).abs
      have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := closedBall 0 s))
      simpa using h2
  have h2 : ∀ᶠ z in 𝓝[closedBall 0 s] z₀, dist z z₀ < δ :=
    nhdsWithin_le_nhds (ball_mem_nhds _ hδ)
  filter_upwards [hfar.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity), h2,
    self_mem_nhdsWithin] with z hz hzδ hzs
  rw [mem_closedBall_zero_iff] at hzs
  have hnear : ∀ w : ℂ, ‖w‖ ≤ s → dist w z₀ < δ →
      ∫ ζ in ball (0 : ℂ) 1 ∩ ball z₀ δ, |F w ζ| ≤
        ∫ u in closedBall (0 : ℂ) (2 * δ), kernelBound s u := by
    intro w hw hwδ
    have hg : IntegrableOn (fun ζ ↦ kernelBound s (ζ - w)) (closedBall w (2 * δ)) := by
      refine (integrableOn_kernelBound s (‖w‖ + 2 * δ) w).mono_set fun x hx ↦ ?_
      rw [mem_closedBall_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hx
      linarith [norm_le_norm_add_norm_sub' x w]
    have hsub : ball (0 : ℂ) 1 ∩ ball z₀ δ ⊆ closedBall w (2 * δ) := fun x hx ↦ by
      have := mem_ball.1 hx.2
      rw [mem_closedBall]
      linarith [dist_triangle_right x w z₀]
    have htr : ∫ ζ in closedBall w (2 * δ), kernelBound s (ζ - w) =
        ∫ u in closedBall (0 : ℂ) (2 * δ), kernelBound s u := by
      have := (measurePreserving_add_right volume (-w)).setIntegral_preimage_emb
        (measurableEmbedding_addRight (-w)) (kernelBound s) (closedBall 0 (2 * δ))
      convert this using 3
      · ext x
        simp [dist_eq_norm, sub_eq_add_neg]
    rw [← htr]
    refine (integral_mono_ae ((hint w hw).mono_set inter_subset_left).abs (hg.mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (ae_abs_kernel_mul_le hs hw))).trans ?_
    exact setIntegral_mono_set hg (.of_forall fun _ ↦ kernelBound_nonneg _ _)
      (Eventually.of_forall hsub)
  have hsplit : ∫ ζ in ball (0 : ℂ) 1, |F z ζ - F z₀ ζ| =
      (∫ ζ in ball (0 : ℂ) 1 ∩ ball z₀ δ, |F z ζ - F z₀ ζ|) +
        ∫ ζ in ball (0 : ℂ) 1 \ ball z₀ δ, |F z ζ - F z₀ ζ| :=
    (integral_inter_add_sdiff measurableSet_ball ((hint z hzs).sub (hint z₀ hz₀)).abs).symm
  have h3 : ∫ ζ in ball (0 : ℂ) 1 ∩ ball z₀ δ, |F z ζ - F z₀ ζ| ≤ ε / 4 + ε / 4 := by
    have i1 := ((hint z hzs).mono_set (inter_subset_left (t := ball z₀ δ))).abs
    have i2 := ((hint z₀ hz₀).mono_set (inter_subset_left (t := ball z₀ δ))).abs
    refine (integral_mono (((hint z hzs).mono_set inter_subset_left).sub
      ((hint z₀ hz₀).mono_set inter_subset_left)).abs (i1.add i2) fun ζ ↦ abs_sub _ _).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i1 i2]
    exact add_le_add ((hnear z hzs hzδ).trans hsmall.le)
      ((hnear z₀ hz₀ (by simpa using hδ)).trans hsmall.le)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), hsplit]
  linarith

/-! ### The potential -/

private theorem discPotential_eq (h : ν ≤ b • hyperbolicArea) (z : ℂ) :
    discPotential ν z = ∫ ζ, discPotentialKernel z ζ ∂ν := by
  unfold discPotential
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [mem_ae_iff.2 (measure_compl_ball_of_le h)] with x hx h'
  exact (h' hx).elim

private theorem integrable_kernel (h : ν ≤ b • hyperbolicArea) {s : ℝ} (hs : s < 1) {z : ℂ}
    (hz : ‖z‖ ≤ s) : Integrable (discPotentialKernel z) ν :=
  (integrable_and_norm_le h measurable_discPotentialKernel.of_uncurry_left
    (integrableOn_kernel_mul hs hz)).1

private theorem abs_discPotential_sub_le (h : ν ≤ b • hyperbolicArea) {s : ℝ} (hs : s < 1)
    {z z' : ℂ} (hz : ‖z‖ ≤ s) (hz' : ‖z'‖ ≤ s) :
    |discPotential ν z - discPotential ν z'| ≤ b * ∫ ζ in ball (0 : ℂ) 1,
      |discPotentialKernel z ζ * areaWeight ζ - discPotentialKernel z' ζ * areaWeight ζ| := by
  rw [discPotential_eq h, discPotential_eq h,
    ← integral_sub (integrable_kernel h hs hz) (integrable_kernel h hs hz')]
  simp_rw [← sub_mul]
  refine (integrable_and_norm_le h
    (f := fun ζ ↦ discPotentialKernel z ζ - discPotentialKernel z' ζ)
    (measurable_discPotentialKernel.of_uncurry_left.sub
      measurable_discPotentialKernel.of_uncurry_left) ?_).2
  simp_rw [sub_mul]
  exact (integrableOn_kernel_mul hs hz).sub (integrableOn_kernel_mul hs hz')

/-- The potential of a measure of bounded density is bounded on the discs `‖z‖ ≤ s < 1`, by a
constant which does not depend on the measure. -/
theorem exists_abs_discPotential_le (b : ℝ≥0) {s : ℝ} (hs : s < 1) :
    ∃ M : ℝ, ∀ ν : Measure ℂ, ν ≤ b • hyperbolicArea → ∀ z ∈ closedBall (0 : ℂ) s,
      |discPotential ν z| ≤ M := by
  obtain ⟨M, hM⟩ := exists_setIntegral_abs_log_norm_sub_le (μ := volume)
    (isCompact_closedBall (0 : ℂ) 1) (isCompact_closedBall (0 : ℂ) s)
  set c : ℝ := 4 / Real.pi * (1 - s)⁻¹ ^ 2 with hc
  set A : ℝ := 1 + Real.log 2
  set V := volume.real (closedBall (0 : ℂ) 1)
  refine ⟨b * (c * (V * A + M)), fun ν h z hz ↦ ?_⟩
  have hz' := mem_closedBall_zero_iff.1 hz
  have hlog := (hM z hz).1.abs
  have hconst : IntegrableOn (fun _ : ℂ ↦ A) (closedBall (0 : ℂ) 1) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hbound : ∫ ζ in closedBall (0 : ℂ) 1, kernelBound s (ζ - z) ≤ c * (V * A + M) := by
    unfold kernelBound
    rw [integral_const_mul, integral_add hconst hlog, setIntegral_const, smul_eq_mul, ← hc]
    have : 0 < 1 - s := by linarith
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hM z hz).2) (by positivity)
  rw [discPotential_eq h]
  refine (integrable_and_norm_le h measurable_discPotentialKernel.of_uncurry_left
    (integrableOn_kernel_mul hs hz')).2.trans (mul_le_mul_of_nonneg_left ?_ b.coe_nonneg)
  refine le_trans ?_ hbound
  have hg := integrableOn_kernelBound s 1 z
  refine (integral_mono_ae (integrableOn_kernel_mul hs hz').abs
    (hg.mono_set ball_subset_closedBall) (ae_abs_kernel_mul_le hs hz')).trans ?_
  exact setIntegral_mono_set hg (.of_forall fun _ ↦ kernelBound_nonneg _ _)
    (Eventually.of_forall (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1)))

/-- The potentials of the measures of density at most `b` are equicontinuous at each point. -/
private theorem exists_nhdsWithin_abs_sub_le (b : ℝ≥0) {s : ℝ} (hs : s < 1) {z₀ : ℂ}
    (hz₀ : ‖z₀‖ ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[closedBall 0 s] z₀, ∀ ν : Measure ℂ, ν ≤ b • hyperbolicArea →
      |discPotential ν z - discPotential ν z₀| ≤ ε := by
  have h1 := ((tendsto_integral_abs_kernel_sub hs hz₀).const_mul (b : ℝ))
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const hε, self_mem_nhdsWithin] with z hz hzs ν h
  exact (abs_discPotential_sub_le h hs (mem_closedBall_zero_iff.1 hzs) hz₀).trans hz

/-- The potential of a measure of bounded density is a continuous subharmonic weight on the disc,
with this measure. -/
theorem isSubharmonicWeight_discPotential (h : ν ≤ b • hyperbolicArea) :
    IsSubharmonicWeight (ball 0 1) (discPotential ν) ν := by
  refine ⟨fun z₀ hz₀ ↦ ContinuousAt.continuousWithinAt ?_,
    fun K hK hKc ↦ measure_lt_top_of_le h hK hKc, measure_compl_ball_of_le h,
    fun χ hχ hc hs ↦ ?_⟩
  · have hz₀1 := mem_ball_zero_iff.1 hz₀
    obtain ⟨s, h1, h2⟩ := exists_between hz₀1
    have hmem : closedBall (0 : ℂ) s ∈ 𝓝 z₀ :=
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)) ball_subset_closedBall
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h3 := exists_nhdsWithin_abs_sub_le b h2 h1.le (half_pos hε)
    rw [nhdsWithin_eq_nhds.2 hmem] at h3
    filter_upwards [h3] with z hz
    exact (hz ν h).trans_lt (half_lt_self hε)
  · have hfin : ∫⁻ ζ in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ 2) ∂ν < ∞ := by
      refine (setLIntegral_le_lintegral _ _).trans_lt ((lintegral_le_of_le h _).trans_lt ?_)
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
      refine (setLIntegral_mono (g := fun _ ↦ 1) measurable_const fun ζ hζ ↦ ?_).trans_lt
        (by simp)
      have := (one_sub_sq_pos hζ).ne'
      rw [← ENNReal.ofReal_mul (areaWeight_nonneg ζ), areaWeight, ← mul_pow,
        inv_mul_cancel₀ this, one_pow, ENNReal.ofReal_one]
    rw [integral_discPotential_mul_laplacian hfin (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hc hs]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [mem_ae_iff.2 (measure_compl_ball_of_le h)] with x hx h'
    exact (h' hx).elim

/-! ### Vague limits -/

/-- An upper bound for the hyperbolic density passes to vague limits which are carried by the
disc and finite on its compact subsets. -/
theorem le_smul_hyperbolicArea_of_vagueDisc {ν : ℕ → Measure ℂ} {ν' : Measure ℂ}
    (h : ∀ n, ν n ≤ b • hyperbolicArea) (hlim : VagueDisc ν ν') (h0 : ν' (ball 0 1)ᶜ = 0)
    (hfin : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ν' K < ∞) : ν' ≤ b • hyperbolicArea := by
  set A : Measure ℂ := b • hyperbolicArea
  have hAfin : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → A K < ∞ := fun K hK hKc ↦
    measure_lt_top_of_le le_rfl hK hKc
  -- open sets with compact closure in the disc
  have hopen : ∀ r < (1 : ℝ), ∀ U : Set ℂ, IsOpen U → U ⊆ ball 0 r → ν' U ≤ A U := by
    intro r hr U hU hUr
    have hrD : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
    have : IsFiniteMeasure (ν'.restrict U) := isFiniteMeasure_restrict.2
      ((measure_mono (hUr.trans ball_subset_closedBall)).trans_lt
        (hfin _ hrD (isCompact_closedBall _ _))).ne
    rw [← Measure.restrict_apply_self ν' U, hU.measure_eq_iSup_isCompact (ν'.restrict U)]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦
      (Measure.restrict_apply_le U K).trans ?_
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_continuous_one_zero_of_isCompact hK
      hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hKU)
    have hsupp : tsupport χ ⊆ closedBall 0 r := by
      refine closure_minimal (fun x hx ↦ ball_subset_closedBall (hUr ?_)) isClosed_closedBall
      by_contra h'
      exact hx (h2 h')
    have hsD : tsupport χ ⊆ ball 0 1 := hsupp.trans hrD
    have hint : ∀ m : Measure ℂ, m (closedBall 0 r) < ∞ → Integrable χ m := fun m hm ↦
      χ.continuous.integrable_of_measure_tsupport_lt_top h3 ((measure_mono hsupp).trans_lt hm)
    have hAr := hAfin _ hrD (isCompact_closedBall (0 : ℂ) r)
    have hle : ∀ n, ∫ x, χ x ∂ν n ≤ (A U).toReal := by
      intro n
      have hAU : A U < ∞ := (measure_mono (hUr.trans ball_subset_closedBall)).trans_lt hAr
      refine (integral_mono_measure (h n) (.of_forall fun x ↦ (h4 x).1) (hint A hAr)).trans ?_
      have : ∫ x, χ x ∂A ≤ ∫ x, U.indicator 1 x ∂A := by
        refine integral_mono (hint A hAr)
          ((integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hAU.ne))
          fun x ↦ ?_
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx]
          exact (h4 x).2
        · rw [indicator_of_notMem hx, h2 hx]
          rfl
      exact this.trans_eq (integral_indicator_one hU.measurableSet)
    have h5 := le_of_tendsto' (hlim χ χ.continuous h3 hsD) hle
    have h6 : ν' K ≤ ENNReal.ofReal (∫ x, χ x ∂ν') := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (hint ν' (hfin _ hrD (isCompact_closedBall _ _))) (.of_forall fun x ↦ (h4 x).1)]
      rw [← setLIntegral_one]
      refine (setLIntegral_mono' hK.measurableSet fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [h1 hx]
      simp
    refine h6.trans ((ENNReal.ofReal_le_ofReal h5).trans ?_)
    exact ENNReal.ofReal_toReal_le
  -- all measurable subsets of a smaller disc
  have hball : ∀ r < (1 : ℝ), ν'.restrict (ball 0 r) ≤ A.restrict (ball 0 r) := by
    intro r hr
    have hrD : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
    have : IsFiniteMeasure (ν'.restrict (ball (0 : ℂ) r)) := isFiniteMeasure_restrict.2
      ((measure_mono ball_subset_closedBall).trans_lt
        (hfin _ hrD (isCompact_closedBall _ _))).ne
    have : IsFiniteMeasure (A.restrict (ball (0 : ℂ) r)) := isFiniteMeasure_restrict.2
      ((measure_mono ball_subset_closedBall).trans_lt
        (hAfin _ hrD (isCompact_closedBall _ _))).ne
    refine Measure.le_iff.2 fun E _ ↦ ?_
    rw [E.measure_eq_iInf_isOpen (A.restrict (ball 0 r))]
    refine le_iInf₂ fun U hEU ↦ le_iInf fun hU ↦ ?_
    refine (measure_mono hEU).trans ?_
    rw [Measure.restrict_apply hU.measurableSet, Measure.restrict_apply hU.measurableSet]
    exact hopen r hr _ (hU.inter isOpen_ball) inter_subset_right
  have hD : ν'.restrict (ball 0 1) ≤ A.restrict (ball 0 1) := by
    obtain ⟨r, hrm, hr1, hr⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
    have hU : ⋃ n, ball (0 : ℂ) (r n) = ball 0 1 := by
      refine subset_antisymm (iUnion_subset fun n ↦ ball_subset_ball (hr1 n).2.le) fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := (hr.eventually_const_lt (mem_ball_zero_iff.1 hx)).exists
      exact mem_iUnion.2 ⟨n, mem_ball_zero_iff.2 hn⟩
    refine Measure.le_iff.2 fun E hE ↦ ?_
    have hdir : Directed (· ⊆ ·) fun n ↦ E ∩ ball (0 : ℂ) (r n) :=
      Monotone.directed_le fun m n hmn ↦
        inter_subset_inter_right E (ball_subset_ball (hrm.monotone hmn))
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE, ← hU, inter_iUnion,
      hdir.measure_iUnion, hdir.measure_iUnion]
    refine iSup_mono fun n ↦ ?_
    have := hball (r n) (hr1 n).2 E
    rwa [Measure.restrict_apply hE, Measure.restrict_apply hE] at this
  have h1 : ν'.restrict (ball 0 1) = ν' := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h0)
  rw [h1] at hD
  exact hD.trans Measure.restrict_le_self

/-- The potentials of measures of density at most `b` which converge vaguely converge uniformly
on the discs `‖z‖ ≤ s < 1`. -/
theorem tendstoUniformlyOn_discPotential {ν : ℕ → Measure ℂ} {ν' : Measure ℂ}
    (h : ∀ n, ν n ≤ b • hyperbolicArea) (hlim : VagueDisc ν ν') (h0 : ν' (ball 0 1)ᶜ = 0)
    (hfin : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ν' K < ∞) {s : ℝ} (hs : s < 1) :
    TendstoUniformlyOn (fun n ↦ discPotential (ν n)) (discPotential ν') atTop
      (closedBall 0 s) := by
  have h' := le_smul_hyperbolicArea_of_vagueDisc h hlim h0 hfin
  -- convergence at each point
  have hpt : ∀ z : ℂ, ‖z‖ ≤ s →
      Tendsto (fun n ↦ discPotential (ν n) z) atTop (𝓝 (discPotential ν' z)) := by
    intro z hz
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η : ℝ := ε / (3 * (b + 1))
    have hη0 : 0 < η := by positivity
    have hbη : (b : ℝ) * η < ε / 3 := by
      have h1 : η * (3 * (b + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith
    set F : ℂ → ℝ := (ball (0 : ℂ) 1).indicator
      (fun ζ ↦ discPotentialKernel z ζ * areaWeight ζ)
    have hF : Integrable F :=
      (integrable_indicator_iff measurableSet_ball).2 (integrableOn_kernel_mul hs hz)
    -- a smaller disc and a continuous approximation
    obtain ⟨ψ, hψc, hψε, hψ, hψi⟩ := hF.exists_hasCompactSupport_integral_sub_le
      (show 0 < η / 2 by positivity)
    obtain ⟨t, ht1, htF⟩ : ∃ t < (1 : ℝ), ∫ ζ, ‖F ζ - (closedBall (0 : ℂ) t).indicator F ζ‖ <
        η / 2 := by
      obtain ⟨r, -, hr1, hr⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
      have h1 : Tendsto (fun n ↦ ∫ ζ, ‖F ζ - (closedBall (0 : ℂ) (r n)).indicator F ζ‖)
          atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun ζ ↦ ‖F ζ‖) (fun n ↦ ?_)
          hF.norm (fun n ↦ .of_forall fun ζ ↦ ?_) (.of_forall fun ζ ↦ ?_)
        · exact (hF.sub (hF.indicator measurableSet_closedBall)).norm.aestronglyMeasurable
        · rw [norm_norm]
          by_cases hζ : ζ ∈ closedBall (0 : ℂ) (r n)
          · simp [indicator_of_mem hζ]
          · simp [indicator_of_notMem hζ]
        · by_cases hζ : ζ ∈ ball (0 : ℂ) 1
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [hr.eventually_const_lt (mem_ball_zero_iff.1 hζ)] with n hn
            rw [indicator_of_mem (mem_closedBall_zero_iff.2 hn.le), sub_self, norm_zero]
          · have : F ζ = 0 := indicator_of_notMem hζ _
            have e : ∀ n, (closedBall (0 : ℂ) (r n)).indicator F ζ = 0 := fun n ↦
              indicator_apply_eq_zero.2 fun _ ↦ this
            simp [e, this]
      rw [integral_zero] at h1
      obtain ⟨n, hn⟩ := (h1.eventually_lt_const (show 0 < η / 2 by positivity)).exists
      exact ⟨r n, (hr1 n).2, hn⟩
    -- cut the approximation off
    obtain ⟨t', htt', ht'1⟩ := exists_between (max_lt ht1 (zero_lt_one' ℝ))
    obtain ⟨θ, θ1, θ2, -, θ4⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_closedBall (0 : ℂ) t) (isOpen_ball (x := (0 : ℂ)) (ε := t')).isClosed_compl
      (disjoint_compl_right_iff_subset.2
        (closedBall_subset_ball ((le_max_left _ _).trans_lt htt')))
    set χ : ℂ → ℝ := fun ζ ↦ θ ζ * ψ ζ * (1 - ‖ζ‖ ^ 2) ^ 2 with hχ
    have hχc : Continuous χ := by
      have := θ.continuous
      fun_prop
    have hχs : tsupport χ ⊆ closedBall 0 t' := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
      by_contra h'
      have : θ x = 0 := θ2 fun h'' ↦ h' (ball_subset_closedBall h'')
      exact hx (by simp [hχ, this])
    have hχsD : tsupport χ ⊆ ball 0 1 := hχs.trans (closedBall_subset_ball ht'1)
    have hχcs : HasCompactSupport χ :=
      (isCompact_closedBall (0 : ℂ) t').of_isClosed_subset (isClosed_tsupport _) hχs
    -- the error of the approximation
    have herr : ∫ ζ in ball (0 : ℂ) 1,
        |discPotentialKernel z ζ * areaWeight ζ - χ ζ * areaWeight ζ| ≤ η := by
      have h1 : ∀ ζ ∈ ball (0 : ℂ) 1,
          |discPotentialKernel z ζ * areaWeight ζ - χ ζ * areaWeight ζ| ≤
            ‖F ζ - (closedBall (0 : ℂ) t).indicator F ζ‖ + ‖F ζ - ψ ζ‖ := by
        intro ζ hζ
        have hFζ : F ζ = discPotentialKernel z ζ * areaWeight ζ := indicator_of_mem hζ _
        have hχζ : χ ζ * areaWeight ζ = θ ζ * ψ ζ := by
          have := (one_sub_sq_pos hζ).ne'
          simp only [hχ, areaWeight]
          field_simp
        rw [hχζ, ← hFζ, ← Real.norm_eq_abs]
        by_cases hζt : ζ ∈ closedBall (0 : ℂ) t
        · have hθ : θ ζ = 1 := θ1 hζt
          rw [indicator_of_mem hζt, sub_self, norm_zero, zero_add, hθ, one_mul]
        · rw [indicator_of_notMem hζt, sub_zero]
          have e : F ζ - θ ζ * ψ ζ = (1 - θ ζ) * F ζ + θ ζ * (F ζ - ψ ζ) := by ring
          rw [e]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            refine mul_le_of_le_one_left (norm_nonneg _) ?_
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [(θ4 ζ).2], by linarith [(θ4 ζ).1]⟩
          · rw [norm_mul]
            refine mul_le_of_le_one_left (norm_nonneg _) ?_
            rw [Real.norm_of_nonneg (θ4 ζ).1]
            exact (θ4 ζ).2
      have i1 := (hF.sub (hF.indicator (measurableSet_closedBall (x := (0 : ℂ)) (ε := t)))).norm
      have i2 := (hF.sub hψi).norm
      have i3 : IntegrableOn (fun ζ ↦ |discPotentialKernel z ζ * areaWeight ζ -
          χ ζ * areaWeight ζ|) (ball 0 1) := by
        refine Integrable.mono' (i1.add i2).integrableOn ?_ ?_
        · refine ((measurable_kernel_mul z).sub (hχc.measurable.mul ?_)).abs.aestronglyMeasurable
          unfold areaWeight
          fun_prop
        · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
          rw [Real.norm_eq_abs, abs_abs]
          exact h1 ζ hζ
      refine (setIntegral_mono_on i3 (i1.add i2).integrableOn measurableSet_ball h1).trans ?_
      refine (setIntegral_le_integral (i1.add i2)
        (.of_forall fun ζ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
      have h2 := integral_add i1 i2
      simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢
      rw [h2]
      linarith
    have hχi : IntegrableOn (fun ζ ↦ χ ζ * areaWeight ζ) (ball 0 1) := by
      have e : EqOn (fun ζ ↦ θ ζ * ψ ζ) (fun ζ ↦ χ ζ * areaWeight ζ) (ball 0 1) := by
        intro ζ hζ
        have := (one_sub_sq_pos hζ).ne'
        simp only [hχ, areaWeight]
        field_simp
      refine IntegrableOn.congr_fun ?_ e measurableSet_ball
      exact (Continuous.integrable_of_hasCompactSupport (θ.continuous.mul hψ)
        hψc.mul_left).integrableOn
    have happ : ∀ m : Measure ℂ, m ≤ b • hyperbolicArea →
        |discPotential m z - ∫ ζ, χ ζ ∂m| ≤ ε / 3 := by
      intro m hm
      have hmχ := (integrable_and_norm_le hm hχc.measurable hχi).1
      rw [discPotential_eq hm, ← integral_sub (integrable_kernel hm hs hz) hmχ]
      have hsub : IntegrableOn
          (fun ζ ↦ (discPotentialKernel z ζ - χ ζ) * areaWeight ζ) (ball 0 1) := by
        simp_rw [sub_mul]
        exact (integrableOn_kernel_mul hs hz).sub hχi
      refine (integrable_and_norm_le hm (f := fun ζ ↦ discPotentialKernel z ζ - χ ζ)
        (measurable_discPotentialKernel.of_uncurry_left.sub hχc.measurable) hsub).2.trans ?_
      simp_rw [sub_mul]
      exact (mul_le_mul_of_nonneg_left herr b.coe_nonneg).trans hbη.le
    have h1 := Metric.tendsto_nhds.1 (hlim χ hχc hχcs hχsD) (ε / 3) (by positivity)
    filter_upwards [h1] with n hn
    have a := happ (ν n) (h n)
    have c := happ ν' h'
    rw [Real.dist_eq] at hn ⊢
    have t1 := abs_sub_le (discPotential (ν n) z) (∫ ζ, χ ζ ∂ν n) (discPotential ν' z)
    have t2 := abs_sub_le (∫ ζ, χ ζ ∂ν n) (∫ ζ, χ ζ ∂ν') (discPotential ν' z)
    rw [abs_sub_comm (∫ ζ, χ ζ ∂ν')] at t2
    linarith
  -- uniformity, by equicontinuity and compactness
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine (isCompact_closedBall (0 : ℂ) s).induction_on
    (p := fun t ↦ ∀ᶠ n in atTop, ∀ z ∈ t, dist (discPotential ν' z) (discPotential (ν n) z) < ε)
    (by simp) (fun t t' htt' ht' ↦ ht'.mono fun n hn z hz ↦ hn z (htt' hz))
    (fun t t' ht ht' ↦ (ht.and ht').mono fun n hn z hz ↦ hz.elim (hn.1 z) (hn.2 z))
    fun z₀ hz₀ ↦ ?_
  have hz₀' := mem_closedBall_zero_iff.1 hz₀
  refine ⟨_, exists_nhdsWithin_abs_sub_le b hs hz₀' (show 0 < ε / 4 by positivity), ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 (hpt z₀ hz₀') (ε / 4) (by positivity)] with n hn z hz
  have a := hz (ν n) (h n)
  have c := hz ν' h'
  rw [Real.dist_eq] at hn ⊢
  have t1 := abs_sub_le (discPotential ν' z) (discPotential ν' z₀) (discPotential (ν n) z)
  have t2 := abs_sub_le (discPotential ν' z₀) (discPotential (ν n) z₀) (discPotential (ν n) z)
  rw [abs_sub_comm (discPotential ν' z₀) (discPotential (ν n) z₀)] at t2
  rw [abs_sub_comm (discPotential (ν n) z₀) (discPotential (ν n) z)] at t2
  linarith

end FRS
