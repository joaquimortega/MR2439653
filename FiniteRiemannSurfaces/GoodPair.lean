/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Extension
public import FiniteRiemannSurfaces.Blaschke
public import FiniteRiemannSurfaces.Dbar.DiscForm

/-!
# The hypotheses on the surface and the weight (blueprint M10, D5)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- A surface and a weight for which Theorem 6 and its consequences hold. -/
structure IsGoodPair (S : FiniteSurface X) (φ : X → ℝ) (μ : Measure X) : Prop where
  isCompact_closure : IsCompact (closure S.carrier)
  hasFunction : HasFunction (closure S.carrier)
  weight : IsWeight S.carrier φ μ
  bounded : HasBoundedLaplacian S.carrier μ
  compactDbar : HasCompactDbar S.carrier
  blaschke : HasBlaschke S.carrier

/-- The unit disc has bounded solutions for data with compact support: Cauchy transform. -/
private theorem hasCompactDbar_ball : HasCompactDbar (ball (0 : ℂ) 1) := by
  classical
  intro K hKD hK
  obtain ⟨r, hr, hKr⟩ : ∃ r < (1 : ℝ), 0 ≤ r ∧ K ⊆ closedBall 0 r := by
    obtain ⟨d, hd0, hd⟩ := hK.exists_forall_le' (a := (0 : ℝ)) (f := fun z : ℂ ↦ 1 - ‖z‖)
      (continuousOn_const.sub continuous_norm.continuousOn)
      (fun z hz ↦ sub_pos.2 (mem_ball_zero_iff.1 (hKD hz)))
    refine ⟨max 0 (1 - d), max_lt one_pos (by linarith), le_max_left _ _, fun z hz ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    exact le_max_of_le_right (by linarith [hd z hz])
  obtain ⟨hr0, hKr⟩ := hKr
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  refine ⟨8 / (1 - r ^ 2), (div_pos (by norm_num) h1r).le,
    fun ω hω h0 B hB hlen ↦ ?_⟩
  set g := ω.coeff (OpenPartialHomeomorph.refl ℂ) with hg
  have hg0 : ∀ z ∈ ball (0 : ℂ) 1, z ∉ K → g z = 0 := fun z hz hzK ↦
    h0 _ refl_mem_charts z ⟨mem_univ _, hz⟩ hzK
  set β : ℂ → ℂ := (ball (0 : ℂ) 1).indicator g with hβ
  have hβs : ContDiff ℝ (⊤ : ℕ∞) β := by
    exact (contDiff_indicator_of_compact isOpen_ball (contDiffOn_coeff_refl hω) hK hKD
      hg0).1
  have hsupp : Function.support β ⊆ closedBall 0 r := fun z hz ↦ by
    obtain ⟨hz1, hz2⟩ : z ∈ ball (0 : ℂ) 1 ∧ g z ≠ 0 := by
      simpa only [hβ, Function.mem_support, indicator_apply_ne_zero, mem_inter_iff] using hz
    exact hKr (by_contra fun h ↦ hz2 (hg0 z hz1 h))
  have hβc : HasCompactSupport β := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) r) hsupp
  have hβM : ∀ z, ‖β z‖ ≤ 2 * B / (1 - r ^ 2) := by
    intro z
    by_cases hz : β z = 0
    · rw [hz, norm_zero]
      exact div_nonneg (mul_nonneg two_pos.le hB) h1r.le
    have hzr : ‖z‖ ≤ r := by simpa using hsupp hz
    have hz1 : ‖z‖ < 1 := hzr.trans_lt hr
    have h2 : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzr 2
    have h3 := hlen z (mem_ball_zero_iff.2 hz1)
    rw [length_ball ω hz1, ← hg, ENNReal.ofReal_le_ofReal_iff hB] at h3
    rw [hβ, indicator_of_mem (mem_ball_zero_iff.2 hz1), le_div_iff₀ h1r]
    have h4 : ‖g z‖ * (1 - r ^ 2) ≤ ‖g z‖ * (1 - ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    linarith
  set u := TauCeti.cauchyTransform β with hu
  have hus : ContDiff ℝ (⊤ : ℕ∞) u := hβc.contDiff_cauchyTransform hβs
  refine ⟨u, contMDiffOn_iff_contDiffOn.2 hus.contDiffOn,
    isDbarSol_ball hus.contDiffOn fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hu, dbar_cauchyTransform (hβs.of_le (by exact_mod_cast le_top)) hβc, hβ,
      indicator_of_mem hz]
  · have h := norm_cauchyTransform_le_of_support_subset (R := 1) (w := z) hr0
      (.of_forall hβM) hsupp (ball_subset_closedBall hz)
    refine h.trans ?_
    rw [show 8 / (1 - r ^ 2) * B = 2 * (2 * B / (1 - r ^ 2)) * 2 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg two_pos.le (div_nonneg (mul_nonneg two_pos.le hB) h1r.le))

/-- The unit disc has Blaschke functions: the disc involutions. -/
private theorem hasBlaschke_ball : HasBlaschke (ball (0 : ℂ) 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  refine ⟨discInvolution z, (differentiableOn_discInvolution hz1).mdifferentiableOn,
    discInvolution_self z, ⟨1, fun x hx ↦ (mem_ball_zero_iff.1
      (mapsTo_discInvolution hz1 hx)).le⟩, fun ε hε ↦ ⟨Real.tanh (ε / 2), ?_, fun w hw h ↦ ?_⟩⟩
  · have := Real.tanh_strictMono (half_pos hε)
    rwa [Real.tanh_zero] at this
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  rw [hypEDist_ball_zero_one hz1 hw1, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg _ _))] at h
  have hρ : TauCeti.pseudoHyperbolicExpr w z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le neg_one_lt_zero (TauCeti.pseudoHyperbolicExpr_nonneg _ _),
      TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1 hz1⟩
  rw [norm_discInvolution, ← Real.tanh_artanh hρ, ← TauCeti.hyperbolicDist_def,
    TauCeti.hyperbolicDist_comm]
  exact Real.tanh_strictMono.monotone (by linarith)

/-- M10, D4: the unit disc with a weight of bounded Laplacian is a good pair. -/
theorem isGoodPair_unitDisc {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsDiscWeight φ μ) : IsGoodPair (unitDisc ρ hρ) φ μ := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hrefl : ∀ e ∈ atlas ℂ ℂ, e = OpenPartialHomeomorph.refl ℂ := fun e he ↦
    chartedSpaceSelf_atlas.1 he
  have hmap : ∀ m : Measure ℂ,
      (m.restrict (OpenPartialHomeomorph.refl ℂ).source).map (OpenPartialHomeomorph.refl ℂ)
        = m := fun m ↦ by
    simp [Measure.restrict_univ]
  refine ⟨?_, ?_, ⟨h.weight.measure_compl, fun e he ↦ ?_⟩, ?_, hasCompactDbar_ball,
    hasBlaschke_ball⟩
  · change IsCompact (closure (ball (0 : ℂ) 1))
    rw [hcl]
    exact isCompact_closedBall _ _
  · change HasFunction (closure (ball (0 : ℂ) 1))
    rw [hcl]
    exact hasFunction_closedBall
  · obtain rfl := hrefl e he
    change IsSubharmonicWeight (univ ∩ ball (0 : ℂ) 1) φ _
    rw [univ_inter, hmap]
    exact h.weight
  · obtain ⟨a, b, ha, hl, hu⟩ := h.bounds
    have hb : 0 < b := by
      by_contra hb
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hb), zero_smul] at hu
      have h0 : ENNReal.ofReal a • hyperbolicArea = 0 :=
        le_antisymm (hl.trans hu) (Measure.zero_le _)
      have h1 : hyperbolicArea (ball (0 : ℂ) 1) = 0 := by
        have := congrArg (fun m : Measure ℂ ↦ m (ball 0 1)) h0
        simpa [ha.not_ge] using this
      rw [hyperbolicArea, withDensity_apply _ measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball, inter_self,
        lintegral_eq_zero_iff (by fun_prop)] at h1
      have h2 : ∀ᵐ _z ∂volume.restrict (ball (0 : ℂ) 1), False := by
        filter_upwards [h1, ae_restrict_mem measurableSet_ball] with z hz hzm
        have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.1 hzm]
        exact (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < (1 - ‖z‖ ^ 2)⁻¹ ^ 2)).ne' hz
      rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h2
      exact (measure_ball_pos volume (0 : ℂ) one_pos).ne' h2
    refine ⟨(a / 4).toNNReal, (b / 4).toNNReal, Real.toNNReal_pos.2 (by positivity),
      fun e he ↦ ?_⟩
    obtain rfl := hrefl e he
    have hA : ((volume.restrict (univ ∩ ball (0 : ℂ) 1)).withDensity fun ζ ↦
        hypDensity (ball (0 : ℂ) 1) (OpenPartialHomeomorph.refl ℂ) ζ ^ 2)
        = (4 : ℝ≥0∞) • hyperbolicArea := by
      rw [univ_inter, hyperbolicArea, ← withDensity_smul' _ _ (by norm_num)]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [hypDensity_ball_zero_one hz1, Pi.smul_apply, smul_eq_mul,
        ← ENNReal.ofReal_pow (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have h4 : ∀ t : ℝ, 0 ≤ t → (t / 4).toNNReal • ((4 : ℝ≥0∞) • hyperbolicArea)
        = ENNReal.ofReal t • hyperbolicArea := fun t ht ↦ by
      rw [show ∀ m : Measure ℂ, (t / 4).toNNReal • m = ENNReal.ofReal (t / 4) • m from
        fun _ ↦ rfl, smul_smul, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
        ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ t four_ne_zero]
    change (a / 4).toNNReal • ((volume.restrict (univ ∩ ball (0 : ℂ) 1)).withDensity fun ζ ↦
        hypDensity (ball (0 : ℂ) 1) (OpenPartialHomeomorph.refl ℂ) ζ ^ 2) ≤ _ ∧ _
    rw [hA, hmap, h4 a ha.le]
    refine ⟨hl, ?_⟩
    change _ ≤ (b / 4).toNNReal • ((volume.restrict (univ ∩ ball (0 : ℂ) 1)).withDensity fun ζ ↦
        hypDensity (ball (0 : ℂ) 1) (OpenPartialHomeomorph.refl ℂ) ζ ^ 2)
    rw [hA, h4 b hb.le]
    exact hu

/-- On a compact Riemann surface every weight with bounded Laplacian is admissible. -/
theorem isGoodPair_of_compact [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {S : FiniteSurface X} {φ : X → ℝ} {μ : Measure X} (hw : IsWeight S.carrier φ μ)
    (hb : HasBoundedLaplacian S.carrier μ) : IsGoodPair S φ μ := by
  obtain ⟨p, hp⟩ := S.exists_notMem_closure
  have hne : closure S.carrier ≠ univ := fun h ↦ hp (h ▸ mem_univ p)
  exact ⟨isClosed_closure.isCompact, hasFunction_of_closure_ne_univ hne, hw, hb,
    hasCompactDbar S.isOpen_carrier hne, S.hasBlaschke⟩

end FRS
