/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Zoom.Basic

/-!
# Zooms: compact control, shrinking, densities, measures and points (blueprint M12, C3 (c)-(g))
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

open Zoom

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
  [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {S : FiniteSurface X} {φ : X → ℝ} {μ : Measure X}
  {Λ : Set X} {z : ℕ → X} {r : ℕ → ℝ} {e : ℕ → OpenPartialHomeomorph X ℂ}

omit [MeasurableSpace X] in
/-- A uniformly separated set has finitely many points in a compact subset of the surface. -/
private theorem finite_inter_of_isUniformlySeparated (hH : HasFunction (closure S.carrier))
    (hs : IsUniformlySeparated S.carrier Λ) {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier) :
    (Λ ∩ K).Finite := by
  obtain ⟨ε, hε, hsep⟩ := hs
  have hopen : ∀ x, IsOpen (hypDisc S.carrier x (ε / 2)) := fun x ↦
    isOpen_hypDisc S.isOpen_carrier hH x _
  have hcov : K ⊆ ⋃ x ∈ K, hypDisc S.carrier x (ε / 2) := fun x hx ↦
    mem_biUnion hx ⟨hKS hx, by rw [hypEDist_self]; exact ENNReal.ofReal_pos.2 (half_pos hε)⟩
  obtain ⟨F, -, hF, hcovF⟩ := hK.elim_finite_subcover_image (fun x _ ↦ hopen x) hcov
  have hsub : Λ ∩ K ⊆ ⋃ x ∈ F, Λ ∩ hypDisc S.carrier x (ε / 2) := fun y hy ↦ by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcovF hy.2)
    exact mem_biUnion hx ⟨hy.1, hxy⟩
  refine (hF.biUnion fun x _ ↦ Set.Subsingleton.finite ?_).subset hsub
  rintro a ⟨haΛ, _, ha⟩ b ⟨hbΛ, hbS, hb⟩
  by_contra hab
  have hlt : hypEDist S.carrier a b < ENNReal.ofReal ε := by
    refine (hypEDist_triangle a x b).trans_lt ?_
    rw [hypEDist_comm (p := a)]
    refine (ENNReal.add_lt_add ha hb).trans_eq ?_
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  refine (hsep haΛ hbΛ hab).le_bot ⟨⟨hbS, hlt⟩, ⟨hbS, ?_⟩⟩
  rw [hypEDist_self]
  exact ENNReal.ofReal_pos.2 hε

/-! ### C3 (c): compact control -/

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- A hyperbolic disc of fixed radius around `z n` is seen by the zoom in a fixed compact disc. -/
theorem IsZoom.exists_hypDisc_subset_image (hc : IsCompact (closure S.carrier))
    (hH : HasFunction (closure S.carrier))
    (he : IsZoom S.carrier z r e) (hz : Escapes S.carrier z) (R : ℝ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, ball 0 s ⊆ (e n).target ∧
      hypDisc S.carrier (z n) R ⊆ (e n).symm '' ball 0 s := by
  set R₁ := max R 1
  have hR1 : (1 : ℝ) ≤ R₁ := le_max_right _ _
  set ε : ℝ := 1 / (4 * R₁) with hε
  have hε0 : 0 < ε := by positivity
  have hkey : (1 + ε) * R₁ < (R₁ + 1) / (1 + ε) := by
    have h4 : ε * R₁ = 1 / 4 := by
      rw [hε]
      field_simp
    have h5 : ε ≤ 1 / 4 := h4 ▸ le_mul_of_one_le_right hε0.le hR1
    have h6 : (1 + ε) * R₁ * (1 + ε) = R₁ + 1 / 2 + ε / 4 := by
      linear_combination (2 + ε) * h4
    rw [lt_div_iff₀ (by positivity), h6]
    linarith
  set σ := Real.tanh ((R₁ + 1) / (1 + ε) / 2)
  set τ := Real.tanh ((1 + ε) * R₁ / 2)
  have hτσ : τ < σ := Real.tanh_strictMono (by linarith)
  have hτ0 : 0 < τ := by
    have := Real.tanh_strictMono (show (0 : ℝ) < (1 + ε) * R₁ / 2 by positivity)
    rwa [Real.tanh_zero] at this
  have hσ0 : 0 < σ := hτ0.trans hτσ
  have hσ1 : σ < 1 := Real.tanh_lt_one _
  have hs1 : τ / σ < 1 := (div_lt_one hσ0).2 hτσ
  have : 0 < τ / σ := div_pos hτ0 hσ0
  set s := (1 + τ / σ) / 2 with hs
  have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  refine ⟨s, hsI, ?_⟩
  choose t ht h using fun i ↦
    S.hypDisc_collar hH i (R := R₁ + 1) (by positivity) hε0 one_pos
  filter_upwards [S.eventually_mem_funnel hc hz fun i ↦ (ht i).2,
    he.hypDisc_subset (R₁ + 1), he.tendsto_radius.eventually (eventually_gt_nhds hsI.2)]
    with n ⟨i, hi⟩ hsrc hrn
  have htar : ball (0 : ℂ) s ⊆ (e n).target := by
    rw [he.target_eq]
    exact ball_subset_ball hrn.le
  refine ⟨htar, fun x hx ↦ ?_⟩
  set a := S.collar i (z n) with ha
  have ha1 : ‖a‖ < 1 := hi.2.2
  obtain ⟨hsubb, hin, -, -⟩ := h i (z n) hi (R₁ + 1) ⟨by positivity, le_rfl⟩
  obtain ⟨-, -, hout, -⟩ := h i (z n) hi R₁ ⟨by positivity, by linarith⟩
  -- the disc of `𝔻` with centre `a`, read in the zoom
  set H : ℂ → ℂ := fun w ↦ e n ((S.collar i).symm (discInvolution a (σ * w))) with hH'
  have hσw : ∀ w ∈ ball (0 : ℂ) 1, ‖(σ : ℂ) * w‖ < σ := fun w hw ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    exact mul_lt_of_lt_one_right hσ0 (mem_ball_zero_iff.1 hw)
  have hpre : ∀ w ∈ ball (0 : ℂ) 1, ‖discInvolution a (σ * w)‖ < 1 ∧
      S.inner i < ‖discInvolution a (σ * w)‖ ∧
      (S.collar i).symm (discInvolution a (σ * w)) ∈ (e n).source := by
    intro w hw
    have hw1 : ‖(σ : ℂ) * w‖ < 1 := (hσw w hw).trans hσ1
    have hb : ‖discInvolution a (σ * w)‖ < 1 := mem_ball_zero_iff.1
      (mapsTo_discInvolution ha1 (mem_ball_zero_iff.2 hw1))
    have hd : 2 * TauCeti.hyperbolicDist a (discInvolution a (σ * w)) < (R₁ + 1) / (1 + ε) := by
      have h2 := two_mul_hyperbolicDist_lt_iff ha1 hb (L := (R₁ + 1) / (1 + ε))
      rw [h2, discInvolution_discInvolution ha1 hw1.le]
      exact hσw w hw
    obtain ⟨y, hy, hye⟩ := hin ⟨hb, hd⟩
    have hyf := hsubb hy
    have hinn : S.inner i < ‖discInvolution a (σ * w)‖ := by
      rw [← hye]
      exact (S.norm_collar_mem hyf.1).1
    refine ⟨hb, hinn, ?_⟩
    rw [← hye, (S.collar i).left_inv hyf.1]
    exact hsrc hy
  have hHmaps : MapsTo H (ball 0 1) (closedBall 0 1) := fun w hw ↦ by
    have h1 := (e n).map_source (hpre w hw).2.2
    rw [he.target_eq] at h1
    exact ball_subset_closedBall (ball_subset_ball (he.mem_Ioc n).2 h1)
  have hHd : DifferentiableOn ℂ H (ball 0 1) := by
    have h1 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ discInvolution a (σ * w)) (ball 0 1) := by
      refine mdifferentiableOn_iff_differentiableOn.2 ?_
      exact (differentiableOn_discInvolution ha1).comp (by fun_prop) fun w hw ↦
        mem_ball_zero_iff.2 ((hσw w hw).trans hσ1)
    have h2 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (S.collar i).symm (S.collar i).target :=
      (contMDiffOn_symm_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn one_ne_zero
    have h3 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e n) (e n).source :=
      (contMDiffOn_of_mem_maximalAtlas (he.mem_maximalAtlas n)).mdifferentiableOn one_ne_zero
    refine mdifferentiableOn_iff_differentiableOn.1 (h3.comp (h2.comp h1 fun w hw ↦ ?_)
      fun w hw ↦ (hpre w hw).2.2)
    exact S.mem_collar_target (hpre w hw).2.1 (hpre w hw).1
  have hH0 : H 0 = 0 := by
    simp only [hH', mul_zero, discInvolution_zero_right, ha, (S.collar i).left_inv hi.1,
      he.apply_eq]
  -- a point of the hyperbolic disc
  have hxR : x ∈ hypDisc S.carrier (z n) R₁ :=
    ⟨hx.1, hx.2.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  have hxR' : x ∈ hypDisc S.carrier (z n) (R₁ + 1) :=
    ⟨hx.1, hxR.2.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have hxf := hsubb hxR'
  obtain ⟨hb1, hb2⟩ := hout ⟨x, hxR, rfl⟩
  set b := S.collar i x with hb
  set v := discInvolution a b with hv
  have hvτ : ‖v‖ < τ := (two_mul_hyperbolicDist_lt_iff ha1 hb1).1 hb2
  set w := v / σ with hw
  have hwn : ‖w‖ = ‖v‖ / σ := by
    rw [hw, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
  have hw1 : ‖w‖ < 1 := by
    rw [hwn, div_lt_one hσ0]
    exact hvτ.trans hτσ
  have hσv : (σ : ℂ) * w = v := mul_div_cancel₀ v (by exact_mod_cast hσ0.ne')
  have hHw : H w = e n x := by
    simp only [hH', hσv, hv]
    rw [discInvolution_discInvolution ha1 hb1.le, hb, (S.collar i).left_inv hxf.1]
  have hle : ‖e n x‖ ≤ ‖w‖ := by
    rw [← hHw]
    exact Complex.norm_le_norm_of_mapsTo_ball hHd hHmaps hH0 hw1
  refine ⟨e n x, mem_ball_zero_iff.2 (hle.trans_lt ?_), (e n).left_inv (hsrc hxR')⟩
  have : ‖w‖ < τ / σ := by
    rw [hwn]
    exact div_lt_div_of_pos_right hvτ hσ0
  linarith

omit [MeasurableSpace X] [T2Space X] [IsManifold 𝓘(ℂ) 1 X] in
/-- A fixed compact disc of the coordinate lies in a hyperbolic disc of fixed radius. -/
theorem IsZoom.exists_image_subset_hypDisc {V : Set X} (he : IsZoom V z r e) {s : ℝ}
    (hs : s < 1) : ∃ R : ℝ, ∀ᶠ n in atTop, ball 0 s ⊆ (e n).target ∧
      (e n).symm '' ball 0 s ⊆ hypDisc V (z n) R := by
  set s₀ := max s 0
  have hs₀1 : s₀ < 1 := max_lt hs one_pos
  have : 0 ≤ s₀ := le_max_right _ _
  set q := (1 + s₀) / 2 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by linarith
  have hsq : s₀ / q < 1 := (div_lt_one hq0).2 (by linarith)
  refine ⟨2 * Real.artanh q + 1, ?_⟩
  filter_upwards [he.tendsto_radius.eventually (eventually_gt_nhds hsq),
    he.tendsto_radius.eventually (eventually_gt_nhds hs₀1)] with n hn hn'
  have hr := (he.mem_Ioc n).1
  have htar : ball (0 : ℂ) s ⊆ (e n).target := by
    rw [he.target_eq]
    exact ball_subset_ball ((le_max_left _ _).trans hn'.le)
  refine ⟨htar, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hf : IsDisc V fun v ↦ (e n).symm (0 + (r n : ℂ) * v) := by
    refine isDisc_chart (he.mem_maximalAtlas n) hr fun ζ hζ ↦ ?_
    rw [← he.target_eq] at hζ
    exact ⟨hζ, he.source_subset n ((e n).map_target hζ)⟩
  have hwr : ‖w / r n‖ ≤ q := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]
    rw [div_lt_iff₀ hq0, mul_comm] at hn
    exact ((mem_ball_zero_iff.1 hw).le.trans (le_max_left _ _)).trans hn.le
  have hwr1 : w / r n ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hwr.trans_lt hq1)
  have h0 : (e n).symm (0 + (r n : ℂ) * 0) = z n := by
    rw [mul_zero, add_zero, ← he.apply_eq n, (e n).left_inv (he.mem_source n)]
  have h1 : (e n).symm (0 + (r n : ℂ) * (w / r n)) = (e n).symm w := by
    rw [zero_add, mul_div_cancel₀ w (by exact_mod_cast hr.ne')]
  refine ⟨h1 ▸ hf.2 hwr1, ?_⟩
  have hd := hypEDist_le_of_isDisc hf (mem_ball_self one_pos) hwr1
  rw [h0, h1] at hd
  refine hd.trans_lt ?_
  have h2 : TauCeti.hyperbolicDist 0 (w / r n) ≤ Real.artanh q := by
    rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_def, ← norm_discInvolution,
      discInvolution_zero_left, norm_neg]
    exact Real.strictMonoOn_artanh.monotoneOn
      ⟨by linarith [norm_nonneg (w / r n)], hwr.trans_lt hq1⟩ ⟨by linarith, hq1⟩ hwr
  have h3 : 0 ≤ Real.artanh q := Real.artanh_nonneg hq0.le
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-! ### C3 (d): shrinking -/

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- **Shrinking** the discs of a zoom gives a zoom. -/
theorem IsZoom.restrict (hc : IsCompact (closure S.carrier))
    (hH : HasFunction (closure S.carrier)) (he : IsZoom S.carrier z r e)
    (hz : Escapes S.carrier z) {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ∈ Ioc (0 : ℝ) (r n))
    (hρ1 : Tendsto ρ atTop (𝓝 1)) :
    IsZoom S.carrier z ρ (fun n ↦ zoomRestr (e n) (ρ n)) := by
  have heq : ∀ n, zoomRestr (e n) (ρ n) = (e n).restr ((e n).source ∩ e n ⁻¹' ball 0 (ρ n)) := by
    intro n
    have ho := (e n).isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := ρ n))
    refine OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
    rw [zoomRestr_source, OpenPartialHomeomorph.restr_source' _ _ ho, ← inter_assoc, inter_self]
  refine ⟨fun n ↦ ⟨(hρ n).1, (hρ n).2.trans (he.mem_Ioc n).2⟩, hρ1, fun n ↦ ?_,
    fun n ↦ inter_subset_left.trans (he.source_subset n),
    fun n ↦ zoomRestr_target (he.target_eq n) (hρ n).2, fun n ↦ ?_, fun n ↦ he.apply_eq n,
    fun R ↦ ?_⟩
  · rw [heq]
    exact restr_mem_maximalAtlas _ (he.mem_maximalAtlas n)
      ((e n).isOpen_inter_preimage isOpen_ball)
  · refine ⟨he.mem_source n, ?_⟩
    change e n (z n) ∈ ball (0 : ℂ) (ρ n)
    rw [he.apply_eq]
    exact mem_ball_self (hρ n).1
  · obtain ⟨s, hs, h⟩ := he.exists_hypDisc_subset_image hc hH hz R
    filter_upwards [h, hρ1.eventually (eventually_gt_nhds hs.2)] with n hn hρn x hx
    obtain ⟨w, hw, rfl⟩ := hn.2 hx
    have hwt := hn.1 hw
    refine ⟨(e n).map_target hwt, ?_⟩
    change e n ((e n).symm w) ∈ ball (0 : ℂ) (ρ n)
    rw [(e n).right_inv hwt]
    exact ball_subset_ball hρn.le hw

/-! ### C3 (e): densities -/

omit [MeasurableSpace X] [T2Space X] [IsManifold 𝓘(ℂ) 1 X] in
/-- In a chart onto the disc of radius `ρ` the density of `V` is at most that of the disc. -/
theorem hypDensity_symm_le {V : Set X} {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hsub : e.source ⊆ V) {ρ : ℝ}
    (htar : e.target = ball 0 ρ) {w : ℂ} (hw : ‖w‖ < ρ) :
    hypDensity V e (e.symm w) ≤ ENNReal.ofReal (2 * ρ / (ρ ^ 2 - ‖w‖ ^ 2)) := by
  have hρ : 0 < ρ := (norm_nonneg w).trans_lt hw
  set a : ℂ := w / ρ with ha
  have han : ‖a‖ = ‖w‖ / ρ := by rw [ha, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have ha1 : ‖a‖ < 1 := by rwa [han, div_lt_one hρ]
  set m : ℂ → ℂ := fun v ↦ ρ * discInvolution a v with hm
  have hmaps : ∀ v ∈ ball (0 : ℂ) 1, m v ∈ e.target := fun v hv ↦ by
    have h1 := mem_ball_zero_iff.1 (mapsTo_discInvolution ha1 hv)
    rw [htar, mem_ball_zero_iff, hm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ h1
  have hf : IsDisc V (e.symm ∘ m) := by
    refine ⟨?_, fun v hv ↦ hsub (e.map_target (hmaps v hv))⟩
    have h1 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) m (ball 0 1) :=
      mdifferentiableOn_iff_differentiableOn.2 ((differentiableOn_discInvolution ha1).const_mul _)
    exact ((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero).comp h1 hmaps
  have hm0 : m 0 = w := by
    rw [hm]
    simp only [discInvolution_zero_right, ha]
    exact mul_div_cancel₀ w (by exact_mod_cast hρ.ne')
  have hf0 : (e.symm ∘ m) 0 = e.symm w := by rw [Function.comp_apply, hm0]
  have hd : ‖deriv (e ∘ e.symm ∘ m) 0‖ = (ρ ^ 2 - ‖w‖ ^ 2) / ρ := by
    have h1 : (e ∘ e.symm ∘ m) =ᶠ[𝓝 0] m := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with v hv
      exact e.right_inv (hmaps v hv)
    rw [h1.deriv_eq, hm, deriv_const_mul_field, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, norm_deriv_discInvolution ha1 (by simp),
      discInvolution_zero_right, han]
    simp only [norm_zero]
    field_simp
    ring
  have hpos : 0 < ρ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  refine iInf_le_of_le _ (iInf₂_le_of_le hf hf0 ?_)
  rw [hd, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_div_of_pos (div_pos hpos hρ), div_div_eq_mul_div]

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- In the zoom the density of the surface is eventually at least half that of the unit disc. -/
theorem IsZoom.eventually_le_hypDensity (he : IsZoom S.carrier z r e) {s : ℝ} (hs : s < 1) :
    ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) s,
      w ∈ (e n).target ∧
        ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2)) ≤ hypDensity S.carrier (e n) ((e n).symm w) := by
  set s₀ := max s 0
  have hs₀1 : s₀ < 1 := max_lt hs one_pos
  have hs₀0 : 0 ≤ s₀ := le_max_right _ _
  set q := (1 + s₀) / 2 with hq
  have hq1 : q < 1 := by linarith
  obtain ⟨R, hR⟩ := he.exists_image_subset_hypDisc hq1
  filter_upwards [hR, he.hypDisc_subset (max R 0 + 2)] with n hn hsrc w hw
  have hws : ‖w‖ ≤ s₀ := (mem_closedBall_zero_iff.1 hw).trans (le_max_left _ _)
  have hwq : w ∈ ball (0 : ℂ) q := mem_ball_zero_iff.2 (by linarith)
  have hwt := hn.1 hwq
  refine ⟨hwt, ?_⟩
  set x := (e n).symm w with hx
  have hxR := hn.2 ⟨w, hwq, rfl⟩
  rw [← hx] at hxR
  have hex : e n x = w := (e n).right_inv hwt
  have hw1 : ‖w‖ < 1 := hws.trans_lt hs₀1
  refine le_iInf fun f ↦ le_iInf₂ fun hf hf0 ↦ ?_
  set c := Real.tanh 1
  have hc1 : c < 1 := Real.tanh_lt_one _
  have hc2 : 1 / 2 ≤ c := half_le_tanh_one
  have hc0 : 0 < c := by linarith
  have hcv : ∀ v ∈ ball (0 : ℂ) 1, (c : ℂ) * v ∈ ball (0 : ℂ) 1 ∧ ‖(c : ℂ) * v‖ < c := by
    intro v hv
    have h1 : ‖(c : ℂ) * v‖ < c := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      exact mul_lt_of_lt_one_right hc0 (mem_ball_zero_iff.1 hv)
    exact ⟨mem_ball_zero_iff.2 (h1.trans hc1), h1⟩
  have hfsrc : ∀ v ∈ ball (0 : ℂ) 1, f ((c : ℂ) * v) ∈ (e n).source := by
    intro v hv
    refine hsrc ⟨hf.2 (hcv v hv).1, ?_⟩
    have h1 := hypEDist_le_of_isDisc hf (mem_ball_self one_pos) (hcv v hv).1
    rw [hf0] at h1
    have h2 : 2 * TauCeti.hyperbolicDist 0 ((c : ℂ) * v) < 2 := by
      have h3 := two_mul_hyperbolicDist_lt_iff (a := 0) (b := (c : ℂ) * v) (by simp)
        (mem_ball_zero_iff.1 (hcv v hv).1) (L := 2)
      rw [h3, discInvolution_zero_left, norm_neg, div_self two_ne_zero]
      exact (hcv v hv).2
    have h4 : hypEDist S.carrier x (f ((c : ℂ) * v)) < ENNReal.ofReal 2 :=
      h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff two_pos).2 h2)
    refine (hypEDist_triangle (z n) x _).trans_lt ?_
    rw [ENNReal.ofReal_add (le_max_right _ _) two_pos.le]
    exact ENNReal.add_lt_add (hxR.2.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))) h4
  set g : ℂ → ℂ := fun v ↦ e n (f ((c : ℂ) * v)) with hg
  have hg0 : g 0 = w := by simp only [hg, mul_zero, hf0, hex]
  have hgmaps : MapsTo g (ball 0 1) (ball 0 1) := fun v hv ↦ by
    have h1 := (e n).map_source (hfsrc v hv)
    rw [he.target_eq] at h1
    exact ball_subset_ball (he.mem_Ioc n).2 h1
  have hfd : DifferentiableAt ℂ (e n ∘ f) 0 :=
    hf.differentiableAt_chart (he.mem_maximalAtlas n) (mem_ball_self one_pos)
      (by rw [hf0]; simpa only [mul_zero, hf0] using hfsrc 0 (mem_ball_self one_pos))
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    intro v hv
    have h1 : DifferentiableAt ℂ (e n ∘ f) ((c : ℂ) * v) :=
      hf.differentiableAt_chart (he.mem_maximalAtlas n) (hcv v hv).1 (hfsrc v hv)
    exact (h1.comp v (differentiableAt_id.const_mul _)).differentiableWithinAt
  have hgder : deriv g 0 = c * deriv (e n ∘ f) 0 := by
    have h1 : HasDerivAt (e n ∘ f) (deriv (e n ∘ f) 0) ((c : ℂ) * 0) := by
      rw [mul_zero]
      exact hfd.hasDerivAt
    have h2 : HasDerivAt (fun v : ℂ ↦ (c : ℂ) * v) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (c : ℂ)
    rw [mul_comm]
    exact (h1.comp 0 h2).deriv
  have hSP := norm_deriv_zero_le hgd hgmaps (hg0 ▸ hw1)
  rw [hg0, hgder, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le] at hSP
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  set d := ‖deriv (e n ∘ f) 0‖ with hd
  rcases (norm_nonneg (deriv (e n ∘ f) 0)).eq_or_lt with h0 | h0
  · rw [hd, ← h0, ENNReal.ofReal_zero, ENNReal.div_zero two_ne_zero]
    exact le_top
  rw [← hd] at h0
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos h0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ hpos h0, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right hc2 h0.le]

/-! ### C3 (f): measures -/

omit [T2Space X] in
/-- The transported measure is the Laplacian of the weight read in the chart. -/
theorem isSubharmonicWeight_chart [BorelSpace X] (h : IsGoodPair S φ μ)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hsub : e.source ⊆ S.carrier) {ρ : ℝ} (htar : e.target = ball 0 ρ) :
    IsSubharmonicWeight (ball 0 ρ) (φ ∘ e.symm) ((μ.restrict e.source).map e) := by
  have h' := h.weight.of_mem_maximalAtlas S.isOpen_carrier he
  have heq : e.target ∩ e.symm ⁻¹' S.carrier = ball 0 ρ := by
    rw [← htar]
    exact inter_eq_left.2 fun w hw ↦ hsub (e.map_target hw)
  rwa [heq] at h'

omit [T2Space X] in
/-- **Upper bound of the measures**, uniform for all charts onto discs of radius in `(1/2, 1]`,
on the disc of radius `2ρ - 1`. -/
theorem exists_chart_measure_le [BorelSpace X] (h : IsGoodPair S φ μ) :
    ∃ b > (0 : ℝ), ∀ e : OpenPartialHomeomorph X ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X →
      e.source ⊆ S.carrier → ∀ ρ ∈ Ioc (1 / 2 : ℝ) 1, e.target = ball 0 ρ →
      ((μ.restrict e.source).map e).restrict (ball 0 (2 * ρ - 1))
        ≤ ENNReal.ofReal b • hyperbolicArea := by
  obtain ⟨c, C, -, hcC⟩ :=
    HasBoundedLaplacian.of_mem_maximalAtlas S.isOpen_carrier h.weight h.bounded
  refine ⟨16 * C + 1, by positivity, fun e he hsub ρ hρ htar ↦ ?_⟩
  have heq : e.target ∩ e.symm ⁻¹' S.carrier = ball 0 ρ := by
    rw [← htar]
    exact inter_eq_left.2 fun w hw ↦ hsub (e.map_target hw)
  have hup := (hcC e he).2
  rw [heq] at hup
  refine (Measure.restrict_mono_measure hup _).trans ?_
  have hsubb : ball (0 : ℂ) (2 * ρ - 1) ⊆ ball 0 ρ := ball_subset_ball (by linarith [hρ.2])
  have hsub1 : ball (0 : ℂ) (2 * ρ - 1) ⊆ ball 0 1 := ball_subset_ball (by linarith [hρ.2])
  have hA : ((volume.restrict (ball 0 ρ)).withDensity fun ζ ↦
        hypDensity S.carrier e (e.symm ζ) ^ 2).restrict (ball 0 (2 * ρ - 1))
      ≤ (16 : ℝ≥0∞) • hyperbolicArea := by
    rw [hyperbolicArea, restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict_of_subset hsubb, ← withDensity_smul' _ _ (by norm_num)]
    refine (withDensity_mono ?_).trans (withDensity_mono_set hsub1 _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have hw' : ‖w‖ < 2 * ρ - 1 := mem_ball_zero_iff.1 hw
    have hwρ : ‖w‖ < ρ := by linarith [hρ.2]
    have hw1 : ‖w‖ < 1 := by linarith [hρ.2]
    have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h2 : 0 < ρ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h3 : 2 * ρ / (ρ ^ 2 - ‖w‖ ^ 2) ≤ 4 * (1 - ‖w‖ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ h2 h1]
      have h4 : 1 - ‖w‖ ≤ 2 * (ρ - ‖w‖) := by linarith
      have h5 : ρ * (1 + ‖w‖) ≤ ρ + ‖w‖ := by nlinarith [norm_nonneg w, hρ.2]
      have h6 := mul_le_mul h4 h5 (mul_nonneg (by linarith [hρ.1])
        (by linarith [norm_nonneg w])) (by linarith)
      nlinarith [h6]
    have h7 := (hypDensity_symm_le he hsub htar hwρ).trans (ENNReal.ofReal_le_ofReal h3)
    refine (pow_le_pow_left h7 2).trans_eq ?_
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_pow (by positivity),
      show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [Measure.restrict_smul]
  refine (smul_measure_mono C hA).trans ?_
  rw [smul_smul]
  refine smul_measure_le ?_ _
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_coe_nnreal, mul_comm]
  refine le_add_of_le_of_nonneg (by simp) zero_le

omit [T2Space X] in
/-- **Lower bound of the measures** of a zoom on compact discs. -/
theorem IsZoom.exists_le_measure [BorelSpace X] (h : IsGoodPair S φ μ)
    (he : IsZoom S.carrier z r e) :
    ∃ a > (0 : ℝ), ∀ s < (1 : ℝ), ∀ᶠ n in atTop,
      (ENNReal.ofReal a • hyperbolicArea).restrict (ball 0 s)
        ≤ ((μ.restrict (e n).source).map (e n)).restrict (ball 0 s) := by
  obtain ⟨c, C, hc0, hcC⟩ :=
    HasBoundedLaplacian.of_mem_maximalAtlas S.isOpen_carrier h.weight h.bounded
  refine ⟨c, by exact_mod_cast hc0, fun s hs ↦ ?_⟩
  set s₀ := max s 0
  have hs₀1 : s₀ < 1 := max_lt hs one_pos
  filter_upwards [he.eventually_le_hypDensity hs₀1] with n hn
  have heq : (e n).target ∩ (e n).symm ⁻¹' S.carrier = ball 0 (r n) := by
    rw [← he.target_eq]
    exact inter_eq_left.2 fun w hw ↦ he.source_subset n ((e n).map_target hw)
  have hlo := (hcC (e n) (he.mem_maximalAtlas n)).1
  rw [heq] at hlo
  refine le_trans ?_ (Measure.restrict_mono_measure hlo _)
  have hsubt : ball (0 : ℂ) s ⊆ ball 0 (r n) := fun w hw ↦ by
    rw [← he.target_eq]
    exact (hn w (closedBall_subset_closedBall (le_max_left _ _)
      (ball_subset_closedBall hw))).1
  have hsub1 : ball (0 : ℂ) s ⊆ ball 0 1 := ball_subset_ball hs.le
  rw [Measure.restrict_smul, Measure.restrict_smul, ENNReal.ofReal_coe_nnreal]
  refine smul_measure_mono (c : ℝ≥0∞) ?_
  rw [hyperbolicArea, restrict_withDensity measurableSet_ball,
    restrict_withDensity measurableSet_ball, Measure.restrict_restrict_of_subset hsub1,
    Measure.restrict_restrict_of_subset hsubt]
  refine withDensity_mono ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  have h1 := (hn w (closedBall_subset_closedBall (le_max_left _ _)
    (ball_subset_closedBall hw))).2
  rw [one_div] at h1
  have hw1 : ‖w‖ < 1 := (mem_ball_zero_iff.1 hw).trans hs
  have h2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [ENNReal.ofReal_pow (inv_nonneg.2 h2.le)]
  exact pow_le_pow_left h1 2

/-! ### C3 (g): points -/

omit [MeasurableSpace X] in
/-- A compact disc strictly inside the target of a chart contains finitely many points of a
uniformly separated set. -/
theorem finite_image_chart (hH : HasFunction (closure S.carrier))
    (hs : IsUniformlySeparated S.carrier Λ) {e : OpenPartialHomeomorph X ℂ}
    (hsub : e.source ⊆ S.carrier) {ρ s : ℝ} (htar : e.target = ball 0 ρ) (hsρ : s < ρ) :
    (e '' (Λ ∩ e.source) ∩ closedBall 0 s).Finite := by
  have hsub' : closedBall (0 : ℂ) s ⊆ e.target := htar ▸ closedBall_subset_ball hsρ
  set K := e.symm '' closedBall 0 s
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hsub')
  have hKS : K ⊆ S.carrier := by
    rintro _ ⟨w, hw, rfl⟩
    exact hsub (e.map_target (hsub' hw))
  refine ((finite_inter_of_isUniformlySeparated hH hs hKc hKS).image e).subset ?_
  rintro w ⟨⟨x, ⟨hxΛ, hxs⟩, rfl⟩, hw⟩
  exact ⟨x, ⟨hxΛ, e x, hw, e.left_inv hxs⟩, rfl⟩

omit [MeasurableSpace X] [T2Space X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The points of a uniformly separated set stay separated in the coordinates of a zoom. -/
theorem IsZoom.eventually_pairwise_le_dist (hs : IsUniformlySeparated S.carrier Λ)
    (he : IsZoom S.carrier z r e) {s : ℝ} (hs1 : s < 1) :
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      (e n '' (Λ ∩ (e n).source) ∩ closedBall 0 s).Pairwise fun a b ↦ δ ≤ dist a b := by
  obtain ⟨ε, hε, hsep⟩ := hs
  set s₀ := max s 0
  have hs₀1 : s₀ < 1 := max_lt hs1 one_pos
  have hs₀0 : 0 ≤ s₀ := le_max_right _ _
  set ρ := (1 + s₀) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  set q := s₀ / ρ
  have hq0 : 0 ≤ q := div_nonneg hs₀0 hρ0.le
  have hq1 : q < 1 := (div_lt_one hρ0).2 (by linarith)
  have hq2 : 0 < 1 - q ^ 2 := by nlinarith
  set τ := Real.tanh (ε / 2) with hτ
  have hτ0 : 0 < τ := by
    have := Real.tanh_strictMono (half_pos hε)
    rwa [Real.tanh_zero] at this
  refine ⟨ρ * (1 - q ^ 2) * τ, by positivity, ?_⟩
  filter_upwards [he.tendsto_radius.eventually (eventually_gt_nhds hρ1)] with n hn
  rintro a ⟨⟨x, ⟨hxΛ, hxs⟩, rfl⟩, ha⟩ b ⟨⟨y, ⟨hyΛ, hys⟩, rfl⟩, hb⟩ hab
  by_contra hlt
  rw [not_le, dist_eq_norm] at hlt
  have hr := (he.mem_Ioc n).1
  have hxy : x ≠ y := fun h ↦ hab (by rw [h])
  have hf : IsDisc S.carrier fun v ↦ (e n).symm (0 + (r n : ℂ) * v) := by
    refine isDisc_chart (he.mem_maximalAtlas n) hr fun ζ hζ ↦ ?_
    rw [← he.target_eq] at hζ
    exact ⟨hζ, he.source_subset n ((e n).map_target hζ)⟩
  have hsmall : ∀ w : ℂ, ‖w‖ ≤ s₀ → ‖w / r n‖ ≤ q := fun w hw ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact div_le_div₀ hs₀0 hw hρ0 hn.le
  have hmem : ∀ w : ℂ, ‖w‖ ≤ s₀ → w / r n ∈ ball (0 : ℂ) 1 := fun w hw ↦
    mem_ball_zero_iff.2 ((hsmall w hw).trans_lt hq1)
  have han : ‖e n x‖ ≤ s₀ := (mem_closedBall_zero_iff.1 ha).trans (le_max_left _ _)
  have hbn : ‖e n y‖ ≤ s₀ := (mem_closedBall_zero_iff.1 hb).trans (le_max_left _ _)
  have hval : ∀ u ∈ (e n).source, (e n).symm (0 + (r n : ℂ) * (e n u / r n)) = u := fun u hu ↦ by
    rw [zero_add, mul_div_cancel₀ _ (by exact_mod_cast hr.ne'), (e n).left_inv hu]
  have hd := hypEDist_le_of_isDisc hf (hmem _ han) (hmem _ hbn)
  rw [hval x hxs, hval y hys] at hd
  have hlt' : hypEDist S.carrier x y < ENNReal.ofReal ε := by
    refine hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
    have h1 := two_mul_hyperbolicDist_lt_iff (L := ε)
      (mem_ball_zero_iff.1 (hmem _ han)) (mem_ball_zero_iff.1 (hmem _ hbn))
    rw [h1, ← hτ]
    refine (norm_discInvolution_le_div hq0 hq1 (hsmall _ han) (hsmall _ hbn)).trans_lt ?_
    rw [div_lt_iff₀ hq2, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_lt_iff₀ hr]
    refine hlt.trans_le ?_
    rw [mul_comm τ, mul_comm _ (r n), mul_assoc]
    exact mul_le_mul_of_nonneg_right hn.le (by positivity)
  have hyS := he.source_subset n hys
  refine (hsep hxΛ hyΛ hxy).le_bot ⟨⟨hyS, hlt'⟩, ⟨hyS, ?_⟩⟩
  rw [hypEDist_self]
  exact ENNReal.ofReal_pos.2 hε

omit [MeasurableSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The source of a chart restricted to a smaller disc has compact closure in the surface. -/
theorem isCompact_closure_zoomRestr_source {V : Set X} {e : OpenPartialHomeomorph X ℂ}
    (hsub : e.source ⊆ V) {ρ s : ℝ} (htar : e.target = ball 0 ρ) (hsρ : s < ρ) :
    IsCompact (closure (zoomRestr e s).source) ∧ closure (zoomRestr e s).source ⊆ V := by
  have hsub' : closedBall (0 : ℂ) s ⊆ e.target := htar ▸ closedBall_subset_ball hsρ
  have hKc : IsCompact (e.symm '' closedBall 0 s) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hsub')
  have h1 : (zoomRestr e s).source ⊆ e.symm '' closedBall 0 s := fun x hx ↦
    ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩
  have h2 := closure_minimal h1 hKc.isClosed
  refine ⟨hKc.of_isClosed_subset isClosed_closure h2, h2.trans ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hsub (e.map_target (hsub' hw))

end FRS
