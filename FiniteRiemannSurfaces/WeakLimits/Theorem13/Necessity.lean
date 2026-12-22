/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Dbar
public import FiniteRiemannSurfaces.WeakLimits.Theorem13.Zooms

/-!
# Theorem 13: necessity (blueprint M12, D2)

A sampling set and its weak limits are uniqueness sets: a function of a limit space which
vanishes on the limit set is cut off, moved to the surface and corrected with `∂̄`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit InnerProductSpace
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-! ### Necessity -/

omit [MeasurableSpace X] [BorelSpace X] in
/-- A smooth function on the disc of a chart which vanishes outside a smaller disc is moved to the
surface; its `∂̄` has the length computed in the chart. -/
theorem exists_transplant (V : Set X) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {ρ s : ℝ} (htar : e.target = ball 0 ρ)
    (hsρ : s < ρ) {F : ℂ → ℂ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (ball 0 ρ))
    (hF0 : ∀ w ∈ ball (0 : ℂ) ρ, s < ‖w‖ → F w = 0) :
    ∃ p : X → ℂ, (∀ U, IsSmoothOn U p) ∧ (∀ x ∈ e.source, p x = F (e x)) ∧
      (∀ x, ¬(x ∈ e.source ∧ ‖e x‖ ≤ s) → p x = 0 ∧ (Form01.dbar p).length V x = 0) ∧
      ∀ x ∈ e.source, (Form01.dbar p).length V x =
        ENNReal.ofReal ‖AnalysisToolkit.dbar F (e x)‖ / hypDensity V e x := by
  classical
  set p : X → ℂ := e.source.indicator fun x ↦ F (e x) with hp
  set K : Set X := e.symm '' closedBall 0 s
  have hst : closedBall (0 : ℂ) s ⊆ e.target := by
    rw [htar]
    exact closedBall_subset_ball hsρ
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hst)
  have hKsrc : K ⊆ e.source := by
    rintro x ⟨w, hw, rfl⟩
    exact e.map_target (hst hw)
  have hKmem : ∀ x, x ∈ K ↔ x ∈ e.source ∧ ‖e x‖ ≤ s := by
    intro x
    constructor
    · intro hx
      refine ⟨hKsrc hx, ?_⟩
      obtain ⟨w, hw, rfl⟩ := hx
      rw [e.right_inv (hst hw)]
      exact mem_closedBall_zero_iff.1 hw
    · exact fun h ↦ ⟨e x, mem_closedBall_zero_iff.2 h.2, e.left_inv h.1⟩
  have hsrcD : ∀ x ∈ e.source, e x ∈ ball (0 : ℂ) ρ := fun x hx ↦ by
    rw [← htar]
    exact e.map_source hx
  have hpK : ∀ x ∉ K, p x = 0 := by
    intro x hx
    by_cases hxs : x ∈ e.source
    · rw [hp, indicator_of_mem hxs]
      exact hF0 _ (hsrcD x hxs) (not_le.1 fun h ↦ hx ((hKmem x).2 ⟨hxs, h⟩))
    · rw [hp, indicator_of_notMem hxs]
  have hp0 : ∀ x ∉ K, p =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hpK y hy
  have hps : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) p x := by
    intro x
    by_cases hxs : x ∈ e.source
    · have h1 : IsSmoothOn e.source e :=
        MDifferentiableOn.isSmoothOn e.open_source
          ((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero)
      have h2 := (hF.contDiffAt (isOpen_ball.mem_nhds (hsrcD x hxs))).contMDiffAt.comp x
        (h1.contMDiffAt (e.open_source.mem_nhds hxs))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hxs] with y hy
      exact indicator_of_mem hy _
    · exact contMDiffAt_const.congr_of_eventuallyEq (hp0 x fun h ↦ hxs (hKsrc h))
  refine ⟨p, fun U x _ ↦ (hps x).contMDiffWithinAt, fun x hx ↦ indicator_of_mem hx _,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxK : x ∉ K := mt (hKmem x).1 hx
    refine ⟨hpK x hxK, ?_⟩
    have hxc := mem_chart_source ℂ x
    have h1 : p ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] 0 := by
      have h2 : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) := by
        have := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
        rwa [ContinuousAt, (chartAt ℂ x).left_inv hxc] at this
      exact (hp0 x hxK).comp_tendsto h2
    have h3 : (Form01.dbar p).coeff (chartAt ℂ x) x = 0 := by
      change AnalysisToolkit.dbar (p ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0
      rw [AnalysisToolkit.dbar, h1.fderiv_eq]
      simp
    rw [Form01.length, h3, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_div]
  · have h1 : p ∘ e.symm =ᶠ[𝓝 (e x)] F := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
      rw [Function.comp_apply, hp, indicator_of_mem (e.map_target hy), e.right_inv hy]
    have h2 : (Form01.dbar p).coeff e x = AnalysisToolkit.dbar F (e x) := by
      change AnalysisToolkit.dbar (p ∘ e.symm) (e x) = _
      rw [AnalysisToolkit.dbar, AnalysisToolkit.dbar, h1.fderiv_eq]
    rw [Form01.length_eq (he := he) (hx := hx), h2]

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- A sampling set is a uniqueness set. -/
theorem isUniquenessSet_of_isSampling {V : Set X} (hs : IsSampling V φ Λ) :
    IsUniquenessSet V φ Λ := by
  obtain ⟨C, hC⟩ := hs
  intro f hf h0 x hx
  have h1 : supNorm Λ φ f ≤ ENNReal.ofReal 0 :=
    weighted_supNorm_le_of_norm_le fun l hl ↦ by simp [h0 l hl]
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h1
  have h2 := hC f hf
  rw [h1, mul_zero, ← ENNReal.ofReal_zero] at h2
  have h3 := norm_le_of_weighted_supNorm_le le_rfl h2 hx
  rwa [zero_mul, norm_le_zero_iff] at h3

/-- A smooth cut-off on the disc: equal to `1` on `‖w‖ ≤ a`, supported in a smaller disc, with
`∂̄` at most `c / T` times the hyperbolic density. The constant `c` does not depend on `a`
nor `T`. -/
theorem exists_disc_cutOff :
    ∃ c : ℝ, 0 < c ∧ ∀ a T : ℝ, 0 ≤ a → a < 1 → 0 < T → ∃ s < (1 : ℝ), 0 < s ∧ ∃ χ : ℂ → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) χ (ball 0 1) ∧ (∀ w, ‖χ w‖ ≤ 1) ∧ (∀ w, ‖w‖ ≤ a → χ w = 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, s < ‖w‖ → χ w = 0) ∧
      ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ χ w ∧
        ‖AnalysisToolkit.dbar χ w‖ ≤ c / T / (1 - ‖w‖ ^ 2) := by
  set Θ := Real.smoothTransition with hΘ
  have hΘs : ContDiff ℝ (⊤ : ℕ∞) Θ := Real.smoothTransition.contDiff
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, ‖deriv Θ x‖ ≤ K := by
    refine (hΘs.continuous_deriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
        fun x hx ↦ ?_)
    by_contra h'
    refine hx ?_
    rcases not_and_or.1 h' with h' | h'
    · have : Θ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (not_le.1 h')] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have : Θ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h')] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨2 * K + 1, by positivity, fun a T ha0 ha1 hT ↦ ?_⟩
  have hpos : ∀ w ∈ ball (0 : ℂ) 1, 0 < 1 - ‖w‖ ^ 2 := fun w hw ↦
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hw)
  have ha : 0 < 1 - a ^ 2 := by nlinarith
  set L := -Real.log (1 - a ^ 2)
  have hL0 : 0 ≤ L := neg_nonneg.2 (Real.log_nonpos ha.le (by nlinarith))
  set q := Real.exp (-(L + T)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs1 : √(1 - q) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  set ρ : ℂ → ℝ := fun w ↦ (L + T + Real.log (1 - ‖w‖ ^ 2)) / T with hρ
  set χ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator fun w ↦ (Θ (ρ w) : ℂ) with hχ
  have hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ (ball 0 1) := fun w hw ↦
    ((contDiffAt_const.add ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log
      (hpos w hw).ne')).div_const T).contDiffWithinAt
  have hχe : ∀ w ∈ ball (0 : ℂ) 1, χ =ᶠ[𝓝 w] fun w ↦ (Θ (ρ w) : ℂ) := by
    intro w hw
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy
    exact indicator_of_mem hy _
  refine ⟨√(1 - q), hs1, Real.sqrt_pos.2 (by linarith), χ, ?_, fun w ↦ ?_, fun w hwa ↦ ?_,
    fun w hw hsw ↦ ?_, fun w hw ↦ ?_⟩
  · refine ContDiffOn.congr ?_ fun w hw ↦ indicator_of_mem hw _
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hΘs.comp_contDiffOn hρs)
  · by_cases hw : w ∈ ball (0 : ℂ) 1
    · rw [hχ, indicator_of_mem hw, Complex.norm_real,
        Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · rw [hχ, indicator_of_notMem hw, norm_zero]
      exact zero_le_one
  · have hw : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hwa.trans_lt ha1)
    have h1 : 1 - a ^ 2 ≤ 1 - ‖w‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg w) hwa 2
      linarith
    have h2 := Real.log_le_log ha h1
    have h3 : 1 ≤ ρ w := by
      rw [hρ]
      dsimp only
      rw [le_div_iff₀ hT]
      linarith
    rw [hχ, indicator_of_mem hw, hΘ, Real.smoothTransition.one_of_one_le h3, Complex.ofReal_one]
  · have h1 : 1 - q < ‖w‖ ^ 2 := by
      have := pow_lt_pow_left₀ hsw (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by linarith)] at this
    have h2 : Real.log (1 - ‖w‖ ^ 2) < -(L + T) := by
      rw [← Real.log_exp (-(L + T)), ← hq]
      exact Real.log_lt_log (hpos w hw) (by linarith)
    have h3 : ρ w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le
    rw [hχ, indicator_of_mem hw, hΘ, Real.smoothTransition.zero_of_nonpos h3, Complex.ofReal_zero]
  · have hp := hpos w hw
    set D : ℂ →L[ℝ] ℝ := (2 : ℕ) • innerSL ℝ w with hD
    have hn : HasFDerivAt (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) (-D) w :=
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_sub 1
    have hρd : HasFDerivAt ρ (T⁻¹ • ((1 - ‖w‖ ^ 2)⁻¹ • -D : ℂ →L[ℝ] ℝ)) w := by
      have h1 := ((hn.log hp.ne').const_add (L + T)).mul_const T⁻¹
      simpa only [hρ, div_eq_mul_inv] using h1
    have hΘd : HasDerivAt Θ (deriv Θ (ρ w)) (ρ w) :=
      (hΘs.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd := Complex.ofRealCLM.hasFDerivAt.comp w (hΘd.comp_hasFDerivAt w hρd)
    have hd' : HasFDerivAt χ (Complex.ofRealCLM.comp
        (deriv Θ (ρ w) • (T⁻¹ • ((1 - ‖w‖ ^ 2)⁻¹ • -D)))) w :=
      hd.congr_of_eventuallyEq (hχe w hw)
    refine ⟨hd'.differentiableAt, ?_⟩
    have hn2 : ‖fderiv ℝ χ w‖ ≤ (2 * K + 1) / T / (1 - ‖w‖ ^ 2) := by
      rw [hd'.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [Complex.ofRealCLM_norm, one_mul, norm_smul, norm_smul, norm_smul, norm_neg,
        hD, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm, norm_inv, norm_inv,
        Real.norm_of_nonneg hT.le, Real.norm_of_nonneg hp.le, RCLike.norm_natCast]
      have h1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le
      have h2 : ‖deriv Θ (ρ w)‖ * (((2 : ℕ) : ℝ) * ‖w‖) ≤ 2 * K + 1 := by
        have := mul_le_mul (hK (ρ w)) h1 (norm_nonneg _) hK0
        push_cast
        nlinarith
      calc ‖deriv Θ (ρ w)‖ * (T⁻¹ * ((1 - ‖w‖ ^ 2)⁻¹ * (((2 : ℕ) : ℝ) * ‖w‖)))
          = ‖deriv Θ (ρ w)‖ * (((2 : ℕ) : ℝ) * ‖w‖) / T / (1 - ‖w‖ ^ 2) := by
            field_simp
        _ ≤ (2 * K + 1) / T / (1 - ‖w‖ ^ 2) := by gcongr
    refine le_trans ?_ hn2
    rw [AnalysisToolkit.dbar, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h1 := (fderiv ℝ χ w).le_opNorm 1
    have h2 := (fderiv ℝ χ w).le_opNorm Complex.I
    rw [norm_one, mul_one] at h1
    rw [Complex.norm_I, mul_one] at h2
    have h3 := norm_add_le (fderiv ℝ χ w 1) (Complex.I * fderiv ℝ χ w Complex.I)
    rw [norm_mul, Complex.norm_I, one_mul] at h3
    linarith

/-- The values of a function of a limit space which vanishes on the limit set are small on the
points of the zooms. -/
theorem eventually_norm_le_of_vanishing {P : ℕ → Set ℂ} {Q : Set ℂ}
    (hfin : ∀ s < (1 : ℝ), (Q ∩ closedBall 0 s).Finite) (hsep : IsEventuallySeparated P)
    (hlim : VagueDisc (fun n ↦ Measure.count.restrict (P n)) (Measure.count.restrict Q))
    {f : ℂ → ℂ} {ψ : ℂ → ℝ} (hf : ContinuousOn f (ball 0 1)) (hψ : ContinuousOn ψ (ball 0 1))
    (h0 : ∀ l ∈ Q, f l = 0) {s ε : ℝ} (hs : s < 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w ∈ P n ∩ closedBall 0 s, ‖f w‖ ≤ ε * Real.exp (ψ w) := by
  by_contra hfreq
  obtain ⟨k, hk, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hfreq)
  have hbad' : ∀ j, ∃ w ∈ P (k j) ∩ closedBall 0 s, ε * Real.exp (ψ w) < ‖f w‖ := fun j ↦ by
    have h1 := hbad j
    push Not at h1
    exact h1
  choose w hwP hw using hbad'
  obtain ⟨l, hl, m, hm, hwl⟩ := (isCompact_closedBall (0 : ℂ) s).tendsto_subseq fun j ↦ (hwP j).2
  have hlD : l ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hs hl
  have hlQ : l ∈ Q := mem_of_tendsto_of_vagueDisc hfin hsep hlim (hk.comp hm).tendsto_atTop
    (.of_forall fun j ↦ (hwP (m j)).1) hwl hlD
  have hc : ∀ {E : Type} [TopologicalSpace E] {g : ℂ → E}, ContinuousOn g (ball 0 1) →
      Tendsto (fun j ↦ g (w (m j))) atTop (𝓝 (g l)) := fun hg ↦
    (hg.continuousAt (isOpen_ball.mem_nhds hlD)).tendsto.comp hwl
  have h1 := le_of_tendsto_of_tendsto ((hc hψ).rexp.const_mul ε) (hc hf).norm
    (.of_forall fun j ↦ (hw (m j)).le)
  rw [h0 l hlQ, norm_zero] at h1
  exact h1.not_gt (by positivity)

/-- **Theorem 13**, necessity: the weak limits of a sampling set are uniqueness sets. -/
theorem isUniquenessSet_of_isWeakLimit (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (hsam : IsSampling S.carrier φ Λ) {φ' : ℂ → ℝ}
    {Λ' : Set ℂ} (hw : IsWeakLimit S.carrier μ Λ φ' Λ') : IsUniquenessSet (ball 0 1) φ' Λ' := by
  classical
  obtain ⟨-, hQfin, z, r, e₀, ν', hz, he₀, hwφ', hνlim₀, hQlim₀⟩ := hw
  refine fun f hf h0 w₀ hw₀ ↦ by_contra fun hfw ↦ ?_
  obtain ⟨b, N, ρ, e, he, hνb, -, hνpres, hQpres⟩ := exists_shrunk_zoom h hs hz he₀
  have hzN : Escapes S.carrier fun n ↦ z (n + N) := hz.comp (tendsto_add_atTop_nat N)
  obtain ⟨hνlim, hQlim⟩ := And.intro (hνpres _ hνlim₀) (hQpres _ hQlim₀)
  have hν'b := le_smul_hyperbolicArea_of_vagueDisc hνb hνlim hwφ'.measure_compl
    hwφ'.measure_lt_top
  set ν : ℕ → Measure ℂ := fun n ↦ (μ.restrict (e n).source).map (e n)
  set u : ℕ → ℂ → ℝ := fun n ↦ discPotential (ν n)
  choose g hgd hge using exists_re_eq_sub_discPotential h he hνb
  obtain ⟨gs, hgs, hgse⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (hwφ'.harmonicOnNhd_sub isOpen_ball (isSubharmonicWeight_discPotential hν'b))
  have hfd : DifferentiableOn ℂ f (ball 0 1) := mdifferentiableOn_iff_differentiableOn.1 hf.1
  set M := (supNorm (ball (0 : ℂ) 1) φ' f).toReal
  have hfM : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ M * Real.exp (φ' w) := fun w hw ↦
    norm_le_of_weighted_supNorm_le ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hf.2.ne).ge hw
  set m := ‖f w₀‖ * Real.exp (-φ' w₀) with hm
  have hm0 : 0 < m := mul_pos (norm_pos_iff.2 hfw) (Real.exp_pos _)
  have hM0 : 0 < M := pos_of_mul_pos_left ((norm_pos_iff.2 hfw).trans_le (hfM w₀ hw₀))
    (Real.exp_pos _).le
  obtain ⟨Cs, hCs⟩ := hsam
  have hCs0 : (0 : ℝ) ≤ Cs := Cs.coe_nonneg
  obtain ⟨C, hC, hdbar⟩ := theorem6 h
  obtain ⟨c, hc, hcut⟩ := exists_disc_cutOff
  set T : ℝ := 16 * C * M * c * (Cs + 1) / m with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨s, hs1, -, χ, hχs, hχ1, hχa, hχ0, hχd⟩ :=
    hcut ‖w₀‖ T (norm_nonneg _) (mem_ball_zero_iff.1 hw₀) hT0
  set E : ℝ := C * (2 * M * c / T) with hE
  have hEm : (Cs + 1) * E = m / 8 := by
    rw [hE, hT]
    field_simp
    ring
  set ε : ℝ := m / (16 * (Cs + 1))
  have hε0 : 0 < ε := by positivity
  have hεm : 2 * Cs * ε ≤ m / 8 := by
    have h1 : ε * (16 * (Cs + 1)) = m := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hsep : IsEventuallySeparated fun n ↦ e n '' (Λ ∩ (e n).source) := fun t ht ↦
    he.eventually_pairwise_le_dist hs ht
  have hsD : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs1
  have hw₀s : ‖w₀‖ ≤ s := by
    by_contra h'
    have h1 := hχ0 w₀ hw₀ (not_le.1 h')
    rw [hχa w₀ le_rfl] at h1
    exact one_ne_zero h1
  have h1 := tendstoUniformlyOn_discPotential hνb hνlim hwφ'.measure_compl
    hwφ'.measure_lt_top hs1
  rw [Metric.tendstoUniformlyOn_iff] at h1
  obtain ⟨n, hun, hsρ, hdens, hsmall⟩ := ((h1 (Real.log 2) (Real.log_pos one_lt_two)).and
    ((he.tendsto_radius.eventually_const_lt hs1).and
      ((he.eventually_le_hypDensity h.hasFunction hzN hs1).and
        (eventually_norm_le_of_vanishing hQfin hsep hQlim hfd.continuousOn hwφ'.continuousOn h0
          hs1 hε0)))).exists
  clear h1
  -- the transplanted function
  have hsr : closedBall (0 : ℂ) s ⊆ ball 0 (ρ n) := closedBall_subset_ball hsρ
  have hρ1 : ball (0 : ℂ) (ρ n) ⊆ ball 0 1 := ball_subset_ball (he.mem_Ioc n).2
  set H : ℂ → ℂ := fun w ↦ f w * Complex.exp (g n w - gs w) with hH
  have hHd : DifferentiableOn ℂ H (ball 0 (ρ n)) :=
    (hfd.mono hρ1).mul ((hgd n).sub (hgs.differentiableOn.mono hρ1)).cexp
  set F : ℂ → ℂ := fun w ↦ H w * χ w with hF
  have hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball 0 (ρ n)) :=
    ((hHd.contDiffOn isOpen_ball).restrict_scalars ℝ).mul (hχs.mono hρ1)
  set eₙ := e n
  have hem : eₙ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := he.mem_maximalAtlas n
  have hsD' : ∀ w ∈ ball (0 : ℂ) (ρ n), s < ‖w‖ → F w = 0 := fun w hw h' ↦ by
    simp only [hF, hχ0 w (hρ1 hw) h', mul_zero]
  obtain ⟨p, hps, hpe, hpoff, hplen⟩ :=
    exists_transplant S.carrier hem (he.target_eq n) hsρ hFs hsD'
  have hst : closedBall (0 : ℂ) s ⊆ eₙ.target := by rwa [he.target_eq n]
  have hsrcD : ∀ x ∈ eₙ.source, eₙ x ∈ ball (0 : ℂ) (ρ n) := fun x hx ↦ by
    rw [← he.target_eq n]
    exact eₙ.map_source hx
  -- estimates on the support
  have hre : ∀ w ∈ closedBall (0 : ℂ) s,
      (g n w - gs w).re = φ (eₙ.symm w) - φ' w - (u n w - discPotential ν' w) := by
    intro w hw
    have h1 : (g n w).re = φ (eₙ.symm w) - u n w := hge n (hsr hw)
    have h2 : (gs w).re = φ' w - discPotential ν' w := hgse (hsD hw)
    rw [Complex.sub_re, h1, h2]
    ring
  have hHn : ∀ w, ‖H w‖ = ‖f w‖ * Real.exp ((g n w - gs w).re) := fun w ↦ by
    rw [hH]
    dsimp only
    rw [norm_mul, Complex.norm_exp]
  have hHle : ∀ w ∈ closedBall (0 : ℂ) s, ∀ A : ℝ, 0 ≤ A → ‖f w‖ ≤ A * Real.exp (φ' w) →
      ‖H w‖ ≤ 2 * A * Real.exp (φ (eₙ.symm w)) := by
    intro w hw A hA hfA
    have h1 : |discPotential ν' w - u n w| < Real.log 2 := hun w hw
    have h2 : φ' w + (g n w - gs w).re ≤ Real.log 2 + φ (eₙ.symm w) := by
      rw [hre w hw]
      linarith [(abs_lt.1 h1).2]
    rw [hHn]
    refine (mul_le_mul_of_nonneg_right hfA (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, mul_comm 2 A, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 h2).trans_eq ?_) hA
    rw [Real.exp_add, Real.exp_log two_pos]
  have hpA : ∀ x, ∀ A : ℝ, 0 ≤ A →
      (x ∈ eₙ.source → ‖eₙ x‖ ≤ s → ‖f (eₙ x)‖ ≤ A * Real.exp (φ' (eₙ x))) →
      ‖p x‖ ≤ 2 * A * Real.exp (φ x) := by
    intro x A hA hfA
    by_cases hx : x ∈ eₙ.source ∧ ‖eₙ x‖ ≤ s
    swap
    · rw [(hpoff x hx).1, norm_zero]
      positivity
    have h1 := hHle _ (mem_closedBall_zero_iff.2 hx.2) A hA (hfA hx.1 hx.2)
    rw [eₙ.left_inv hx.1] at h1
    rw [hpe x hx.1]
    simp only [hF, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hχ1 _)).trans h1
  have hpM : ∀ x, ‖p x‖ ≤ 2 * M * Real.exp (φ x) := fun x ↦
    hpA x M hM0.le fun hx _ ↦ hfM _ (hρ1 (hsrcD x hx))
  -- the `∂̄` of the transplanted function
  have hpb : ∀ x ∈ S.carrier, (Form01.dbar p).length S.carrier x ≤
      ENNReal.ofReal (2 * M * c / T * Real.exp (φ x)) := by
    intro x _
    by_cases hx : x ∈ eₙ.source ∧ ‖eₙ x‖ ≤ s
    swap
    · rw [(hpoff x hx).2]
      exact zero_le
    obtain ⟨hxs, hxn⟩ := hx
    set w := eₙ x
    have hws : w ∈ closedBall (0 : ℂ) s := mem_closedBall_zero_iff.2 hxn
    have hwD := hsD hws
    have hwx : eₙ.symm w = x := eₙ.left_inv hxs
    obtain ⟨hχdw, hχb⟩ := hχd w hwD
    have hHw : DifferentiableAt ℂ H w :=
      hHd.differentiableAt (isOpen_ball.mem_nhds (hsr hws))
    have h2 : AnalysisToolkit.dbar F w = H w * AnalysisToolkit.dbar χ w := by
      rw [hF, dbar_mul (hHw.restrictScalars ℝ) hχdw, dbar_eq_zero_of_differentiableAt hHw,
        zero_mul, zero_add]
    have : 0 < 1 - ‖w‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hwD)
    have h3 : ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2)) ≤ hypDensity S.carrier eₙ x := by
      have := (hdens w hws).2
      rwa [hwx] at this
    have h4 := hHle w hws M hM0.le (hfM w hwD)
    rw [hwx] at h4
    have h5 : ‖AnalysisToolkit.dbar F w‖ ≤
        2 * M * c / T * Real.exp (φ x) * (1 / (1 - ‖w‖ ^ 2)) := by
      rw [h2, norm_mul]
      refine (mul_le_mul h4 hχb (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    rw [hplen x hxs]
    refine ENNReal.div_le_of_le_mul ?_
    refine (ENNReal.ofReal_le_ofReal h5).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
  obtain ⟨q, hq, hqp⟩ := hdbar.exists_holomorphic S.isOpen_carrier (hps _) (by positivity) hpb
  have hqp' : ∀ x ∈ S.carrier, ‖q x - p x‖ ≤ E * Real.exp (φ x) := fun x hx ↦ by
    rw [hE]
    exact hqp x hx
  -- the sampling inequality
  have hqmem : MemA S.carrier φ q := by
    refine ⟨hq, weighted_supNorm_lt_top_of_norm_le (K := E + 2 * M) fun x hx ↦ ?_⟩
    rw [add_mul]
    calc ‖q x‖ ≤ ‖q x - p x‖ + ‖p x‖ := by simpa using norm_add_le (q x - p x) (p x)
      _ ≤ _ := add_le_add (hqp' x hx) (hpM x)
  have : 0 ≤ E := by positivity
  have hqΛ : supNorm Λ φ q ≤ ENNReal.ofReal (2 * ε + E) := by
    refine weighted_supNorm_le_of_norm_le fun l hl ↦ ?_
    have hpl : ‖p l‖ ≤ 2 * ε * Real.exp (φ l) :=
      hpA l ε hε0.le fun hls hln ↦
        hsmall _ ⟨⟨l, ⟨hl, hls⟩, rfl⟩, mem_closedBall_zero_iff.2 hln⟩
    rw [add_mul, add_comm]
    calc ‖q l‖ ≤ ‖q l - p l‖ + ‖p l‖ := by simpa using norm_add_le (q l - p l) (p l)
      _ ≤ _ := add_le_add (hqp' l (hΛ hl)) hpl
  have hqS : supNorm S.carrier φ q ≤ ENNReal.ofReal (Cs * (2 * ε + E)) := by
    rw [ENNReal.ofReal_mul hCs0, ENNReal.ofReal_coe_nnreal]
    exact (hCs q hqmem).trans (by gcongr)
  -- the point where the function is large
  set x₀ := eₙ.symm w₀ with hx₀
  have hw₀' : w₀ ∈ closedBall (0 : ℂ) s := mem_closedBall_zero_iff.2 hw₀s
  have hx₀s : x₀ ∈ eₙ.source := eₙ.map_target (hst hw₀')
  have hx₀S : x₀ ∈ S.carrier := he.source_subset n hx₀s
  have hew₀ : eₙ x₀ = w₀ := eₙ.right_inv (hst hw₀')
  have hlow : m / 2 * Real.exp (φ x₀) ≤ ‖p x₀‖ := by
    have h1 : p x₀ = H w₀ := by
      rw [hpe x₀ hx₀s]
      simp only [hF, hew₀, hχa w₀ le_rfl, mul_one]
    have h2 : |discPotential ν' w₀ - u n w₀| < Real.log 2 := hun w₀ hw₀'
    have h3 : φ x₀ - φ' w₀ - Real.log 2 ≤ (g n w₀ - gs w₀).re := by
      rw [hre w₀ hw₀', ← hx₀]
      linarith [(abs_lt.1 h2).1]
    rw [h1, hHn]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (norm_nonneg _))
    rw [hm, Real.exp_sub, Real.exp_sub, Real.exp_log two_pos, Real.exp_neg]
    ring
  have h1 := norm_le_of_weighted_supNorm_le (by positivity) hqS hx₀S
  have h2 := hqp' x₀ hx₀S
  rw [norm_sub_rev] at h2
  have h3 : m / 2 * Real.exp (φ x₀) ≤ (E + Cs * (2 * ε + E)) * Real.exp (φ x₀) := by
    rw [add_mul]
    refine hlow.trans (le_trans ?_ (add_le_add h2 h1))
    simpa using norm_add_le (p x₀ - q x₀) (q x₀)
  have h4 := le_of_mul_le_mul_right h3 (Real.exp_pos _)
  have : E + Cs * (2 * ε + E) = (Cs + 1) * E + 2 * Cs * ε := by ring
  linarith

end FRS
