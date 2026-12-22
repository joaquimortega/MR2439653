/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Dbar
public import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Thick cut-offs near the ends (blueprint M10, D3)

In the collar `i` let `τ x = 2 artanh |ψ_i x|` be the distance to the centre of the disc. The
cut-off `S.cutOff i s T` is `Θ ((τ - s) / T)` in the end and `0` elsewhere, with
`Θ = Real.smoothTransition`: it vanishes where `τ ≤ s`, it is `1` where `s + T ≤ τ`, and the
length of `∂̄(χ f)`, `f` holomorphic, is at most a constant times `|f| / T`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The thick cut-off of the end `i`, of thickness `T`, which starts at distance `s` of the centre
of the disc. -/
noncomputable def FiniteSurface.cutOff (S : FiniteSurface X) (i : Fin S.numEnds) (s T : ℝ) :
    X → ℝ :=
  (S.funnel i (S.inner i)).indicator fun x ↦
    Real.smoothTransition ((2 * TauCeti.hyperbolicDist 0 (S.collar i x) - s) / T)

variable {S : FiniteSurface X} {i : Fin S.numEnds} {s t T : ℝ} {x : X}

/-- The distance of a point of the disc to the centre. -/
private theorem two_mul_hyperbolicDist_zero (ζ : ℂ) :
    2 * TauCeti.hyperbolicDist 0 ζ = 2 * Real.artanh ‖ζ‖ := by
  rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]

/-- The cut-off takes nonnegative values. -/
theorem FiniteSurface.cutOff_nonneg (S : FiniteSurface X) (i : Fin S.numEnds) (s T : ℝ) (x : X) :
    0 ≤ S.cutOff i s T x :=
  indicator_nonneg (fun _ _ ↦ Real.smoothTransition.nonneg _) x

/-- The cut-off is at most one. -/
theorem FiniteSurface.cutOff_le_one (S : FiniteSurface X) (i : Fin S.numEnds) (s T : ℝ) (x : X) :
    S.cutOff i s T x ≤ 1 :=
  indicator_le' (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ Real.smoothTransition.le_one _)
    (fun _ _ ↦ zero_le_one) x

/-- The cut-off vanishes where the distance to the centre is at most `s`. -/
theorem FiniteSurface.cutOff_eq_zero (hT : 0 ≤ T)
    (h : 2 * TauCeti.hyperbolicDist 0 (S.collar i x) ≤ s) : S.cutOff i s T x = 0 := by
  refine indicator_apply_eq_zero.2 fun _ ↦ Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hT

/-- The cut-off vanishes off the end. -/
theorem FiniteSurface.cutOff_of_notMem (h : x ∉ S.funnel i (S.inner i)) :
    S.cutOff i s T x = 0 :=
  indicator_of_notMem h _

/-- The cut-off is one where the distance to the centre is at least `s + T`. -/
theorem FiniteSurface.cutOff_eq_one (hT : 0 < T) (hx : x ∈ S.funnel i (S.inner i))
    (h : s + T ≤ 2 * TauCeti.hyperbolicDist 0 (S.collar i x)) : S.cutOff i s T x = 1 := by
  rw [FiniteSurface.cutOff, indicator_of_mem hx]
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div hT]
  linarith

/-- The radius `tanh (s / 2)`, beyond which the cut-off may be nonzero. -/
private theorem radius_spec (ht : t ∈ Ioo (S.inner i) 1)
    (hs : 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s) :
    t < Real.tanh (s / 2) ∧ Real.tanh (s / 2) < 1 ∧
      ∀ ζ : ℂ, ‖ζ‖ < Real.tanh (s / 2) → 2 * TauCeti.hyperbolicDist 0 ζ < s := by
  have ht0 : 0 < t := (S.inner_mem i).1.trans ht.1
  have htm : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ht.2⟩
  have h1 : 2 * Real.artanh t < s := by
    rwa [two_mul_hyperbolicDist_zero, Complex.norm_real, Real.norm_of_nonneg ht0.le] at hs
  refine ⟨?_, Real.tanh_lt_one _, fun ζ hζ ↦ ?_⟩
  · have := Real.tanh_strictMono (show Real.artanh t < s / 2 by linarith)
    rwa [Real.tanh_artanh htm] at this
  have hζm : ‖ζ‖ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _), hζ.trans (Real.tanh_lt_one _)⟩
  have := Real.strictMonoOn_artanh hζm ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩ hζ
  rw [Real.artanh_tanh] at this
  rw [two_mul_hyperbolicDist_zero]
  linarith

/-- Off a closed subset of the end the cut-off vanishes near the point. -/
private theorem exists_closed (hT : 0 ≤ T) [T2Space X] (ht : t ∈ Ioo (S.inner i) 1)
    (hs : 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s) :
    ∃ Q : Set X, IsClosed Q ∧ (∀ y ∉ Q, S.cutOff i s T y = 0) ∧
      ∀ y ∈ S.carrier, y ∈ Q → y ∈ S.funnel i t := by
  obtain ⟨htr, hr1, hr⟩ := radius_spec ht hs
  set r := Real.tanh (s / 2)
  have ht0 : S.inner i < r := ht.1.trans htr
  have hann : {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} ⊆ (S.collar i).target := fun ζ hζ ↦ by
    rw [S.collar_target i]
    exact ⟨ht0.trans_le hζ.1, hζ.2.trans_lt ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
  refine ⟨(S.collar i).symm '' {ζ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1}, ?_, fun y hy ↦ ?_, ?_⟩
  · refine (IsCompact.image_of_continuousOn ?_ ((S.collar i).continuousOn_symm.mono hann)).isClosed
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz ↦ by simpa using hz.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · by_cases h : y ∈ S.funnel i (S.inner i)
    · refine FiniteSurface.cutOff_eq_zero hT (hr _ (lt_of_not_ge fun h' ↦ hy ?_)).le
      exact ⟨S.collar i y, ⟨h', h.2.2.le⟩, (S.collar i).left_inv h.1⟩
    · exact FiniteSurface.cutOff_of_notMem h
  · rintro y hyS ⟨ζ, hζ, rfl⟩
    have h1 := (S.collar i).map_target (hann hζ)
    refine ⟨h1, ?_, (S.mem_carrier_iff i _ h1).1 hyS⟩
    rw [(S.collar i).right_inv (hann hζ)]
    exact htr.trans_le hζ.1

/-- The real function of the cut-off in the disc is smooth away from the centre. -/
private theorem contDiffAt_profile (s T : ℝ) {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : ‖ζ‖ < 1) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : ℂ ↦ (Real.smoothTransition ((2 * Real.artanh ‖z‖ - s) / T) : ℂ)) ζ := by
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ ‖z‖) ζ := contDiffAt_norm ℝ h0
  have ha : ContDiffAt ℝ (⊤ : ℕ∞) Real.artanh ‖ζ‖ := by
    have hm : ‖ζ‖ ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _), h1⟩
    have e : Real.artanh =ᶠ[𝓝 ‖ζ‖] fun y ↦ Real.log ((1 + y) / (1 - y)) / 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hm] with y hy
      rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩]
      ring
    have h2 : 1 - ‖ζ‖ ≠ 0 := by linarith
    have h3 : (1 + ‖ζ‖) / (1 - ‖ζ‖) ≠ 0 := by
      refine div_ne_zero ?_ h2
      linarith [norm_nonneg ζ]
    exact ((((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
      h2).log h3).div_const 2).congr_of_eventuallyEq e
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp ζ (Real.smoothTransition.contDiffAt.comp ζ
    (((contDiffAt_const.mul (ha.comp ζ hn)).sub contDiffAt_const).div_const T))

/-- The derivative of `Real.smoothTransition` is bounded. -/
private theorem exists_abs_deriv_smoothTransition_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |deriv Real.smoothTransition x| ≤ L := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hL x hx).trans (le_max_left _ _)
  have h0 : deriv Real.smoothTransition x = 0 := by
    rcases not_and_or.1 hx with h | h
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [eventually_lt_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [e.deriv_eq, deriv_const]
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [eventually_gt_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [e.deriv_eq, deriv_const]
  rw [h0, abs_zero]
  exact le_max_right _ _

/-- The bound of `∂̄` of the cut-off in the disc. -/
private theorem norm_dbar_profile_le {L : ℝ} (hL : ∀ x, |deriv Real.smoothTransition x| ≤ L)
    (s : ℝ) {T : ℝ} (hT : 0 < T) {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : ‖ζ‖ < 1) :
    ‖dbar (fun z : ℂ ↦ (Real.smoothTransition ((2 * Real.artanh ‖z‖ - s) / T) : ℂ)) ζ‖
      ≤ L / (T * (1 - ‖ζ‖ ^ 2)) := by
  set r := ‖ζ‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 h0
  have h2 : 0 < 1 - r ^ 2 := by nlinarith
  set g : ℝ → ℝ := fun y ↦ Real.smoothTransition ((2 * Real.artanh y - s) / T)
  set d : ℝ := deriv Real.smoothTransition ((2 * Real.artanh r - s) / T)
    * (2 * (1 - r ^ 2)⁻¹ / T) with hd
  have hgd : HasDerivAt g d r := by
    have ha := Real.hasDerivAt_artanh (x := r) ⟨by linarith, h1⟩
    have hs : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((2 * Real.artanh r - s) / T))
        ((2 * Real.artanh r - s) / T) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    exact hs.comp r (((ha.const_mul 2).sub_const s).div_const T)
  have hn : DifferentiableAt ℝ (fun z : ℂ ↦ ‖z‖) ζ := differentiableAt_id.norm ℝ h0
  have hF : HasFDerivAt (fun z : ℂ ↦ (g ‖z‖ : ℂ))
      (Complex.ofRealCLM.comp (d • fderiv ℝ (fun z : ℂ ↦ ‖z‖) ζ)) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ (hgd.comp_hasFDerivAt ζ hn.hasFDerivAt)
  set D := fderiv ℝ (fun z : ℂ ↦ ‖z‖) ζ with hD
  have hsq : D 1 ^ 2 + D Complex.I ^ 2 = 1 := by
    have hq : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) ((2 * r) • D) ζ := by
      have := hn.hasFDerivAt.pow 2
      simpa [pow_one, two_mul, ← hr, ← hD] using this
    have e := hq.unique (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt
    have e1 := congrArg (fun A : ℂ →L[ℝ] ℝ ↦ A 1) e
    have e2 := congrArg (fun A : ℂ →L[ℝ] ℝ ↦ A Complex.I) e
    simp [Complex.inner] at e1 e2
    have h3 : D 1 = ζ.re / r := by
      rw [eq_div_iff hr0.ne']
      linarith
    have h4 : D Complex.I = ζ.im / r := by
      rw [eq_div_iff hr0.ne']
      linarith
    rw [h3, h4, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr0.ne'), hr,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  have hdb : ‖dbar (fun z : ℂ ↦ (g ‖z‖ : ℂ)) ζ‖ = |d| / 2 := by
    have e : dbar (fun z : ℂ ↦ (g ‖z‖ : ℂ)) ζ
        = ((d / 2 : ℝ) : ℂ) * ((D 1 : ℂ) + Complex.I * (D Complex.I : ℂ)) := by
      rw [dbar, hF.fderiv]
      simp
      ring
    have e' : ‖(D 1 : ℂ) + Complex.I * (D Complex.I : ℂ)‖ = 1 := by
      rw [mul_comm, Complex.norm_add_mul_I, hsq, Real.sqrt_one]
    rw [e, norm_mul, e', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
  refine hdb.le.trans ?_
  rw [hd, abs_mul, abs_of_nonneg (show 0 ≤ 2 * (1 - r ^ 2)⁻¹ / T by positivity)]
  have := mul_le_mul_of_nonneg_right (hL ((2 * Real.artanh r - s) / T))
    (show 0 ≤ 2 * (1 - r ^ 2)⁻¹ / T by positivity)
  refine (div_le_div_of_nonneg_right this two_pos.le).trans_eq ?_
  field_simp

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The cut-off times a function, read in the collar. -/
private theorem cutOff_mul_comp_eventuallyEq {f : X → ℂ} {ζ : ℂ}
    (hζ : ζ ∈ {ζ : ℂ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1}) :
    (fun y ↦ (S.cutOff i s T y : ℂ) * f y) ∘ (S.collar i).symm =ᶠ[𝓝 ζ] fun z ↦
      (Real.smoothTransition ((2 * Real.artanh ‖z‖ - s) / T) : ℂ)
        * (f ∘ (S.collar i).symm) z := by
  have hA : IsOpen {ζ : ℂ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hA.mem_nhds hζ] with z hz
  have hzt : z ∈ (S.collar i).target := by
    rw [S.collar_target i]
    exact ⟨hz.1, hz.2.trans ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
  have h := (S.collar i).right_inv hzt
  have hmem : (S.collar i).symm z ∈ S.funnel i (S.inner i) :=
    ⟨(S.collar i).map_target hzt, by rw [h]; exact hz⟩
  rw [Function.comp_apply, FiniteSurface.cutOff, indicator_of_mem hmem, h,
    two_mul_hyperbolicDist_zero, Function.comp_apply]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The cut-off times a function that is continuous in the end is continuous on `S`. -/
theorem FiniteSurface.continuousOn_cutOff_mul (ht : t ∈ Ioo (S.inner i) 1)
    (hs : 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s) (hT : 0 ≤ T) {g : X → ℝ}
    (hg : ContinuousOn g (S.funnel i t)) :
    ContinuousOn (fun y ↦ S.cutOff i s T y * g y) S.carrier := by
  obtain ⟨Q, hQ, h0, hQf⟩ := exists_closed hT ht hs
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hxQ : x ∈ Q
  · have hxf := hQf x hx hxQ
    have hfo : IsOpen (S.funnel i t) :=
      (S.collar i).isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
    have hfi : x ∈ S.funnel i (S.inner i) := ⟨hxf.1, ht.1.trans hxf.2.1, hxf.2.2⟩
    have hψ0 : S.collar i x ≠ 0 :=
      norm_pos_iff.1 ((S.inner_mem i).1.trans hfi.2.1)
    have hp := (contDiffAt_profile s T hψ0 hfi.2.2).continuousAt
    have hχ : ContinuousAt (S.cutOff i s T) x := by
      refine ((Complex.continuous_re.continuousAt.comp hp).comp
        ((S.collar i).continuousAt hfi.1)).congr ?_
      have hfo' : IsOpen (S.funnel i (S.inner i)) :=
        (S.collar i).isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))
      filter_upwards [hfo'.mem_nhds hfi] with y hy
      rw [FiniteSurface.cutOff, indicator_of_mem hy, two_mul_hyperbolicDist_zero]
      rfl
    exact hχ.mul (hg.continuousAt (hfo.mem_nhds hxf))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hQ.isOpen_compl.mem_nhds hxQ] with y hy
    rw [h0 y hy, zero_mul]

/-- M10, D3: the cut-off times a function holomorphic in the end is smooth on `S`. -/
theorem FiniteSurface.isSmoothOn_cutOff_mul (ht : t ∈ Ioo (S.inner i) 1)
    (hs : 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s) (hT : 0 ≤ T) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (S.funnel i t)) :
    IsSmoothOn S.carrier fun y ↦ (S.cutOff i s T y : ℂ) * f y := by
  obtain ⟨Q, hQ, h0, hQf⟩ := exists_closed hT ht hs
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hxQ : x ∈ Q
  · have hxf := hQf x hx hxQ
    have hfo : IsOpen (S.funnel i t) :=
      (S.collar i).isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
    have hfi : x ∈ S.funnel i (S.inner i) := ⟨hxf.1, ht.1.trans hxf.2.1, hxf.2.2⟩
    have hψ0 : S.collar i x ≠ 0 :=
      norm_pos_iff.1 ((S.inner_mem i).1.trans hfi.2.1)
    have hψm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (S.collar i) (S.collar i).source :=
      (contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn one_ne_zero
    have hψs := (MDifferentiableOn.isSmoothOn (S.collar i).open_source hψm).contMDiffAt
      ((S.collar i).open_source.mem_nhds hfi.1)
    have hχ := (contDiffAt_profile s T hψ0 hfi.2.2).contMDiffAt.comp x hψs
    have hfs := (hf.isSmoothOn hfo).contMDiffAt (hfo.mem_nhds hxf)
    have hfo' : IsOpen (S.funnel i (S.inner i)) :=
      (S.collar i).isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
    have hmul := (contDiff_mul : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun p : ℂ × ℂ ↦ p.1 * p.2).contMDiff.contMDiffAt.comp x (hχ.prodMk_space hfs)
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [hfo'.mem_nhds hfi] with y hy
    simp only [FiniteSurface.cutOff, indicator_of_mem hy, two_mul_hyperbolicDist_zero]
    rfl
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hQ.isOpen_compl.mem_nhds hxQ] with y hy
    rw [h0 y hy, Complex.ofReal_zero, zero_mul]

/-- M10, D3: the length of `∂̄(χ f)` is at most a constant times `|f| / T`, and it vanishes off
the part of the end where the distance to the centre is at least `s`. The constant does not depend
on `s`, `T`, `f`. -/
theorem FiniteSurface.exists_length_dbar_cutOff_mul_le (hc : IsCompact (closure S.carrier))
    (hH : HasFunction (closure S.carrier)) (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ s T : ℝ, 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s → 0 < T →
      ∀ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (S.funnel i t) → ∀ x ∈ S.carrier,
        (Form01.dbar fun y ↦ (S.cutOff i s T y : ℂ) * f y).length S.carrier x
          ≤ {y ∈ S.funnel i t | s ≤ 2 * TauCeti.hyperbolicDist 0 (S.collar i y)}.indicator
            (fun y ↦ ENNReal.ofReal (c / T * ‖f y‖)) x := by
  obtain ⟨k, hk1, hk⟩ := S.hypDensity_collar_global hc hH i ht
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_smoothTransition_le
  have hk0 : 0 < k := one_pos.trans_le hk1
  refine ⟨L * k / 2 + 1, by positivity, fun s T hs hT f hf x hx ↦ ?_⟩
  obtain ⟨Q, hQ, h0, hQf⟩ := exists_closed (T := T) hT.le ht hs
  set g : X → ℂ := fun y ↦ (S.cutOff i s T y : ℂ) * f y with hg
  have hxc := mem_chart_source ℂ x
  -- it is enough that `g` vanishes near `x`
  have hzero : g =ᶠ[𝓝 x] 0 → (Form01.dbar g).length S.carrier x = 0 := fun h ↦ by
    have e : g ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] fun _ ↦ 0 := by
      have hc' : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
        (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hxc)
      have h' : ∀ᶠ y in 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)), g y = 0 := by
        rw [(chartAt ℂ x).left_inv hxc]
        exact h
      exact hc'.eventually h'
    have hd : (Form01.dbar g).coeff (chartAt ℂ x) x = 0 := by
      change dbar (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0
      rw [dbar_congr e, dbar_const]
    rw [Form01.length, hd, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_div]
  by_cases hxQ : x ∈ Q
  swap
  · have : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [hQ.isOpen_compl.mem_nhds hxQ] with y hy
      simp [hg, h0 y hy]
    rw [hzero this]
    exact zero_le
  have hxf := hQf x hx hxQ
  have hfi : x ∈ S.funnel i (S.inner i) := ⟨hxf.1, ht.1.trans hxf.2.1, hxf.2.2⟩
  have hψ0 : S.collar i x ≠ 0 := norm_pos_iff.1 ((S.inner_mem i).1.trans hfi.2.1)
  by_cases hsx : s ≤ 2 * TauCeti.hyperbolicDist 0 (S.collar i x)
  swap
  · have : g =ᶠ[𝓝 x] 0 := by
      have hc' : ContinuousAt (fun y ↦ 2 * Real.artanh ‖S.collar i y‖) x := by
        have ha : ContinuousAt Real.artanh ‖S.collar i x‖ :=
          (Real.differentiableAt_artanh
            ⟨lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _), hxf.2.2⟩).continuousAt
        exact continuousAt_const.mul (ha.comp (f := fun y ↦ ‖S.collar i y‖)
          ((S.collar i).continuousAt hxf.1).norm)
      have hlt : 2 * Real.artanh ‖S.collar i x‖ < s := by
        rw [← two_mul_hyperbolicDist_zero]
        exact not_le.1 hsx
      filter_upwards [hc'.eventually_lt_const hlt] with y hy
      have : S.cutOff i s T y = 0 := by
        refine FiniteSurface.cutOff_eq_zero hT.le ?_
        rw [two_mul_hyperbolicDist_zero]
        exact hy.le
      simp [hg, this]
    rw [hzero this]
    exact zero_le
  rw [indicator_of_mem (show x ∈ {y ∈ S.funnel i t |
    s ≤ 2 * TauCeti.hyperbolicDist 0 (S.collar i y)} from ⟨hxf, hsx⟩)]
  set ψ := S.collar i with hψ
  set ζ := ψ x with hζ
  set F := f ∘ ψ.symm with hF
  set p : ℂ → ℂ := fun z ↦ (Real.smoothTransition ((2 * Real.artanh ‖z‖ - s) / T) : ℂ)
  have hfo : IsOpen (S.funnel i t) :=
    ψ.isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hζt : ζ ∈ ψ.target := ψ.map_source hxf.1
  have hFd : DifferentiableAt ℂ F ζ := by
    refine differentiableAt_comp_symm (S.collar_mem i) hfo hf hζt ?_
    rw [← hψ, hζ, ψ.left_inv hxf.1]
    exact hxf
  have hpd : DifferentiableAt ℝ p ζ :=
    (contDiffAt_profile s T hψ0 hxf.2.2).differentiableAt (by simp)
  have hco : (Form01.dbar g).coeff ψ x = dbar p ζ * f x := by
    change dbar (g ∘ ψ.symm) ζ = _
    have e : g ∘ ψ.symm =ᶠ[𝓝 ζ] fun z ↦ p z * F z := cutOff_mul_comp_eventuallyEq hfi.2
    rw [dbar_congr e, dbar_mul hpd (hFd.restrictScalars ℝ),
      dbar_eq_zero_of_differentiableAt hFd, mul_zero, add_zero]
    rw [hF, Function.comp_apply, hζ, ψ.left_inv hxf.1]
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, show ‖ζ‖ < 1 from hxf.2.2]
  have hden : ENNReal.ofReal (k⁻¹ * (2 / (1 - ‖ζ‖ ^ 2))) ≤ hypDensity S.carrier ψ x :=
    (hk x hxf).1
  have hnorm : ‖(Form01.dbar g).coeff ψ x‖ ≤ L / (T * (1 - ‖ζ‖ ^ 2)) * ‖f x‖ := by
    rw [hco, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_dbar_profile_le hL s hT hψ0 hxf.2.2) (norm_nonneg _)
  have hpos : 0 < k⁻¹ * (2 / (1 - ‖ζ‖ ^ 2)) := mul_pos (inv_pos.2 hk0) (div_pos two_pos h1)
  rw [Form01.length_eq (S.collar_mem i) hxf.1]
  refine (ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hnorm) hden).trans ?_
  rw [← ENNReal.ofReal_div_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : L / (T * (1 - ‖ζ‖ ^ 2)) * ‖f x‖ / (k⁻¹ * (2 / (1 - ‖ζ‖ ^ 2)))
      = L * k / 2 / T * ‖f x‖ := by
    have := h1.ne'
    have := hk0.ne'
    have := hT.ne'
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hT.le)
    (norm_nonneg _)

end FRS
