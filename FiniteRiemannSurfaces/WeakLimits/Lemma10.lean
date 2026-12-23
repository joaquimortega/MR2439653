/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Defs

/-!
# Lemma 10, corrected (blueprint M12, A)

A locally finite set `Λ` is a uniqueness set for `A_φ(S)` if and only if at least one of the sets
`Λ_i` of the ends is a uniqueness set for `A_{φ_i}` of the disc. Both directions transplant a
function that does not vanish identically, by the gluing of M09 (`exists_glue`), and correct it at
the finitely many points of `Λ` that are not reached.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

/-! ### Zero-free annuli -/

/-- An annulus is preconnected. -/
private theorem isPreconnected_annulus {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  have h : {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1}
      = (fun p : ℝ × ℂ ↦ (p.1 : ℂ) * p.2) '' (Ioo r 1 ×ˢ sphere (0 : ℂ) 1) := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : 0 < ‖ζ‖ := hr.trans_lt h1
      have h0' : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
      refine ⟨(‖ζ‖, ζ / ‖ζ‖), ⟨⟨h1, h2⟩, ?_⟩, mul_div_cancel₀ ζ h0'⟩
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self h0.ne']
    · rintro ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      have e : ‖(s : ℂ) * z‖ = s := by
        rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr.trans hs.1.le)]
      exact ⟨hs.1.trans_eq e.symm, e.trans_lt hs.2⟩
  rw [h]
  refine (isPreconnected_Ioo.prod (isPreconnected_sphere ?_ 0 1)).image _ (by fun_prop)
  rw [Complex.rank_real_complex]
  exact Nat.one_lt_ofNat

/-- A holomorphic function that is not identically zero has a zero-free annulus near the circle,
beyond any given radius. -/
private theorem exists_annulus_forall_ne_zero {F : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hF : DifferentiableOn ℂ F Ω) {a : ℝ} (ha : a < 1)
    (hsub : ∀ ζ : ℂ, a < ‖ζ‖ → ‖ζ‖ < 1 → ζ ∈ Ω) {ζ₀ : ℂ} (h0 : ζ₀ ∈ Ω) (hF0 : F ζ₀ ≠ 0) :
    ∃ α β : ℝ, a < α ∧ α < β ∧ β < 1 ∧ ∀ ζ : ℂ, α < ‖ζ‖ → ‖ζ‖ < β → F ζ ≠ 0 := by
  obtain ⟨c, hc, hc1⟩ := exists_between (max_lt ha zero_lt_one)
  obtain ⟨d, hcd, hd1⟩ := exists_between hc1
  have hac : a < c := (le_max_left _ _).trans_lt hc
  set K : Set ℂ := closedBall 0 d ∩ {ζ | c ≤ ‖ζ‖}
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 d).inter_right (isClosed_le continuous_const continuous_norm)
  have hKΩ : K ⊆ Ω := fun ζ hζ ↦
    hsub ζ (hac.trans_le hζ.2) ((mem_closedBall_zero_iff.1 hζ.1).trans_lt hd1)
  have hfin : (K ∩ {ζ | F ζ = 0}).Finite := by
    by_contra hinf
    obtain ⟨z, hz, hacc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hinf hKc inter_subset_left
    have hfreq : ∃ᶠ w in 𝓝[≠] z, F w = 0 :=
      (accPt_iff_frequently_nhdsNE.1 hacc).mono fun w hw ↦ hw.2
    exact hF0 ((hF.analyticOnNhd hΩ).eqOn_zero_of_preconnected_of_frequently_eq_zero hΩc
      (hKΩ hz) hfreq h0)
  set Z : Set ℝ := (fun ζ : ℂ ↦ ‖ζ‖) '' (K ∩ {ζ | F ζ = 0})
  have hZ : Z.Finite := hfin.image _
  have hopen : IsOpen (Ioo c d \ Z) := isOpen_Ioo.sdiff hZ.isClosed
  obtain ⟨m, hm⟩ : (Ioo c d \ Z).Nonempty := ((Ioo_infinite hcd).sdiff hZ).nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen m hm
  have hmem : ∀ x : ℝ, m - δ / 2 ≤ x → x ≤ m + δ / 2 → x ∈ Ioo c d \ Z := fun x h1 h2 ↦ by
    refine hball ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hlow := (hmem (m - δ / 2) le_rfl (by linarith)).1.1
  have hup := (hmem (m + δ / 2) (by linarith) le_rfl).1.2
  refine ⟨m - δ / 2, m + δ / 2, hac.trans hlow, by linarith, hup.trans hd1,
    fun ζ h1 h2 hz ↦ ?_⟩
  have h3 := hmem ‖ζ‖ h1.le h2.le
  refine h3.2 ⟨ζ, ⟨⟨mem_closedBall_zero_iff.2 h3.1.2.le, h3.1.1.le⟩, hz⟩, rfl⟩

/-! ### The identity theorem on the surface -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

omit [T2Space X] in
/-- A holomorphic function on the surface that vanishes near one point vanishes identically. -/
private theorem eqOn_zero_of_eventuallyEq (S : FiniteSurface X) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier) {x₀ : X} (hx₀ : x₀ ∈ S.carrier)
    (h0 : f =ᶠ[𝓝 x₀] 0) : EqOn f 0 S.carrier := by
  set A : Set X := {x | f =ᶠ[𝓝 x] 0}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hcl : closure A ∩ S.carrier ⊆ A := by
    rintro x ⟨hxA, hxS⟩
    set e := chartAt ℂ x
    have hxe : x ∈ e.source := mem_chart_source ℂ x
    have hW : IsOpen (e.target ∩ e.symm ⁻¹' S.carrier) :=
      e.isOpen_inter_preimage_symm S.isOpen_carrier
    have hxW : e x ∈ e.target ∩ e.symm ⁻¹' S.carrier :=
      ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW _ hxW
    have han : AnalyticOnNhd ℂ (f ∘ e.symm) (ball (e x) r) := by
      refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_ball
      have h := differentiableAt_comp_symm (IsManifold.chart_mem_maximalAtlas x)
        S.isOpen_carrier hf (hball hz).1 (hball hz).2
      exact h.differentiableWithinAt
    have hN : e.source ∩ e ⁻¹' ball (e x) r ∈ 𝓝 x :=
      (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxe, mem_ball_self hr⟩
    obtain ⟨y, ⟨hy1, hy2⟩, hyA⟩ := mem_closure_iff_nhds.1 hxA _ hN
    have hyz : f ∘ e.symm =ᶠ[𝓝 (e y)] 0 := by
      have hc : ContinuousAt e.symm (e y) := e.continuousAt_symm (e.map_source hy1)
      have h' : ∀ᶠ w in 𝓝 (e.symm (e y)), f w = 0 := by
        rw [e.left_inv hy1]
        exact hyA
      exact hc.eventually h'
    have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hy2 hyz
    filter_upwards [hN] with w hw
    have := hz hw.2
    rwa [Function.comp_apply, e.left_inv hw.1] at this
  have hsub : S.carrier ⊆ A :=
    S.isConnected_carrier.isPreconnected.subset_of_closure_inter_subset hA ⟨x₀, hx₀, h0⟩ hcl
  exact fun x hx ↦ (hsub hx).self_of_nhds

omit [T2Space X] in
/-- Finitely many holomorphic functions, none identically zero, do not vanish simultaneously
somewhere in any nonempty open subset. -/
private theorem exists_forall_ne_zero (S : FiniteSurface X) {ι : Type} (s : Finset ι)
    (g : ι → X → ℂ) (hg : ∀ j ∈ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g j) S.carrier)
    (hne : ∀ j ∈ s, ∃ w ∈ S.carrier, g j w ≠ 0) {V : Set X} (hV : IsOpen V)
    (hVS : V ⊆ S.carrier) (hVne : V.Nonempty) : ∃ x ∈ V, ∀ j ∈ s, g j x ≠ 0 := by
  classical
  induction s using Finset.induction generalizing V with
  | empty =>
    obtain ⟨x, hx⟩ := hVne
    exact ⟨x, hx, by simp⟩
  | insert j s _ ih =>
    have hj := Finset.mem_insert_self j s
    obtain ⟨x, hxV, hx⟩ : ∃ x ∈ V, g j x ≠ 0 := by
      by_contra! hc
      obtain ⟨y, hy⟩ := hVne
      obtain ⟨w, hw, hw0⟩ := hne j hj
      refine hw0 (eqOn_zero_of_eventuallyEq S (hg j hj) (hVS hy) ?_ hw)
      filter_upwards [hV.mem_nhds hy] with z hz
      exact hc z hz
    have hc : ContinuousOn (g j) V := ((hg j hj).mono hVS).continuousOn
    obtain ⟨y, hy, h⟩ := ih (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hne k (Finset.mem_insert_of_mem hk))
      (V := V ∩ g j ⁻¹' {0}ᶜ) (hc.isOpen_inter_preimage hV isOpen_compl_singleton)
      (inter_subset_left.trans hVS) ⟨x, hxV, hx⟩
    refine ⟨y, hy.1, fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hy.2
    · exact h k hk

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The surface is not compact: no compact subset contains it. -/
private theorem exists_notMem_of_isCompact (S : FiniteSurface X) {K : Set X} (hK : IsCompact K)
    (hKS : K ⊆ S.carrier) : ∃ w ∈ S.carrier, w ∉ K := by
  by_contra! h
  have hc : IsClosed S.carrier := (Subset.antisymm h hKS) ▸ hK.isClosed
  have h0 : frontier S.carrier = ∅ := by
    rw [hc.frontier_eq, S.isOpen_carrier.interior_eq, Set.sdiff_self]
  let i : Fin S.numEnds := ⟨0, S.numEnds_pos⟩
  have h1 : (1 : ℂ) ∈ (S.collar i).target := by
    rw [S.collar_target i]
    exact ⟨by simpa using S.inner_lt_one i, by simpa using S.one_lt_inv_inner i⟩
  have h2 : (S.collar i).symm 1 ∈ frontier S.carrier := by
    rw [S.frontier_eq]
    refine mem_iUnion.2 ⟨i, (S.collar i).map_target h1, ?_⟩
    rw [(S.collar i).right_inv h1, norm_one]
  rw [h0] at h2
  exact h2

/-! ### The two directions -/

variable [MeasurableSpace X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ} {μ : Measure X}
  {Λ : Set X}

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- A weight is continuous on the surface. -/
private theorem continuousOn_of_isWeight (h : IsWeight S.carrier φ μ) :
    ContinuousOn φ S.carrier := fun x hx ↦ by
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have hxW : e x ∈ e.target ∩ e.symm ⁻¹' S.carrier :=
    ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  have h1 : ContinuousAt (φ ∘ e.symm) (e x) :=
    (h.2 e (chart_mem_atlas ℂ x)).continuousOn.continuousAt
      ((e.isOpen_inter_preimage_symm S.isOpen_carrier).mem_nhds hxW)
  refine ((h1.comp (e.continuousAt hxe)).congr ?_).continuousWithinAt
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- A holomorphic function of the surface that is not identically zero is not identically zero in
the collar of any end. -/
private theorem exists_collar_ne_zero (i : Fin S.numEnds) {f : X → ℂ}
    (hfm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier) {x₀ : X} (hx₀ : x₀ ∈ S.carrier)
    (hfx₀ : f x₀ ≠ 0) :
    ∃ ζ ∈ {ζ : ℂ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1}, f ((S.collar i).symm ζ) ≠ 0 := by
  set ψ := S.collar i
  have hin := S.inner_mem i
  have hAo : IsOpen {ζ : ℂ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  by_contra! hc
  obtain ⟨m, hm1, hm2⟩ := exists_between hin.2
  have hmA : (m : ℂ) ∈ {ζ : ℂ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
    rw [mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (hin.1.trans hm1).le]
    exact ⟨hm1, hm2⟩
  have hmt : (m : ℂ) ∈ ψ.target := FiniteSurface.mem_collar_target hmA.1 hmA.2
  set y := ψ.symm m
  have hys : y ∈ ψ.source := ψ.map_target hmt
  have hψy : ψ y = m := ψ.right_inv hmt
  have h0 : f =ᶠ[𝓝 y] 0 := by
    have hN : ψ.source ∩ ψ ⁻¹' {ζ : ℂ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1} ∈ 𝓝 y :=
      (ψ.isOpen_inter_preimage hAo).mem_nhds ⟨hys, by rwa [mem_preimage, hψy]⟩
    filter_upwards [hN] with w hw
    have := hc _ hw.2
    rwa [ψ.left_inv hw.1] at this
  exact hfx₀ (eqOn_zero_of_eventuallyEq S hfm
    (FiniteSurface.symm_mem_carrier hmA.1 hmA.2) h0 hx₀)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- A function of the unit disc which is bounded inside and controlled by a function of `A_φ(S)`
near the circle is bounded by a multiple of the exponential of the associated weight. -/
private theorem exists_norm_le_exp_of_glued (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) {φ' : ℂ → ℝ} {μ' : Measure ℂ}
    (h' : IsAssociatedWeight S i φ μ φ' μ') {f : X → ℂ} (hfm : supNorm S.carrier φ f < ∞)
    {G : ℂ → ℂ} {α' C : ℝ} (htα' : t < α') (hα'1 : α' < 1) (hC0 : 0 < C)
    (hGend : ∀ ζ : ℂ, α' ≤ ‖ζ‖ → ‖ζ‖ < 1 → ‖G ζ‖ ≤ C * ‖f ((S.collar i).symm ζ)‖)
    (hGcore : ∀ ζ : ℂ, ‖ζ‖ < α' → ‖G ζ‖ ≤ C) :
    ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ M * Real.exp (φ' z) := by
  set ψ := S.collar i with hψ
  set K := (supNorm S.carrier φ f).toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hfK : ∀ x ∈ S.carrier, ‖f x‖ ≤ K * Real.exp (φ x) := fun x hx ↦
    norm_le_of_supNorm_le hK (ENNReal.ofReal_toReal hfm.ne).ge hx
  obtain ⟨C₀, hC₀⟩ := h'.abs_sub_le t ht
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : ℂ) α').exists_bound_of_continuousOn
    (h'.weight.continuousOn.mono (closedBall_subset_ball hα'1))
  refine ⟨max (C * K * Real.exp C₀) (C * Real.exp m), fun z hz ↦ ?_⟩
  have hz1 := mem_ball_zero_iff.1 hz
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  rcases lt_or_ge ‖z‖ α' with h1 | h1
  · refine le_trans ?_ (le_max_right _ _)
    refine mul_le_mul (hGcore z h1) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC0.le
    have := hm z (mem_closedBall_zero_iff.2 h1.le)
    rw [Real.norm_eq_abs] at this
    exact (neg_le_abs _).trans this
  refine le_trans ?_ (le_max_left _ _)
  have hzin : S.inner i < ‖z‖ := (ht.1.trans htα').trans_le h1
  have hzt : z ∈ ψ.target := FiniteSurface.mem_collar_target hzin hz1
  have hx : ψ.symm z ∈ S.funnel i t := by
    refine ⟨ψ.map_target hzt, ?_⟩
    rw [← hψ, ψ.right_inv hzt]
    exact ⟨htα'.trans_le h1, hz1⟩
  have h2 := hC₀ _ hx
  rw [← hψ, ψ.right_inv hzt] at h2
  have h3 : ‖G z‖ ≤ C * (K * Real.exp (φ (ψ.symm z))) :=
    (hGend z h1 hz1).trans (mul_le_mul_of_nonneg_left
      (hfK _ (FiniteSurface.funnel_subset_carrier t hx)) hC0.le)
  refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_
  have h4 : Real.exp (φ (ψ.symm z)) * Real.exp (-φ' z) ≤ Real.exp C₀ := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.1 h2).1]
  calc _ = C * K * (Real.exp (φ (ψ.symm z)) * Real.exp (-φ' z)) := by ring
    _ ≤ C * K * Real.exp C₀ := mul_le_mul_of_nonneg_left h4 (mul_nonneg hC0.le hK)

omit [T2Space X] [BorelSpace X] in
/-- From the surface to one disc: a function of `A_φ(S)` that vanishes on `Λ` and not identically
gives such a function of the disc of any end. -/
private theorem exists_disc_of_surface
    (hf : ∀ K ⊆ S.carrier, IsCompact K → (Λ ∩ K).Finite) (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) {φ' : ℂ → ℝ} {μ' : Measure ℂ}
    (h' : IsAssociatedWeight S i φ μ φ' μ') {f : X → ℂ} (hfm : MemA S.carrier φ f)
    (hfΛ : ∀ l ∈ Λ, f l = 0) {x₀ : X} (hx₀ : x₀ ∈ S.carrier) (hfx₀ : f x₀ ≠ 0) :
    ∃ g : ℂ → ℂ, MemA (ball 0 1) φ' g ∧ (∀ l ∈ S.collar i '' (Λ ∩ S.funnel i t), g l = 0) ∧
      ∃ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := by
  set ψ := S.collar i
  set F : ℂ → ℂ := f ∘ ψ.symm with hFdef
  have hin := S.inner_mem i
  have ht0 : 0 < t := hin.1.trans ht.1
  set A : Set ℂ := {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hF : DifferentiableOn ℂ F A := fun ζ hζ ↦ by
    have hζt : ζ ∈ ψ.target := FiniteSurface.mem_collar_target hζ.1 hζ.2
    exact (differentiableAt_comp_symm (S.collar_mem i) S.isOpen_carrier hfm.1 hζt
      (FiniteSurface.symm_mem_carrier hζ.1 hζ.2)).differentiableWithinAt
  obtain ⟨ζ₀, hζ₀, hFζ₀⟩ : ∃ ζ ∈ A, F ζ ≠ 0 := exists_collar_ne_zero i hfm.1 hx₀ hfx₀
  obtain ⟨α, β, htα, hαβ, hβ1, hne⟩ := exists_annulus_forall_ne_zero hAo
    (isPreconnected_annulus hin.1.le) hF ht.2 (fun ζ h1 h2 ↦ ⟨ht.1.trans h1, h2⟩) hζ₀ hFζ₀
  set α' := (α + β) / 2 with hα'
  have hαα' : α < α' := by rw [hα']; linarith
  have hα'β : α' < β := by rw [hα']; linarith
  have hα'1 : α' < 1 := hα'β.trans hβ1
  have htα' : t < α' := htα.trans hαα'
  have hinα : S.inner i < α := ht.1.trans htα
  -- glue on the unit disc
  set P := unitDisc (S.inner i) hin
  have hgood : IsGoodPair P φ' μ' := isGoodPair_unitDisc hin h'.toIsDiscWeight
  obtain ⟨G, hG, C, hC, hend, hcore⟩ := exists_glue (S := P) hgood.compactDbar
    hgood.isCompact_closure hgood.hasFunction (fun _ ↦ α) (fun _ ↦ α') (fun _ ↦ β)
    (fun _ ↦ F) (fun _ ↦ ⟨hinα, hαα', hα'β, hβ1⟩)
    (fun _ ↦ hF.mono fun ζ hζ ↦ ⟨hinα.trans hζ.1, hζ.2⟩) (fun _ ↦ hne)
  have hC0 : 0 < C := one_pos.trans_le hC
  have hGd : DifferentiableOn ℂ G (ball 0 1) := mdifferentiableOn_iff_differentiableOn.1 hG
  have hPsrc : ∀ ζ : ℂ, α' ≤ ‖ζ‖ → ‖ζ‖ < 1 → ζ ∈ (P.collar ⟨0, P.numEnds_pos⟩).source :=
    fun ζ h1 h2 ↦
      ⟨(hinα.trans hαα').trans_le h1, h2.trans ((one_lt_inv₀ hin.1).2 hin.2)⟩
  have hGend : ∀ ζ : ℂ, α' ≤ ‖ζ‖ → ‖ζ‖ < 1 → ‖G ζ‖ ≤ C * ‖F ζ‖ := fun ζ h1 h2 ↦
    (hend ⟨0, P.numEnds_pos⟩ ζ (hPsrc ζ h1 h2) h1 h2).2
  have hGcore : ∀ ζ : ℂ, ‖ζ‖ < α' → C⁻¹ ≤ ‖G ζ‖ ∧ ‖G ζ‖ ≤ C := fun ζ h1 ↦
    hcore ζ (mem_ball_zero_iff.2 (h1.trans hα'1)) fun _ _ ↦ h1
  -- the zeros that are not reached
  have hband : IsCompact (S.band i t α') :=
    FiniteSurface.isCompact_band ht.1 (hα'1.trans (S.one_lt_inv_inner i))
  have hQfin : (ψ '' (Λ ∩ S.band i t α')).Finite :=
    (hf _ ((FiniteSurface.band_subset hα'1).trans inter_subset_left) hband).image _
  set Q := hQfin.toFinset
  have hQ : ∀ q ∈ Q, t ≤ ‖q‖ ∧ ‖q‖ ≤ α' := fun q hq ↦ by
    obtain ⟨l, hl, rfl⟩ := hQfin.mem_toFinset.1 hq
    exact hl.2.2
  set p : ℂ → ℂ := fun z ↦ ∏ q ∈ Q, (z - q) with hp
  have hpb : ∀ z ∈ ball (0 : ℂ) 1, ‖p z‖ ≤ 2 ^ Q.card := fun z hz ↦ by
    rw [hp]
    dsimp only
    rw [norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q hq ↦ ?_
    refine (norm_sub_le _ _).trans ?_
    linarith [mem_ball_zero_iff.1 hz, (hQ q hq).2]
  have hpd : Differentiable ℂ p :=
    Differentiable.fun_finsetProd fun q _ ↦ differentiable_id.sub_const q
  refine ⟨fun z ↦ G z * p z, ⟨?_, ?_⟩, ?_, 0, mem_ball_self one_pos, ?_⟩
  · exact mdifferentiableOn_iff_differentiableOn.2 (hGd.mul hpd.differentiableOn)
  · obtain ⟨M, hM⟩ := exists_norm_le_exp_of_glued i ht h' hfm.2 htα' hα'1 hC0 hGend
      fun z hz ↦ (hGcore z hz).2
    refine (supNorm_le_of_norm_le (K := M * 2 ^ Q.card) fun z hz ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top
    rw [norm_mul, mul_right_comm]
    exact mul_le_mul (hM z hz) (hpb z hz) (norm_nonneg _) ((norm_nonneg _).trans (hM z hz))
  · rintro _ ⟨l, ⟨hlΛ, hlf⟩, rfl⟩
    dsimp only
    rcases le_or_gt ‖ψ l‖ α' with h1 | h1
    · have hlQ : ψ l ∈ Q :=
        hQfin.mem_toFinset.2 ⟨l, ⟨hlΛ, hlf.1, hlf.2.1.le, h1⟩, rfl⟩
      have : p (ψ l) = 0 := Finset.prod_eq_zero hlQ (sub_self _)
      rw [this, mul_zero]
    · have h2 := hGend (ψ l) h1.le hlf.2.2
      rw [hFdef, Function.comp_apply, ψ.left_inv hlf.1, hfΛ l hlΛ, norm_zero, mul_zero] at h2
      rw [norm_le_zero_iff.1 h2, zero_mul]
  · have h0 : ‖(0 : ℂ)‖ < α' := by
      rw [norm_zero]
      exact ht0.trans htα'
    refine mul_ne_zero (norm_pos_iff.1 ((inv_pos.2 hC0).trans_le (hGcore 0 h0).1))
      (Finset.prod_ne_zero_iff.2 fun q hq ↦ sub_ne_zero.2 fun h ↦ ?_)
    have := (hQ q hq).1
    rw [← h, norm_zero] at this
    linarith

omit [BorelSpace X] in
/-- There is a bounded holomorphic function on the surface which vanishes at finitely many given
points and does not vanish identically on any nonempty open subset. -/
private theorem exists_bounded_vanishing (h : IsGoodPair S φ μ) (L : Finset X)
    (hL : ∀ l ∈ L, l ∈ S.carrier) :
    ∃ p : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) p S.carrier ∧ (∃ B : ℝ, ∀ x ∈ S.carrier, ‖p x‖ ≤ B) ∧
      (∀ l ∈ L, p l = 0) ∧
      ∀ V : Set X, IsOpen V → V ⊆ S.carrier → V.Nonempty → ∃ x ∈ V, p x ≠ 0 := by
  have hbl : ∀ l ∈ L, ∃ k : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k S.carrier ∧ k l = 0 ∧
      (∃ B : ℝ, ∀ x ∈ S.carrier, ‖k x‖ ≤ B) ∧ ∃ w ∈ S.carrier, k w ≠ 0 := fun l hl ↦ by
    have hlS : l ∈ S.carrier := hL l hl
    obtain ⟨k, hk, hk0, hkb, hklow⟩ := h.blaschke l hlS
    obtain ⟨c, hc, hck⟩ := hklow 1 one_pos
    have hKc := S.isCompact_closedBall h.isCompact_closure h.hasFunction hlS 1
    obtain ⟨w, hw, hwK⟩ := exists_notMem_of_isCompact S hKc fun _ hx ↦ hx.1
    have h1 : ENNReal.ofReal 1 ≤ hypEDist S.carrier l w :=
      (not_le.1 fun h2 ↦ hwK ⟨hw, h2⟩).le
    exact ⟨k, hk, hk0, hkb, w, hw, norm_pos_iff.1 (hc.trans_le (hck w hw h1))⟩
  choose! k hk hk0 hkb hkne using hbl
  choose! B hB using hkb
  have hpd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ ∏ l ∈ L, k l x) S.carrier := by
    have : ∀ u : Finset X, u ⊆ L →
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ ∏ l ∈ u, k l x) S.carrier := by
      classical
      intro u
      induction u using Finset.induction with
      | empty => exact fun _ ↦ by simpa using mdifferentiableOn_const
      | insert a u ha ih =>
        intro hu
        simp only [Finset.prod_insert ha]
        exact (hk a (hu (Finset.mem_insert_self a u))).mul
          (ih ((Finset.subset_insert a u).trans hu))
    exact this L subset_rfl
  refine ⟨_, hpd, ⟨∏ l ∈ L, max (B l) 0, fun x hx ↦ ?_⟩,
    fun l hl ↦ Finset.prod_eq_zero hl (hk0 l hl), fun V hVo hVS hVne ↦ ?_⟩
  · rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l hl ↦
      (hB l hl x hx).trans (le_max_left _ _)
  · obtain ⟨x, hxV, hx⟩ := exists_forall_ne_zero S L k hk hkne hVo hVS hVne
    exact ⟨x, hxV, Finset.prod_ne_zero_iff.2 hx⟩

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- A function of the surface which is bounded in the core and controlled in the ends by functions
of the `A_{φ_i}` of the disc is bounded by a multiple of `exp φ`. -/
private theorem exists_norm_le_exp_of_glued_surface (h : IsGoodPair S φ μ)
    {t α' : Fin S.numEnds → ℝ} {φ' : Fin S.numEnds → ℂ → ℝ} {μ' : Fin S.numEnds → Measure ℂ}
    (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) {g : Fin S.numEnds → ℂ → ℂ}
    (hg : ∀ i, MemA (ball 0 1) (φ' i) (g i)) (htα' : ∀ i, t i < α' i) (hα'1 : ∀ i, α' i < 1)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) {G : X → ℂ} {C : ℝ} (hC0 : 0 < C)
    (hend : ∀ i, ∀ x ∈ (S.collar i).source, α' i ≤ ‖S.collar i x‖ → ‖S.collar i x‖ < 1 →
      ‖G x‖ ≤ C * ‖g i (S.collar i x)‖)
    (hcore : ∀ x ∈ S.carrier, (∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i) →
      ‖G x‖ ≤ C) :
    ∃ M : ℝ, ∀ x ∈ S.carrier, ‖G x‖ ≤ M * Real.exp (φ x) := by
  have hbound : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ (S.collar i).source, α' i ≤ ‖S.collar i x‖ →
      ‖S.collar i x‖ < 1 → ‖G x‖ ≤ M * Real.exp (φ x) := fun i ↦ by
    obtain ⟨C₀, hC₀⟩ := (h' i).abs_sub_le (t i) (ht i)
    set K := (supNorm (ball 0 1) (φ' i) (g i)).toReal
    refine ⟨C * K * Real.exp C₀, mul_nonneg (mul_nonneg hC0.le ENNReal.toReal_nonneg)
      (Real.exp_pos _).le, fun x hx h1 h2 ↦ ?_⟩
    have hxf : x ∈ S.funnel i (t i) := ⟨hx, (htα' i).trans_le h1, h2⟩
    set z := S.collar i x
    have h3 : ‖g i z‖ ≤ K * Real.exp (φ' i z) :=
      norm_le_of_supNorm_le ENNReal.toReal_nonneg (ENNReal.ofReal_toReal (hg i).2.ne).ge
        (mem_ball_zero_iff.2 h2)
    have h5 : Real.exp (φ' i z) ≤ Real.exp C₀ * Real.exp (φ x) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [(abs_le.1 (hC₀ x hxf)).2]
    refine (hend i x hx h1 h2).trans ?_
    calc C * ‖g i z‖ ≤ C * (K * (Real.exp C₀ * Real.exp (φ x))) :=
          mul_le_mul_of_nonneg_left (h3.trans
            (mul_le_mul_of_nonneg_left h5 ENNReal.toReal_nonneg)) hC0.le
      _ = C * K * Real.exp C₀ * Real.exp (φ x) := by ring
  choose M hM0 hM using hbound
  obtain ⟨s, hs1, -, hs⟩ := exists_lt_one_forall_lt hα'1 zero_lt_one
  have hcpt : IsCompact (S.core s) := S.isCompact_core h.isCompact_closure hs1
  have hcS : S.core s ⊆ S.carrier := sdiff_subset
  obtain ⟨m, hm⟩ := hcpt.exists_bound_of_continuousOn
    ((continuousOn_of_isWeight h.weight).mono hcS)
  have hMsum : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ ↦ hM0 i
  refine ⟨C * Real.exp m + ∑ i, M i, fun x hx ↦ ?_⟩
  rw [add_mul]
  by_cases hxW : ∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i
  · have hxs : x ∈ S.core s := ⟨hx, fun hxf ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxf
      exact absurd ((hxW i hi.1).trans (hs i)) (not_lt.2 hi.2.1.le)⟩
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hMsum (Real.exp_pos _).le)
    refine (hcore x hx hxW).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right hC0.le (Real.one_le_exp ?_)
    have := hm x hxs
    rw [Real.norm_eq_abs] at this
    linarith [neg_le_abs (φ x)]
  · obtain ⟨i, hi⟩ := not_forall.1 hxW
    obtain ⟨hxs, hxα⟩ := Classical.not_imp.1 hi
    refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg hC0.le (Real.exp_pos _).le)
      (Real.exp_pos _).le) ?_
    refine (hM i x hxs (not_lt.1 hxα) ((S.mem_carrier_iff i x hxs).1 hx)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_univ i)) (Real.exp_pos _).le

omit [BorelSpace X] in
/-- From the discs to the surface: functions of all the discs that vanish on the sets `Λ_i` and not
identically give such a function of the surface. -/
private theorem exists_surface_of_discs (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hf : ∀ K ⊆ S.carrier, IsCompact K → (Λ ∩ K).Finite) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i))
    (g : Fin S.numEnds → ℂ → ℂ) (hg : ∀ i, MemA (ball 0 1) (φ' i) (g i))
    (hgΛ : ∀ i, ∀ l ∈ S.collar i '' (Λ ∩ S.funnel i (t i)), g i l = 0)
    (hg0 : ∀ i, ∃ z ∈ ball (0 : ℂ) 1, g i z ≠ 0) :
    ∃ F : X → ℂ, MemA S.carrier φ F ∧ (∀ l ∈ Λ, F l = 0) ∧ ∃ x ∈ S.carrier, F x ≠ 0 := by
  have hgd : ∀ i, DifferentiableOn ℂ (g i) (ball 0 1) := fun i ↦
    mdifferentiableOn_iff_differentiableOn.1 (hg i).1
  have hann : ∀ i, ∃ α β : ℝ, t i < α ∧ α < β ∧ β < 1 ∧
      ∀ ζ : ℂ, α < ‖ζ‖ → ‖ζ‖ < β → g i ζ ≠ 0 := fun i ↦ by
    obtain ⟨z, hz, hgz⟩ := hg0 i
    exact exists_annulus_forall_ne_zero isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (hgd i)
      (ht i).2 (fun _ _ h2 ↦ mem_ball_zero_iff.2 h2) hz hgz
  choose α β htα hαβ hβ1 hne using hann
  set α' : Fin S.numEnds → ℝ := fun i ↦ (α i + β i) / 2 with hα'
  have hαα' : ∀ i, α i < α' i := fun i ↦ by simp only [hα']; linarith [hαβ i]
  have hα'β : ∀ i, α' i < β i := fun i ↦ by simp only [hα']; linarith [hαβ i]
  have hα'1 : ∀ i, α' i < 1 := fun i ↦ (hα'β i).trans (hβ1 i)
  have hinα : ∀ i, S.inner i < α i := fun i ↦ (ht i).1.trans (htα i)
  obtain ⟨G, hG, C, hC, hend, hcore⟩ := exists_glue h.compactDbar h.isCompact_closure
    h.hasFunction α α' β g (fun i ↦ ⟨hinα i, hαα' i, hα'β i, hβ1 i⟩)
    (fun i ↦ (hgd i).mono fun ζ hζ ↦ mem_ball_zero_iff.2 hζ.2) hne
  have hC0 : 0 < C := one_pos.trans_le hC
  -- the part of the surface which is not reached by the ends
  set W : Set X := {x | x ∈ S.carrier ∧ ∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i}
  obtain ⟨s, hs1, -, hs⟩ := exists_lt_one_forall_lt hα'1 zero_lt_one
  have hcpt : IsCompact (S.core s) := S.isCompact_core h.isCompact_closure hs1
  have hWs : W ⊆ S.core s := fun x hx ↦ by
    refine ⟨hx.1, fun hxf ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxf
    exact absurd ((hx.2 i hi.1).trans (hs i)) (not_lt.2 hi.2.1.le)
  have hcS : S.core s ⊆ S.carrier := sdiff_subset
  have hfin : (Λ ∩ S.core s).Finite := hf _ hcS hcpt
  set L := hfin.toFinset
  obtain ⟨p, hpd, ⟨B, hB⟩, hp0, hpne⟩ :=
    exists_bounded_vanishing h L fun l hl ↦ hΛ (hfin.mem_toFinset.1 hl).1
  obtain ⟨M, hM⟩ := exists_norm_le_exp_of_glued_surface h (φ' := φ') (μ' := μ') h' hg
    (fun i ↦ (htα i).trans (hαα' i)) hα'1 ht hC0 (fun i x hx h1 h2 ↦ (hend i x hx h1 h2).2)
    fun x hx hxW ↦ (hcore x hx hxW).2
  refine ⟨fun x ↦ G x * p x, ⟨hG.mul hpd, ?_⟩, fun l hl ↦ ?_, ?_⟩
  · refine (supNorm_le_of_norm_le (K := M * B) fun x hx ↦ ?_).trans_lt ENNReal.ofReal_lt_top
    rw [norm_mul, mul_right_comm]
    exact mul_le_mul (hM x hx) (hB x hx) (norm_nonneg _) ((norm_nonneg _).trans (hM x hx))
  · have hlS := hΛ hl
    dsimp only
    by_cases hlW : l ∈ W
    · have hlL : l ∈ L := hfin.mem_toFinset.2 ⟨hl, hWs hlW⟩
      rw [hp0 l hlL, mul_zero]
    · obtain ⟨i, hi⟩ := not_forall.1 fun hc ↦ hlW ⟨hlS, hc⟩
      obtain ⟨hls, hlα⟩ := Classical.not_imp.1 hi
      have h1 := not_lt.1 hlα
      have h2 := (S.mem_carrier_iff i l hls).1 hlS
      have h3 := (hend i l hls h1 h2).2
      rw [hgΛ i _ ⟨l, ⟨hl, hls, ((htα i).trans (hαα' i)).trans_le h1, h2⟩, rfl⟩, norm_zero,
        mul_zero] at h3
      rw [norm_le_zero_iff.1 h3, zero_mul]
  · let i : Fin S.numEnds := ⟨0, S.numEnds_pos⟩
    set ψ := S.collar i
    set V : Set X := ψ.source ∩ ψ ⁻¹' {ζ | α' i < ‖ζ‖ ∧ ‖ζ‖ < β i}
    have hVo : IsOpen V := ψ.isOpen_inter_preimage
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
    have hVS : V ⊆ S.carrier := fun x hx ↦
      FiniteSurface.mem_carrier_of_norm_lt hx.1 (hx.2.2.trans (hβ1 i))
    have hVne : V.Nonempty := by
      obtain ⟨m, hm1, hm2⟩ := exists_between (hα'β i)
      have hmin : S.inner i < m := ((hinα i).trans (hαα' i)).trans hm1
      have hm : ‖(m : ℂ)‖ = m := by
        rw [Complex.norm_real, Real.norm_of_nonneg ((S.inner_mem i).1.trans hmin).le]
      have hmt : (m : ℂ) ∈ ψ.target :=
        FiniteSurface.mem_collar_target (hm.symm ▸ hmin) (hm.symm ▸ hm2.trans (hβ1 i))
      refine ⟨ψ.symm m, ψ.map_target hmt, ?_⟩
      rw [mem_preimage, ψ.right_inv hmt, mem_ofPred_eq, hm]
      exact ⟨hm1, hm2⟩
    obtain ⟨x, hxV, hx⟩ := hpne V hVo hVS hVne
    refine ⟨x, hVS hxV, mul_ne_zero ?_ hx⟩
    have h1 : α' i ≤ ‖ψ x‖ := hxV.2.1.le
    have h2 := (hend i x hxV.1 h1 (hxV.2.2.trans (hβ1 i))).1
    refine norm_pos_iff.1 (lt_of_lt_of_le (mul_pos (inv_pos.2 hC0) (norm_pos_iff.2 ?_)) h2)
    exact hne i _ ((hαα' i).trans hxV.2.1) hxV.2.2

omit [BorelSpace X] in
/-- **Lemma 10**, corrected. -/
theorem lemma10 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hf : ∀ K ⊆ S.carrier, IsCompact K → (Λ ∩ K).Finite) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsUniquenessSet S.carrier φ Λ ↔
      ∃ i, IsUniquenessSet (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) := by
  constructor
  · intro hu
    by_contra hc
    have hd : ∀ i, ∃ g : ℂ → ℂ, MemA (ball 0 1) (φ' i) g ∧
        (∀ l ∈ S.collar i '' (Λ ∩ S.funnel i (t i)), g l = 0) ∧
        ∃ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := fun i ↦ by
      by_contra hi
      exact hc ⟨i, fun g hg h0 z hz ↦ by_contra fun hz0 ↦ hi ⟨g, hg, h0, z, hz, hz0⟩⟩
    choose g hg hgΛ hg0 using hd
    obtain ⟨F, hF, hFΛ, x, hx, hFx⟩ :=
      exists_surface_of_discs h hΛ hf t ht φ' μ' h' g hg hgΛ hg0
    exact hFx (hu F hF hFΛ x hx)
  · rintro ⟨i, hi⟩ f hfm hfΛ x hx
    by_contra hfx
    obtain ⟨g, hg, hgΛ, z, hz, hgz⟩ :=
      exists_disc_of_surface hf i (ht i) (h' i) hfm hfΛ hx hfx
    exact hgz (hi g hg hgΛ z hz)

end FRS
