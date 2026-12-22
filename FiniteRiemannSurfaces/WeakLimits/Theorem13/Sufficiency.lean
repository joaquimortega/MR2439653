/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Theorem13.Zooms
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Theorem 13: sufficiency (blueprint M12, D1)

If `Λ` and all its weak limits are uniqueness sets, then `Λ` is sampling: a sequence of functions
which contradicts the sampling inequality is read in zooms and a normal limit is taken.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit InnerProductSpace
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-- Uniform convergence on the smaller closed discs, to a continuous function, passes to
sequences of points. -/
private theorem tendsto_apply_of_tendstoUniformlyOn {E : Type*} [UniformSpace E]
    {F : ℕ → ℂ → E} {g : ℂ → E} (hF : ∀ s < (1 : ℝ), TendstoUniformlyOn F g atTop (closedBall 0 s))
    (hg : ContinuousOn g (ball 0 1)) {x : ℕ → ℂ} {a : ℂ} (hx : Tendsto x atTop (𝓝 a))
    (ha : a ∈ ball (0 : ℂ) 1) : Tendsto (fun n ↦ F n (x n)) atTop (𝓝 (g a)) := by
  obtain ⟨s, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 ha)
  have hs : closedBall (0 : ℂ) s ∈ 𝓝 a :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)) ball_subset_closedBall
  have hxs : Tendsto x atTop (𝓝[closedBall 0 s] a) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, hx.eventually_mem hs⟩
  exact (hF s h2).tendsto_comp ((hg.continuousAt (isOpen_ball.mem_nhds ha)).continuousWithinAt)
    hxs

/-! ### Sufficiency -/

omit [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] [T2Space X] [MeasurableSpace X] in
/-- A holomorphic function read in a chart is holomorphic. -/
private theorem differentiableOn_comp_symm {V : Set X} (hV : IsOpen V) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) :
    DifferentiableOn ℂ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' V) := fun _ hw ↦
  (differentiableAt_comp_symm he hV hf hw.1 hw.2).differentiableWithinAt

omit [BorelSpace X] [MeasurableSpace X] [T2Space X] in
/-- A sequence of functions of the unit ball of `A_φ(S)`, evaluated at points of a compact set,
converges along an ultrafilter to a function of the unit ball. -/
private theorem exists_ultrafilter_limit (h : ContinuousOn φ S.carrier) {f : ℕ → X → ℂ}
    (hf : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) S.carrier)
    (hb : ∀ n, ∀ x ∈ S.carrier, ‖f n x‖ ≤ Real.exp (φ x)) {z : ℕ → X} {K : Set X}
    (hK : IsCompact K) (hKS : K ⊆ S.carrier) (F : Ultrafilter ℕ) (hz : ∀ᶠ n in F, z n ∈ K) :
    ∃ (g : X → ℂ) (a : X), a ∈ K ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g S.carrier ∧
      (∀ x ∈ S.carrier, Tendsto (fun n ↦ f n x) F (𝓝 (g x))) ∧ Tendsto z F (𝓝 a) ∧
      Tendsto (fun n ↦ f n (z n)) F (𝓝 (g a)) := by
  obtain ⟨a, haK, ha⟩ := hK.ultrafilter_le_nhds (F.map z) (le_principal_iff.2 hz)
  have hza : Tendsto z F (𝓝 a) := ha
  have hlim : ∀ x, ∃ y : ℂ, x ∈ S.carrier → Tendsto (fun n ↦ f n x) F (𝓝 y) := by
    intro x
    by_cases hx : x ∈ S.carrier
    · obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp (φ x))).ultrafilter_le_nhds
        (F.map fun n ↦ f n x) (le_principal_iff.2 (Eventually.of_forall (f := (F : Filter ℕ))
          fun n ↦ mem_closedBall_zero_iff.2 (hb n x hx)))
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h' ↦ (hx h').elim⟩
  choose g hg using hlim
  -- uniform convergence on the closed discs of the charts
  have key : ∀ x ∈ S.carrier, ∃ R > 0,
      closedBall (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' S.carrier ∧
      TendstoUniformlyOn (fun n ↦ f n ∘ (chartAt ℂ x).symm) (g ∘ (chartAt ℂ x).symm) F
        (closedBall (chartAt ℂ x x) R) := by
    intro x hx
    set e := chartAt ℂ x
    have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas x
    set Ω := e.target ∩ e.symm ⁻¹' S.carrier
    have hΩo : IsOpen Ω := e.isOpen_inter_preimage_symm S.isOpen_carrier
    have hxΩ : e x ∈ Ω := ⟨mem_chart_target ℂ x, by
      rw [mem_preimage, e.left_inv (mem_chart_source ℂ x)]
      exact hx⟩
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩo _ hxΩ
    have hsub : closedBall (e x) (R / 2) ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hR)).trans hRΩ
    refine ⟨R / 2, half_pos hR, hsub, ?_⟩
    have hbdd : TauCeti.IsLocallyBoundedOn (fun n ↦ f n ∘ e.symm) Ω := by
      refine TauCeti.isLocallyBoundedOn_def.2 fun L hL hLc ↦ ?_
      have hc : ContinuousOn (fun w ↦ Real.exp (φ (e.symm w))) L :=
        (h.comp (e.continuousOn_symm.mono fun w hw ↦ (hL hw).1) fun w hw ↦ (hL hw).2).rexp
      obtain ⟨C, hC⟩ := hLc.exists_bound_of_continuousOn hc
      refine ⟨C, fun n w hw ↦ (hb n _ (hL hw).2).trans ?_⟩
      exact (le_abs_self _).trans (hC w hw)
    have heq := hbdd.equicontinuousOn hΩo fun n ↦
      differentiableOn_comp_symm S.isOpen_carrier (hf n) hem
    have : CompactSpace (closedBall (e x) (R / 2)) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have h1 : Equicontinuous ((closedBall (e x) (R / 2)).domRestrict ∘ fun n ↦ f n ∘ e.symm) :=
      (equicontinuous_restrict_iff _).2 (heq.mono hsub)
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    refine UniformFun.tendsto_iff_tendstoUniformly.1
      ((h1.tendsto_uniformFun_iff_pi (F : Filter ℕ) _).2 (tendsto_pi_nhds.2 fun w ↦ ?_))
    exact hg _ (hsub w.property).2
  refine ⟨g, a, haK, fun x hx ↦ ?_, fun x hx ↦ hg x hx, hza, ?_⟩
  · obtain ⟨R, hR, hsub, hunif⟩ := key x hx
    set e := chartAt ℂ x
    have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas x
    have hd : DifferentiableOn ℂ (g ∘ e.symm) (ball (e x) R) :=
      (hunif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall (f := (F : Filter ℕ)) fun n ↦
          (differentiableOn_comp_symm S.isOpen_carrier (hf n) hem).mono
            (ball_subset_closedBall.trans hsub)) isOpen_ball
    have hxs : x ∈ e.source := mem_chart_source ℂ x
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x :=
      ((contMDiffOn_of_mem_maximalAtlas hem).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (e.open_source.mem_nhds hxs)
    have h2 := (hd.differentiableAt (ball_mem_nhds _ hR)).mdifferentiableAt.comp x h1
    refine (h2.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [e.open_source.mem_nhds hxs] with y hy
    simp [e.left_inv hy]
  · have haS := hKS haK
    obtain ⟨R, hR, hsub, hunif⟩ := key a haS
    set e := chartAt ℂ a
    have has : a ∈ e.source := mem_chart_source ℂ a
    have hea : Tendsto (fun n ↦ e (z n)) F (𝓝[closedBall (e a) R] (e a)) := by
      have h1 : Tendsto (fun n ↦ e (z n)) F (𝓝 (e a)) := (e.continuousAt has).tendsto.comp hza
      exact tendsto_nhdsWithin_iff.2 ⟨h1, h1.eventually_mem (closedBall_mem_nhds _ hR)⟩
    have hc : ContinuousWithinAt (g ∘ e.symm) (closedBall (e a) R) (e a) := by
      have h1 : ∀ᶠ n in (F : Filter ℕ), ContinuousOn (f n ∘ e.symm) (closedBall (e a) R) :=
        Eventually.of_forall fun n ↦ ((differentiableOn_comp_symm S.isOpen_carrier (hf n)
          (IsManifold.chart_mem_maximalAtlas a)).mono hsub).continuousOn
      exact hunif.continuousOn h1.frequently _ (mem_closedBall_self hR.le)
    have h2 := hunif.tendsto_comp hc hea
    rw [Function.comp_apply, e.left_inv has] at h2
    refine h2.congr' ?_
    filter_upwards [hza.eventually_mem (e.open_source.mem_nhds has)] with n hn
    simp [e.left_inv hn]

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
/-- A sequence which contradicts the sampling inequality does not stay in a compact set if `Λ` is
a uniqueness set. -/
private theorem escapes_of_not_sampling (h : ContinuousOn φ S.carrier) (hΛ : Λ ⊆ S.carrier)
    (hu : IsUniquenessSet S.carrier φ Λ) {f : ℕ → X → ℂ}
    (hf : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) S.carrier)
    (hb : ∀ n, ∀ x ∈ S.carrier, ‖f n x‖ ≤ Real.exp (φ x))
    (hbΛ : ∀ n : ℕ, ∀ l ∈ Λ, ‖f n l‖ ≤ 1 / (n + 1) * Real.exp (φ l)) {z : ℕ → X}
    (hz : ∀ n, z n ∈ S.carrier) (hzf : ∀ n, Real.exp (φ (z n)) / 2 ≤ ‖f n (z n)‖) :
    Escapes S.carrier z := by
  refine ⟨hz, fun K hKS hK ↦ ?_⟩
  by_contra hfreq
  rw [not_eventually] at hfreq
  simp only [not_not] at hfreq
  have : (atTop ⊓ 𝓟 {n | z n ∈ K}).NeBot := frequently_mem_iff_neBot.1 hfreq
  set F := Ultrafilter.of (atTop ⊓ 𝓟 {n | z n ∈ K})
  have hFle : (F : Filter ℕ) ≤ atTop ⊓ 𝓟 {n | z n ∈ K} := Ultrafilter.of_le _
  have hFat : (F : Filter ℕ) ≤ atTop := hFle.trans inf_le_left
  have hFK : ∀ᶠ n in F, z n ∈ K := le_principal_iff.1 (hFle.trans inf_le_right)
  obtain ⟨g, a, haK, hg, hpt, hza, hga⟩ := exists_ultrafilter_limit h hf hb hK hKS F hFK
  have haS := hKS haK
  have hgb : ∀ x ∈ S.carrier, ‖g x‖ ≤ 1 * Real.exp (φ x) := fun x hx ↦ by
    rw [one_mul]
    exact le_of_tendsto (hpt x hx).norm (.of_forall fun n ↦ hb n x hx)
  have hgΛ : ∀ l ∈ Λ, g l = 0 := by
    intro l hl
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) * Real.exp (φ l)) F (𝓝 0) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (Real.exp (φ l))).mono_left hFat
    exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto (hpt l (hΛ hl)).norm h1
      (.of_forall fun n ↦ hbΛ n l hl))
  have h0 := hu g ⟨hg, weighted_supNorm_lt_top_of_norm_le hgb⟩ hgΛ a haS
  have h1 : Tendsto (fun n ↦ Real.exp (φ (z n)) / 2) F (𝓝 (Real.exp (φ a) / 2)) :=
    (((h.continuousAt (S.isOpen_carrier.mem_nhds haS)).tendsto.comp hza).rexp).div_const 2
  have h2 := le_of_tendsto_of_tendsto h1 hga.norm (.of_forall hzf)
  rw [h0, norm_zero] at h2
  linarith [Real.exp_pos (φ a)]

/-- A sequence which contradicts the sampling inequality and escapes gives a weak limit which is
not a uniqueness set. -/
private theorem exists_weakLimit_not_unique (h : IsGoodPair S φ μ)
    (hs : IsUniformlySeparated S.carrier Λ) {f : ℕ → X → ℂ}
    (hf : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f n) S.carrier)
    (hb : ∀ n, ∀ x ∈ S.carrier, ‖f n x‖ ≤ Real.exp (φ x))
    (hbΛ : ∀ n : ℕ, ∀ l ∈ Λ, l ∈ S.carrier → ‖f n l‖ ≤ 1 / (n + 1) * Real.exp (φ l))
    {z : ℕ → X} (hz : Escapes S.carrier z)
    (hzf : ∀ n, Real.exp (φ (z n)) / 2 ≤ ‖f n (z n)‖) :
    ∃ φ' Λ', IsWeakLimit S.carrier μ Λ φ' Λ' ∧ ¬IsUniquenessSet (ball 0 1) φ' Λ' := by
  -- a zoom in one funnel
  choose t ht using fun i : Fin S.numEnds ↦ exists_between (S.inner_mem i).2
  obtain ⟨i, ψ, hψ, hfun⟩ := FiniteSurface.exists_subseq_mem_funnel h.isCompact_closure hz
    fun i ↦ (ht i).2
  have hzψ := hz.comp hψ.tendsto_atTop
  obtain ⟨r₀, e₀, he₀, -⟩ := exists_isZoom h.hasFunction i (ht i) hfun hzψ
  obtain ⟨b, N, ρ, e, he, hνb, hPfin, -, -⟩ := exists_shrunk_zoom h hs hzψ he₀
  set k₀ : ℕ → ℕ := fun n ↦ ψ (n + N)
  have hk₀m : StrictMono k₀ := hψ.comp fun m n hmn ↦ Nat.add_lt_add_right hmn N
  have hzk : Escapes S.carrier (z ∘ k₀) := hz.comp hk₀m.tendsto_atTop
  replace he : IsZoom S.carrier (z ∘ k₀) ρ e := he
  -- compactness of the measures and of the points
  obtain ⟨ν', k₁, hk₁, hν0, hνfin, hνlim⟩ := exists_subseq_vagueDisc_of_le hνb
  have hsep : IsEventuallySeparated fun n ↦ e n '' (Λ ∩ (e n).source) := fun s hs1 ↦
    he.eventually_pairwise_le_dist hs hs1
  obtain ⟨Q, k₂, hk₂, hQ, hQfin, hQlim⟩ := exists_subseq_vagueDisc_count
    (P := fun j ↦ e (k₁ j) '' (Λ ∩ (e (k₁ j)).source))
    (fun n s _ ↦ (hPfin (k₁ n)).inter_of_left _) (hsep.comp hk₁.tendsto_atTop)
  have hνlim₂ := hνlim.comp hk₂.tendsto_atTop
  have hν'b := le_smul_hyperbolicArea_of_vagueDisc (fun j ↦ hνb (k₁ j)) hνlim hν0 hνfin
  set φ' := discPotential ν'
  have hwφ' := isSubharmonicWeight_discPotential hν'b
  -- the functions in the zooms
  set ν : ℕ → Measure ℂ := fun n ↦ (μ.restrict (e n).source).map (e n)
  set u : ℕ → ℂ → ℝ := fun n ↦ discPotential (ν n)
  have hg := exists_re_eq_sub_discPotential h he hνb
  choose g hgd hge using hg
  set F : ℕ → ℂ → ℂ := fun n w ↦ f (k₀ n) ((e n).symm w) * Complex.exp (-g n w) with hF
  have hmemS : ∀ n, ∀ w ∈ ball (0 : ℂ) (ρ n), (e n).symm w ∈ S.carrier := fun n w hw ↦
    he.source_subset n ((e n).map_target (by rwa [he.target_eq n]))
  have hFd : ∀ n, DifferentiableOn ℂ (F n) (ball 0 (ρ n)) := by
    intro n
    refine DifferentiableOn.mul ?_ (hgd n).neg.cexp
    refine (differentiableOn_comp_symm S.isOpen_carrier (hf (k₀ n))
      (he.mem_maximalAtlas n)).mono fun w hw ↦ ?_
    exact ⟨by rwa [he.target_eq n], hmemS n w hw⟩
  have hFn : ∀ n, ∀ w ∈ ball (0 : ℂ) (ρ n),
      ‖F n w‖ = ‖f (k₀ n) ((e n).symm w)‖ * Real.exp (-φ ((e n).symm w)) * Real.exp (u n w) := by
    intro n w hw
    have h1 : (g n w).re = φ ((e n).symm w) - u n w := hge n hw
    rw [hF]
    dsimp only
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, h1, mul_assoc, ← Real.exp_add]
    ring_nf
  have hFle : ∀ n (C : ℝ), ∀ w ∈ ball (0 : ℂ) (ρ n),
      ‖f (k₀ n) ((e n).symm w)‖ ≤ C * Real.exp (φ ((e n).symm w)) →
      ‖F n w‖ ≤ C * Real.exp (u n w) := by
    intro n C w hw hC
    rw [hFn n w hw]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  -- the rescaled functions live on the whole disc
  set G : ℕ → ℂ → ℂ := fun n w ↦ F n ((ρ n : ℂ) * w) with hG
  have hmap : ∀ n, ∀ w ∈ ball (0 : ℂ) 1,
      (ρ n : ℂ) * w ∈ ball (0 : ℂ) (ρ n) ∧ ‖(ρ n : ℂ) * w‖ ≤ ‖w‖ := by
    intro n w hw
    have h0 := (he.mem_Ioc n).1
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact ⟨mul_lt_of_lt_one_right h0 (mem_ball_zero_iff.1 hw),
      mul_le_of_le_one_left (norm_nonneg _) (he.mem_Ioc n).2⟩
  have hGd : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1) := fun n ↦
    (hFd n).comp (differentiableOn_id.const_mul _) fun w hw ↦ (hmap n w hw).1
  have hGb : TauCeti.IsLocallyBoundedOn (fun j ↦ G (k₁ (k₂ j))) (ball 0 1) := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun L hL hLc ↦ ?_
    obtain ⟨s, hs1, hLs⟩ : ∃ s < (1 : ℝ), L ⊆ closedBall 0 s := by
      rcases L.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, empty_subset _⟩
      · obtain ⟨x, hx, hmax⟩ := hLc.exists_isMaxOn hne continuous_norm.continuousOn
        exact ⟨‖x‖, mem_ball_zero_iff.1 (hL hx), fun y hy ↦ mem_closedBall_zero_iff.2 (hmax hy)⟩
    obtain ⟨M, hM⟩ := exists_abs_discPotential_le b hs1
    refine ⟨Real.exp M, fun j w hw ↦ ?_⟩
    set n := k₁ (k₂ j)
    obtain ⟨h1, h2⟩ := hmap n w (hL hw)
    have h3 := hFle n 1 _ h1 (by rw [one_mul]; exact hb _ _ (hmemS n _ h1))
    rw [one_mul] at h3
    refine h3.trans (Real.exp_le_exp.2 ((le_abs_self _).trans (hM _ (hνb n) _ ?_)))
    exact mem_closedBall_zero_iff.2 (h2.trans (mem_closedBall_zero_iff.1 (hLs hw)))
  obtain ⟨k₃, H, hk₃, hHd, hHlim⟩ := TauCeti.montel isOpen_ball (fun j ↦ hGd (k₁ (k₂ j))) hGb
  set k : ℕ → ℕ := fun j ↦ k₁ (k₂ (k₃ j)) with hk
  have hkt : Tendsto k atTop atTop := (hk₁.comp (hk₂.comp hk₃)).tendsto_atTop
  have hρk : Tendsto (fun j ↦ (ρ (k j) : ℂ)) atTop (𝓝 1) := by
    have := (Complex.continuous_ofReal.tendsto 1).comp (he.tendsto_radius.comp hkt)
    rwa [Complex.ofReal_one] at this
  have hρ0 : ∀ n, (ρ n : ℂ) ≠ 0 := fun n ↦ Complex.ofReal_ne_zero.2 (he.mem_Ioc n).1.ne'
  -- convergence along sequences of points
  have hulim : ∀ {x : ℕ → ℂ} {a : ℂ}, Tendsto x atTop (𝓝 a) → a ∈ ball (0 : ℂ) 1 →
      Tendsto (fun j ↦ u (k j) (x j)) atTop (𝓝 (φ' a)) := by
    intro x a hx ha
    refine tendsto_apply_of_tendstoUniformlyOn (F := fun j ↦ u (k j)) (fun s hs1 ↦ ?_)
      hwφ'.continuousOn hx ha
    exact tendstoUniformlyOn_discPotential (fun j ↦ hνb (k j))
      (hνlim₂.comp hk₃.tendsto_atTop) hν0 hνfin hs1
  have hHpt : ∀ {x : ℕ → ℂ} {a : ℂ}, Tendsto x atTop (𝓝 a) → a ∈ ball (0 : ℂ) 1 →
      Tendsto (fun j ↦ F (k j) (x j)) atTop (𝓝 (H a)) := by
    intro x a hx ha
    have hw : Tendsto (fun j ↦ x j / (ρ (k j) : ℂ)) atTop (𝓝 a) := by
      have := hx.div hρk one_ne_zero
      rwa [div_one] at this
    have h1 := hHlim.tendsto_comp ((hHd.continuousOn a ha)) ha
      (tendsto_nhdsWithin_iff.2 ⟨hw, hw.eventually_mem (isOpen_ball.mem_nhds ha)⟩)
    refine h1.congr fun j ↦ ?_
    simp only [hG, mul_div_cancel₀ _ (hρ0 _), hk]
  -- the limit function
  have hHb : ∀ w ∈ ball (0 : ℂ) 1, ‖H w‖ ≤ 1 * Real.exp (φ' w) := by
    intro w hw
    rw [one_mul]
    have hx : Tendsto (fun j ↦ (ρ (k j) : ℂ) * w) atTop (𝓝 w) := by
      simpa using hρk.mul_const w
    refine le_of_tendsto_of_tendsto (hHpt hx hw).norm (hulim hx hw).rexp
      (.of_forall fun j ↦ ?_)
    have h1 := (hmap (k j) w hw).1
    have h2 := hFle (k j) 1 _ h1 (by rw [one_mul]; exact hb _ _ (hmemS _ _ h1))
    rwa [one_mul] at h2
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hH0 : Real.exp (φ' 0) / 2 ≤ ‖H 0‖ := by
    refine le_of_tendsto_of_tendsto ((hulim tendsto_const_nhds h0D).rexp.div_const 2)
      (hHpt tendsto_const_nhds h0D).norm (.of_forall fun j ↦ ?_)
    dsimp only
    have h1 : (e (k j)).symm 0 = z (k₀ (k j)) := by
      have := (e (k j)).left_inv (he.mem_source (k j))
      rwa [he.apply_eq] at this
    rw [hFn _ 0 (mem_ball_self (he.mem_Ioc _).1), h1, Real.exp_neg, ← div_eq_mul_inv]
    have h2 : 1 / 2 ≤ ‖f (k₀ (k j)) (z (k₀ (k j)))‖ / Real.exp (φ (z (k₀ (k j)))) := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      linarith [hzf (k₀ (k j))]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    ring
  have hHQ : ∀ l ∈ Q, H l = 0 := by
    intro l hl
    have hlim := hQlim.comp hk₃.tendsto_atTop
    obtain ⟨x, hxP, hxl⟩ := exists_tendsto_of_vagueDisc hQ hQfin hlim hl
    have hlD := hQ hl
    have h1 : Tendsto (fun j : ℕ ↦ 1 / ((k₀ (k j) : ℝ) + 1) * Real.exp (u (k j) (x j)))
        atTop (𝓝 (0 * Real.exp (φ' l))) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (hk₀m.tendsto_atTop.comp hkt)).mul (hulim hxl hlD).rexp
    rw [zero_mul] at h1
    refine norm_le_zero_iff.1 (le_of_tendsto_of_tendsto (hHpt hxl hlD).norm h1 ?_)
    filter_upwards [hxP] with j hj
    change x j ∈ e (k j) '' (Λ ∩ (e (k j)).source) at hj
    obtain ⟨y, ⟨hyΛ, hys⟩, hyx⟩ := hj
    have hxb : x j ∈ ball (0 : ℂ) (ρ (k j)) := by
      rw [← he.target_eq, ← hyx]
      exact (e (k j)).map_source hys
    have hsy : (e (k j)).symm (x j) = y := by rw [← hyx, (e (k j)).left_inv hys]
    refine hFle (k j) _ _ hxb ?_
    rw [hsy]
    exact hbΛ _ y hyΛ (he.source_subset _ hys)
  refine ⟨φ', Q, ⟨hQ, hQfin, z ∘ k₀ ∘ k₁ ∘ k₂, ρ ∘ k₁ ∘ k₂, e ∘ k₁ ∘ k₂, ν',
    hzk.comp (hk₁.comp hk₂).tendsto_atTop, he.comp (hk₁.comp hk₂).tendsto_atTop, hwφ', hνlim₂,
    hQlim⟩, fun hU ↦ ?_⟩
  have h1 := hU H ⟨mdifferentiableOn_iff_differentiableOn.2 hHd,
    weighted_supNorm_lt_top_of_norm_le hHb⟩ hHQ 0 h0D
  rw [h1, norm_zero] at hH0
  linarith [Real.exp_pos (φ' 0)]

/-- **Theorem 13**, sufficiency. -/
theorem isSampling_of_isUniquenessSet (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (hu : IsUniquenessSet S.carrier φ Λ)
    (hw : ∀ φ' Λ', IsWeakLimit S.carrier μ Λ φ' Λ' → IsUniquenessSet (ball 0 1) φ' Λ') :
    IsSampling S.carrier φ Λ := by
  by_contra hns
  -- the normalized functions
  have hex : ∀ n : ℕ, ∃ (f : X → ℂ) (x : X),
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier ∧
      (∀ y ∈ S.carrier, ‖f y‖ ≤ Real.exp (φ y)) ∧
      (∀ l ∈ Λ, ‖f l‖ ≤ 1 / (n + 1) * Real.exp (φ l)) ∧
      x ∈ S.carrier ∧ Real.exp (φ x) / 2 ≤ ‖f x‖ := by
    intro n
    obtain ⟨f, hf, hlt⟩ : ∃ f, MemA S.carrier φ f ∧
        ((n + 1 : ℕ) : ℝ≥0) * supNorm Λ φ f < supNorm S.carrier φ f := by
      by_contra! hc
      exact hns ⟨((n + 1 : ℕ) : ℝ≥0), hc⟩
    set M := (supNorm S.carrier φ f).toReal
    have hMe : ENNReal.ofReal M = supNorm S.carrier φ f := ENNReal.ofReal_toReal hf.2.ne
    have hM0 : 0 < M := ENNReal.toReal_pos (zero_le.trans_lt hlt).ne' hf.2.ne
    have hbd : ∀ y ∈ S.carrier, ‖f y‖ ≤ M * Real.exp (φ y) := fun y hy ↦
      norm_le_of_weighted_supNorm_le hM0.le hMe.ge hy
    obtain ⟨x, hxS, hx⟩ : ∃ x ∈ S.carrier, M / 2 < ‖f x‖ * Real.exp (-φ x) := by
      have h1 : ENNReal.ofReal (M / 2) < supNorm S.carrier φ f := by
        rw [← hMe]
        exact (ENNReal.ofReal_lt_ofReal_iff hM0).2 (half_lt_self hM0)
      obtain ⟨x, hx⟩ := lt_iSup_iff.1 h1
      obtain ⟨hxS, hx⟩ := lt_iSup_iff.1 hx
      exact ⟨x, hxS, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hx⟩
    have hscale : ∀ y, ‖(M : ℂ)⁻¹ * f y‖ = M⁻¹ * ‖f y‖ := fun y ↦ by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM0.le]
    refine ⟨fun y ↦ (M : ℂ)⁻¹ * f y, x, mdifferentiableOn_const.mul hf.1, fun y hy ↦ ?_,
      fun l hl ↦ ?_, hxS, ?_⟩
    · rw [hscale, inv_mul_le_iff₀ hM0]
      exact hbd y hy
    · have h1 : ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (‖f l‖ * Real.exp (-φ l)) <
          ENNReal.ofReal M := by
        rw [hMe]
        refine lt_of_le_of_lt ?_ hlt
        exact mul_le_mul_right (le_iSup₂ (f := fun z (_ : z ∈ Λ) ↦
          ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) l hl) _
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_lt_ofReal_iff hM0, Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc,
        div_lt_iff₀ (Real.exp_pos _)] at h1
      push_cast at h1
      have hn : (0 : ℝ) < n + 1 := by positivity
      rw [hscale, inv_mul_le_iff₀ hM0, one_div, mul_left_comm, le_inv_mul_iff₀ hn]
      exact h1.le
    · rw [hscale, le_inv_mul_iff₀ hM0]
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at hx
      linarith
  choose f z hf hb hbΛ hzS hzf using hex
  have hφ := h.weight.continuousOn S.isOpen_carrier
  have hesc := escapes_of_not_sampling hφ hΛ hu hf hb hbΛ hzS hzf
  obtain ⟨φ', Λ', hlim, hnu⟩ := exists_weakLimit_not_unique h hs hf hb
    (fun n l hl _ ↦ hbΛ n l hl) hesc hzf
  exact hnu (hw φ' Λ' hlim)

end FRS
