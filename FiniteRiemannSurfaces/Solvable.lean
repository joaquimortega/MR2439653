/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Lemma3
public import FiniteRiemannSurfaces.Lemma3.DiscSolvable
public import FiniteRiemannSurfaces.Interpolation.Setting

/-!
# Lemma 3, first sentence: `∂̄u = ω` has a solution on `S` for every form

The paper refers to a theorem of Scheinberg for open Riemann surfaces. Here: on a finite surface
each end is an annulus, so that near the boundary the equation is solved in the unit disc
(`exists_isWeakDbarSol_ball`) and cut off; what remains has compact support. The data are
* smooth forms, with smooth solutions (`exists_isDbarSol_of_isSmoothOn`);
* forms with measurable and locally bounded coefficients, with continuous weak solutions
  (`exists_isWeakSol_of_isLocBddOn`): the rest is solved by the second part of Lemma 3
  (`exists_dbar_operator`);
* forms with locally integrable coefficients, which are all the forms for which the equation makes
  sense (`exists_isWeakSol_iff`): the rest is solved with the Cauchy transform in finitely many
  charts, up to a smooth error.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace Form01.IsLocBddOn

variable {U : Set X} {ω η : Form01 X}

/-- A form with continuous coefficients on an open set is measurable and locally bounded. -/
theorem of_continuousOn (hU : IsOpen U)
    (h : ∀ e ∈ charts X, ContinuousOn (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' U)) :
    ω.IsLocBddOn U := by
  refine ⟨fun e he ↦ ?_, fun e he L hL hLc ↦ ?_⟩
  · classical
    rw [← piecewise_eq_indicator]
    exact (h e he).measurable_piecewise continuousOn_const
      (e.isOpen_inter_preimage_symm hU).measurableSet
  · have hm : MapsTo e L (e.target ∩ e.symm ⁻¹' U) := fun x hx ↦
      ⟨e.map_source (hL hx).1, by rw [mem_preimage, e.left_inv (hL hx).1]; exact (hL hx).2⟩
    obtain ⟨M, hM⟩ := (hLc.image_of_continuousOn (e.continuousOn.mono fun x hx ↦
      (hL hx).1)).exists_bound_of_continuousOn ((h e he).mono hm.image_subset)
    refine ⟨M, fun x hx ↦ ?_⟩
    have := hM (e x) (mem_image_of_mem _ hx)
    rwa [Function.comp_apply, e.left_inv (hL hx).1] at this

/-- The sum of two such forms. -/
theorem add (h : ω.IsLocBddOn U) (h' : η.IsLocBddOn U) : (ω + η).IsLocBddOn U := by
  refine ⟨fun e he ↦ ?_, fun e he L hL hLc ↦ ?_⟩
  · have : (e.target ∩ e.symm ⁻¹' U).indicator ((ω + η).coeff e ∘ e.symm) = fun z ↦
        (e.target ∩ e.symm ⁻¹' U).indicator (ω.coeff e ∘ e.symm) z
          + (e.target ∩ e.symm ⁻¹' U).indicator (η.coeff e ∘ e.symm) z :=
      indicator_add _ (ω.coeff e ∘ e.symm) (η.coeff e ∘ e.symm)
    rw [this]
    exact (h.meas e he).add (h'.meas e he)
  · obtain ⟨M, hM⟩ := h.bdd e he L hL hLc
    obtain ⟨M', hM'⟩ := h'.bdd e he L hL hLc
    exact ⟨M + M', fun x hx ↦ (norm_add_le _ _).trans (add_le_add (hM x hx) (hM' x hx))⟩

/-- The product by a function which is continuous on an open set. -/
theorem mulFun (hU : IsOpen U) (h : ω.IsLocBddOn U) {a : X → ℂ} (ha : ContinuousOn a U) :
    (ω.mulFun a).IsLocBddOn U := by
  refine ⟨fun e he ↦ ?_, fun e he L hL hLc ↦ ?_⟩
  · classical
    set Ω := e.target ∩ e.symm ⁻¹' U
    have hΩ : IsOpen Ω := e.isOpen_inter_preimage_symm hU
    have h1 : Measurable (Ω.indicator (a ∘ e.symm)) := by
      rw [← piecewise_eq_indicator]
      exact (ha.comp (e.continuousOn_symm.mono inter_subset_left) fun _ hz ↦ hz.2
        ).measurable_piecewise continuousOn_const hΩ.measurableSet
    have h2 : Ω.indicator ((ω.mulFun a).coeff e ∘ e.symm) = fun z ↦
        Ω.indicator (a ∘ e.symm) z * Ω.indicator (ω.coeff e ∘ e.symm) z := by
      funext z
      by_cases hz : z ∈ Ω <;> simp [hz]
    rw [h2]
    exact h1.mul (h.meas e he)
  · obtain ⟨M, hM⟩ := h.bdd e he L hL hLc
    obtain ⟨M', hM'⟩ := hLc.exists_bound_of_continuousOn (ha.mono fun x hx ↦ (hL hx).2)
    refine ⟨M' * M, fun x hx ↦ ?_⟩
    rw [coeff_mulFun, norm_mul]
    exact mul_le_mul (hM' x hx) (hM x hx) (norm_nonneg _) ((norm_nonneg _).trans (hM' x hx))

/-- The zero form. -/
theorem zero (hU : IsOpen U) : (0 : Form01 X).IsLocBddOn U :=
  of_continuousOn hU fun _ _ ↦ continuousOn_const (c := (0 : ℂ))

/-- A finite sum of such forms. -/
theorem sum (hU : IsOpen U) {ι : Type} (s : Finset ι) {θ : ι → Form01 X}
    (h : ∀ i ∈ s, (θ i).IsLocBddOn U) : (∑ i ∈ s, θ i).IsLocBddOn U :=
  Finset.sum_induction θ (fun ξ ↦ ξ.IsLocBddOn U) (fun _ _ ↦ add) (zero hU) h

/-- The coefficients are locally integrable. -/
theorem locallyIntegrableOn (hU : IsOpen U) (h : ω.IsLocBddOn U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) :
    LocallyIntegrableOn (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := by
  have hΩ : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  refine (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun L hL hLc ↦ ?_
  have hsub : e.symm '' L ⊆ e.source ∩ U :=
    image_subset_iff.2 fun z hz ↦ ⟨e.map_target (hL hz).1, (hL hz).2⟩
  obtain ⟨M, hM⟩ := h.bdd e he _ hsub
    (hLc.image_of_continuousOn (e.continuousOn_symm.mono fun z hz ↦ (hL hz).1))
  refine IntegrableOn.of_bound hLc.measure_lt_top ?_ M
    (ae_restrict_of_forall_mem hLc.measurableSet fun z hz ↦ hM _ (mem_image_of_mem _ hz))
  refine (h.meas e he).aestronglyMeasurable.restrict.congr ?_
  exact ae_restrict_of_forall_mem hLc.measurableSet fun z hz ↦ indicator_of_mem (hL hz) _

end Form01.IsLocBddOn

section Weak

variable {U : Set X} {u v : X → ℂ} {ω η : Form01 X}

/-- The datum of a weak solution may be changed off `U`. -/
private theorem isWeakSol_congr_form (hU : IsOpen U) (h : IsWeakSol U u ω)
    (heq : ∀ e ∈ charts X, ∀ x ∈ e.source ∩ U, ω.coeff e x = η.coeff e x) :
    IsWeakSol U u η := fun e he ↦
  (h e he).congr (e.isOpen_inter_preimage_symm hU).measurableSet (eqOn_refl _ _)
    fun _ hz ↦ heq e he _ ⟨e.map_target hz.1, hz.2⟩

/-- A finite sum of weak solutions. -/
private theorem isWeakSol_sum (hU : IsOpen U) {ι : Type} (s : Finset ι) {f : ι → X → ℂ}
    {θ : ι → Form01 X} (h : ∀ i ∈ s, IsWeakSol U (f i) (θ i)) :
    IsWeakSol U (∑ i ∈ s, f i) (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact fun e _ ↦ (differentiableOn_const (0 : ℂ)).isWeakDbarSol_zero
      (e.isOpen_inter_preimage_symm hU)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end Weak

variable [IsManifold 𝓘(ℂ) 1 X]

/-- A weak solution `v` in the plane, read in a coordinate `ψ` and multiplied by a smooth function
`a`, on the domain of a chart `e`. -/
private theorem isWeakDbarSol_mul_comp {S : Set X} (hS : IsOpen S)
    {ψ e : OpenPartialHomeomorph X ℂ} (hψ : ψ ∈ charts X) (he : e ∈ charts X) {D : Set ℂ}
    (hD : ∀ x ∈ ψ.source, x ∈ S → ψ x ∈ D) {v h g : ℂ → ℂ} (hv : IsWeakDbarSol D v h)
    {a : X → ℂ} (ha : IsSmoothOn S a)
    (hg : LocallyIntegrableOn g (e.target ∩ e.symm ⁻¹' (S ∩ ψ.source)))
    (heq : ∀ z ∈ e.target ∩ e.symm ⁻¹' (S ∩ ψ.source),
      h (ψ (e.symm z)) * conj (deriv (ψ ∘ e.symm) z) = g z) :
    IsWeakDbarSol (e.target ∩ e.symm ⁻¹' (S ∩ ψ.source))
      (fun z ↦ a (e.symm z) * v (ψ (e.symm z)))
      (fun z ↦ a (e.symm z) * g z + v (ψ (e.symm z)) * dbar (a ∘ e.symm) z) := by
  set O := e.target ∩ e.symm ⁻¹' (S ∩ ψ.source)
  have hO : IsOpen O := e.isOpen_inter_preimage_symm (hS.inter ψ.open_source)
  -- the transition map from `e` to `ψ`, on `O`
  set φ := (e.symm.trans ψ).restrOpen O hO
  have hsrc : φ.source = O := by
    refine inter_eq_right.2 fun z hz ↦ ?_
    exact ⟨hz.1, hz.2.2⟩
  have hφ : ∀ z, φ z = ψ (e.symm z) := fun _ ↦ rfl
  have htar : φ.target ⊆ D := fun w hw ↦ by
    have h1 := φ.map_target hw
    rw [hsrc] at h1
    rw [← φ.right_inv hw, hφ]
    exact hD _ h1.2.2 h1.2.1
  have hφd : DifferentiableOn ℂ φ φ.source := fun z hz ↦ by
    rw [hsrc] at hz
    have := differentiableAt_transition he hψ (e.map_target hz.1) hz.2.2
    rw [e.right_inv hz.1] at this
    exact this.differentiableWithinAt
  have hψd : DifferentiableOn ℂ φ.symm φ.target := fun w hw ↦ by
    have h1 := φ.map_target hw
    rw [hsrc] at h1
    have h2 : ψ (e.symm (φ.symm w)) = w := φ.right_inv hw
    have := differentiableAt_transition hψ he h1.2.2 (e.map_target h1.1)
    rw [h2] at this
    exact this.differentiableWithinAt
  have hg' : EqOn g (fun z ↦ h (φ z) * conj (deriv φ z)) φ.source := fun z hz ↦
    (heq z (hsrc ▸ hz)).symm
  have hgi : LocallyIntegrableOn (fun z ↦ h (φ z) * conj (deriv φ z)) φ.source := by
    refine (locallyIntegrableOn_iff φ.open_source.isLocallyClosed).2 fun L hL hLc ↦ ?_
    exact ((hsrc.symm ▸ hg).integrableOn_compact_subset hL hLc).congr_fun (hg'.mono hL)
      hLc.measurableSet
  have hvD := hv.mono htar
  have hcomp := isWeakDbarSol_comp_biholomorphic φ hφd hψd
    (locallyIntegrableOn_comp_biholomorphic φ hφd hψd hvD.1) hgi hvD
  have haO : ContDiffOn ℝ (⊤ : ℕ∞) (a ∘ e.symm) φ.source := by
    refine ((isSmoothOn_iff hS).1 ha e he).mono ?_
    rw [hsrc]
    exact fun z hz ↦ ⟨hz.1, hz.2.1⟩
  have hp := isWeakDbarSol_mul_of_contDiffOn φ.open_source hcomp haO
  rw [← hsrc]
  refine hp.congr φ.open_source.measurableSet (fun _ _ ↦ rfl) fun z hz ↦ ?_
  have h1 : h (ψ (e.symm z)) * conj (deriv φ z) = g z := heq z (hsrc ▸ hz)
  change a (e.symm z) * (h (ψ (e.symm z)) * conj (deriv φ z)) + _ = a (e.symm z) * g z + _
  rw [h1]
  rfl

variable [T2Space X]

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A function which vanishes near a point has a vanishing `∂̄` there, in every chart. -/
private theorem eq_zero_and_dbar_eq_zero {a : X → ℂ} {x : X} (h0 : a =ᶠ[𝓝 x] 0)
    {e : OpenPartialHomeomorph X ℂ} (hx : x ∈ e.source) :
    a x = 0 ∧ dbar (a ∘ e.symm) (e x) = 0 := by
  refine ⟨h0.self_of_nhds, ?_⟩
  have h1 : a ∘ e.symm =ᶠ[𝓝 (e x)] fun _ ↦ 0 := by
    have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hx)
    rw [← e.left_inv hx] at h0
    exact hc.eventually h0
  rw [dbar_congr h1, dbar_const]

omit [T2Space X] in
/-- The weak equation for `a · (v ∘ ψ)` on the domain of `ψ`: there `v ∘ ψ` solves the equation
with datum `ω` where `t < |ψ|`, and `a` vanishes elsewhere. -/
private theorem isWeakDbarSol_end {S : Set X} (hS : IsOpen S)
    {ψ e : OpenPartialHomeomorph X ℂ} (hψ : ψ ∈ charts X) (he : e ∈ charts X)
    (hS1 : ∀ x ∈ ψ.source, x ∈ S → ‖ψ x‖ < 1) {ω : Form01 X}
    (hω : LocallyIntegrableOn (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S)) {t : ℝ} {v : ℂ → ℂ}
    (hv : IsWeakDbarSol (ball 0 1) v
      ({z : ℂ | t < ‖z‖ ∧ ‖z‖ < 1}.indicator (ω.coeff ψ ∘ ψ.symm)))
    {a : X → ℂ} (ha : IsSmoothOn S a) (ha0 : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ t → a x = 0) :
    IsWeakDbarSol (e.target ∩ e.symm ⁻¹' (S ∩ ψ.source)) (fun z ↦ a (e.symm z) * v (ψ (e.symm z)))
      (fun z ↦ a (e.symm z) * ω.coeff e (e.symm z)
        + v (ψ (e.symm z)) * dbar (a ∘ e.symm) z) := by
  set O := e.target ∩ e.symm ⁻¹' (S ∩ ψ.source)
  have hO : IsOpen O := e.isOpen_inter_preimage_symm (hS.inter ψ.open_source)
  set B := O ∩ (fun z ↦ ψ (e.symm z)) ⁻¹' {w | t < ‖w‖}
  have hB : IsOpen B := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hO (isOpen_lt continuous_const continuous_norm)
    exact ψ.continuousOn.comp (e.continuousOn_symm.mono inter_subset_left) fun _ hz ↦ hz.2.2
  have hg : LocallyIntegrableOn (B.indicator (ω.coeff e ∘ e.symm)) O := by
    have h1 : LocallyIntegrableOn (ω.coeff e ∘ e.symm) O :=
      hω.mono_set fun z hz ↦ ⟨hz.1, hz.2.1⟩
    refine (locallyIntegrableOn_iff hO.isLocallyClosed).2 fun L hL hLc ↦ ?_
    exact (h1.integrableOn_compact_subset hL hLc).indicator hB.measurableSet
  have h := isWeakDbarSol_mul_comp hS hψ he (D := ball 0 1)
    (fun x hx h ↦ mem_ball_zero_iff.2 (hS1 x hx h)) hv ha hg fun z hz ↦ ?_
  · refine h.congr hO.measurableSet (fun _ _ ↦ rfl) fun z hz ↦ ?_
    change a (e.symm z) * B.indicator (ω.coeff e ∘ e.symm) z + _
      = a (e.symm z) * ω.coeff e (e.symm z) + _
    by_cases ht : t < ‖ψ (e.symm z)‖
    · rw [indicator_of_mem (show z ∈ B from ⟨hz, ht⟩), Function.comp_apply]
    · rw [ha0 _ hz.2.2 (not_lt.1 ht), zero_mul, zero_mul]
  have hc := ω.change e he ψ hψ (e.symm z) (e.map_target hz.1) hz.2.2
  rw [e.right_inv hz.1] at hc
  by_cases ht : t < ‖ψ (e.symm z)‖
  · rw [indicator_of_mem (show ψ (e.symm z) ∈ {z : ℂ | t < ‖z‖ ∧ ‖z‖ < 1} from
        ⟨ht, hS1 _ hz.2.2 hz.2.1⟩), indicator_of_mem (show z ∈ B from ⟨hz, ht⟩),
      Function.comp_apply, Function.comp_apply, ψ.left_inv hz.2.2, hc]
  · have h1 : ψ (e.symm z) ∉ {z : ℂ | t < ‖z‖ ∧ ‖z‖ < 1} := fun h ↦ ht h.1
    have h2 : z ∉ B := fun h ↦ ht h.2
    rw [indicator_of_notMem h1, indicator_of_notMem h2, zero_mul]

omit [T2Space X] in
/-- The solution near an end is continuous, and its datum is locally bounded, if `v ∘ ψ` is
continuous and `ω` is locally bounded. -/
private theorem continuous_end_solution {S Q : Set X} (hS : IsOpen S)
    {ψ : OpenPartialHomeomorph X ℂ} (hQ : IsClosed Q) (hQψ : Q ⊆ ψ.source)
    {w : X → ℂ} (hw : ContinuousOn w (ψ.source ∩ S)) {a : X → ℂ} (has : IsSmoothOn S a)
    (haQ : ∀ x ∉ Q, a =ᶠ[𝓝 x] 0) {ω : Form01 X} (hω : ω.IsLocBddOn S) :
    ContinuousOn (fun x ↦ a x * w x) S ∧
      (ω.mulFun a + (Form01.dbar a).mulFun w).IsLocBddOn S := by
  refine ⟨fun x hx ↦ ?_, (hω.mulFun hS has.continuousOn).add
    (Form01.IsLocBddOn.of_continuousOn hS fun e he z hz ↦ ?_)⟩
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hxψ : x ∈ ψ.source
    · exact (has.continuousOn.continuousAt (hS.mem_nhds hx)).mul
        (hw.continuousAt ((ψ.open_source.inter hS).mem_nhds ⟨hxψ, hx⟩))
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [haQ x fun h ↦ hxψ (hQψ h)] with y hy
      simp [hy]
  have hΩ : IsOpen (e.target ∩ e.symm ⁻¹' S) := e.isOpen_inter_preimage_symm hS
  have hda : ContinuousOn (dbar (a ∘ e.symm)) (e.target ∩ e.symm ⁻¹' S) :=
    continuousOn_dbar hΩ (((isSmoothOn_iff hS).1 has e he).of_le (by exact_mod_cast le_top))
  refine ContinuousAt.continuousWithinAt ?_
  have hes : ContinuousAt e.symm z := e.continuousAt_symm hz.1
  by_cases hzψ : e.symm z ∈ ψ.source
  · have h1 : ContinuousAt (fun z ↦ w (e.symm z) * dbar (a ∘ e.symm) z) z :=
      ((hw.continuousAt ((ψ.open_source.inter hS).mem_nhds ⟨hzψ, hz.2⟩)).comp
        (f := e.symm) hes).mul (hda.continuousAt (hΩ.mem_nhds hz))
    refine h1.congr ?_
    filter_upwards [e.open_target.mem_nhds hz.1] with y hy
    simp only [Function.comp_apply, Form01.coeff_mulFun, Form01.dbar, e.right_inv hy]
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [e.open_target.mem_nhds hz.1,
      hes.preimage_mem_nhds (hQ.isOpen_compl.mem_nhds fun h ↦ hzψ (hQψ h))] with y hy hyQ
    have h := (eq_zero_and_dbar_eq_zero (haQ _ hyQ) (e.map_target hy)).2
    simp only [Function.comp_apply, Form01.coeff_mulFun, Form01.dbar, h, mul_zero]

/-- A cut-off of the end `i`: smooth on `S`, zero near the points outside `{t < |ψ| < 1}`, one near
the points of a smaller funnel. -/
private theorem exists_end_cutOff (S : FiniteSurface X) (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ (a : X → ℂ) (Q : Set X) (ρ : ℝ), IsSmoothOn S.carrier a ∧ IsClosed Q ∧
      Q ⊆ (S.collar i).source ∧ (∀ x ∉ Q, a =ᶠ[𝓝 x] 0) ∧
      (∀ x ∈ (S.collar i).source, ‖S.collar i x‖ ≤ t → x ∉ Q) ∧ ρ < 1 ∧
      ∀ x ∈ S.funnel i ρ, a =ᶠ[𝓝 x] 1 := by
  obtain ⟨t1, ht1, ht1'⟩ := exists_between ht.2
  have ht1m : t1 ∈ Ioo (S.inner i) 1 := ⟨ht.1.trans ht1, ht1'⟩
  set s := 2 * TauCeti.hyperbolicDist 0 (t1 : ℂ) + 1
  have hs : 2 * TauCeti.hyperbolicDist 0 (t1 : ℂ) < s := lt_add_one _
  have hann : {z : ℂ | t1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ⊆ (S.collar i).target := fun z hz ↦ by
    rw [S.collar_target i]
    exact ⟨ht1m.1.trans_le hz.1,
      hz.2.trans_lt ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
  set Q := (S.collar i).symm '' {z : ℂ | t1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hQ : IsClosed Q := by
    refine (IsCompact.image_of_continuousOn ?_ ((S.collar i).continuousOn_symm.mono hann)).isClosed
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz ↦ by simpa using hz.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  set ρ := max (Real.tanh ((s + 1) / 2)) t1
  refine ⟨fun x ↦ (S.cutOff i s 1 x : ℂ), Q, ρ, ?_, hQ, ?_, fun x hx ↦ ?_, fun x hx h ↦ ?_,
    max_lt (Real.tanh_lt_one _) ht1', fun x hx ↦ ?_⟩
  · have := S.isSmoothOn_cutOff_mul (i := i) (s := s) (T := 1) ht1m hs zero_le_one
      (f := fun _ ↦ 1) (mdifferentiableOn_const (c := (1 : ℂ)))
    simpa only [mul_one] using this
  · exact image_subset_iff.2 fun z hz ↦ (S.collar i).map_target (hann hz)
  · filter_upwards [hQ.isOpen_compl.mem_nhds hx] with y hy
    rw [FiniteSurface.cutOff_of_notMem_funnel ht1m hs zero_le_one, Complex.ofReal_zero,
      Pi.zero_apply]
    exact fun h ↦ hy ⟨S.collar i y, ⟨h.2.1.le, h.2.2.le⟩, (S.collar i).left_inv h.1⟩
  · rintro ⟨z, hz, rfl⟩
    rw [(S.collar i).right_inv (hann hz)] at h
    exact (hz.1.trans h).not_gt ht1
  · filter_upwards [(S.isOpen_funnel ρ).mem_nhds hx] with y hy
    have hyf : y ∈ S.funnel i (S.inner i) :=
      FiniteSurface.funnel_anti (ht1m.1.le.trans (le_max_right _ _)) hy
    rw [FiniteSurface.cutOff_eq_one one_pos hyf, Complex.ofReal_one, Pi.one_apply]
    have h1 : Real.tanh ((s + 1) / 2) < ‖S.collar i y‖ := (le_max_left _ _).trans_lt hy.2.1
    have h2 := Real.strictMonoOn_artanh ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      ⟨(neg_one_lt_zero).trans_le (norm_nonneg _), hy.2.2⟩ h1
    rw [Real.artanh_tanh] at h2
    rw [two_mul_hyperbolicDist_zero]
    linarith

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The coefficient of `ω` in the coordinate of the end `i`, restricted to `t < |ζ| < 1`, is
locally integrable in the disc. -/
private theorem locallyIntegrableOn_end_data (S : FiniteSurface X) (i : Fin S.numEnds)
    {ω : Form01 X} (hψ : S.collar i ∈ charts X)
    (hω : ∀ e ∈ charts X,
      LocallyIntegrableOn (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S.carrier))
    {t : ℝ} (ht : S.inner i < t) :
    LocallyIntegrableOn
      ({z : ℂ | t < ‖z‖ ∧ ‖z‖ < 1}.indicator (ω.coeff (S.collar i) ∘ (S.collar i).symm))
      (ball 0 1) := by
  set ψ := S.collar i with hψdef
  set A := {z : ℂ | t < ‖z‖ ∧ ‖z‖ < 1}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  refine (locallyIntegrableOn_iff isOpen_ball.isLocallyClosed).2 fun L hL hLc ↦ ?_
  set L' := L ∩ {z : ℂ | t ≤ ‖z‖}
  have hL' : IsCompact L' := hLc.inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : L' ⊆ ψ.target ∩ ψ.symm ⁻¹' S.carrier := fun z hz ↦ by
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hL hz.1)
    have hzt : z ∈ ψ.target := by
      rw [hψdef, S.collar_target i]
      exact ⟨ht.trans_le hz.2, h1.trans ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
    refine ⟨hzt, (S.mem_carrier_iff i _ (ψ.map_target hzt)).2 ?_⟩
    rw [← hψdef, ψ.right_inv hzt]
    exact h1
  have h := ((hω ψ hψ).integrableOn_compact_subset hsub hL').indicator hA.measurableSet
  refine h.of_forall_sdiff_eq_zero hLc.measurableSet fun z hz ↦
    indicator_of_notMem (fun hzA : z ∈ A ↦ hz.2 ⟨hz.1, hzA.1.le⟩) _

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The coefficient of a locally bounded form in the coordinate of the end `i`, restricted to
`t < |ζ| < 1`, is bounded on the smaller closed discs. -/
private theorem bounded_end_data (S : FiniteSurface X) (i : Fin S.numEnds) {ω : Form01 X}
    (hψ : S.collar i ∈ charts X) (hω : ω.IsLocBddOn S.carrier) {t : ℝ} (ht : S.inner i < t) :
    ∀ r < 1, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) r,
      ‖{z : ℂ | t < ‖z‖ ∧ ‖z‖ < 1}.indicator
        (ω.coeff (S.collar i) ∘ (S.collar i).symm) z‖ ≤ M := by
  intro r hr
  set ψ := S.collar i with hψdef
  set L := {z : ℂ | t ≤ ‖z‖ ∧ ‖z‖ ≤ r}
  have hL : IsCompact L := by
    refine (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset ?_ fun z hz ↦ by simpa using hz.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hLt : L ⊆ ψ.target := fun z hz ↦ by
    rw [hψdef, S.collar_target i]
    exact ⟨ht.trans_le hz.1, (hz.2.trans_lt hr).trans
      ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
  have hsub : ψ.symm '' L ⊆ ψ.source ∩ S.carrier := image_subset_iff.2 fun z hz ↦ by
    refine ⟨ψ.map_target (hLt hz), (S.mem_carrier_iff i _ (ψ.map_target (hLt hz))).2 ?_⟩
    rw [← hψdef, ψ.right_inv (hLt hz)]
    exact hz.2.trans_lt hr
  obtain ⟨M, hM⟩ := hω.bdd ψ hψ _ hsub
    (hL.image_of_continuousOn (ψ.continuousOn_symm.mono hLt))
  refine ⟨max M 0, fun z hz ↦ ?_⟩
  by_cases hzA : z ∈ {z : ℂ | t < ‖z‖ ∧ ‖z‖ < 1}
  · rw [indicator_of_mem hzA]
    exact (hM _ (mem_image_of_mem _ ⟨hzA.1.le, mem_closedBall_zero_iff.1 hz⟩)).trans
      (le_max_left _ _)
  · rw [indicator_of_notMem hzA, norm_zero]
    exact le_max_right _ _

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- Glueing: `u` and `η` vanish off a closed set `Q` which is contained in the open domain `W` of a
coordinate, so it is enough to solve the equation on `W`. -/
private theorem isWeakSol_of_vanish {S W Q : Set X} (hS : IsOpen S) (hW : IsOpen W)
    (hQ : IsClosed Q) (hQW : Q ⊆ W) {u : X → ℂ} {η : Form01 X} (hu0 : ∀ x ∉ Q, u x = 0)
    (hη0 : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∉ Q → η.coeff e x = 0)
    (h : ∀ e ∈ charts X,
      IsWeakDbarSol (e.target ∩ e.symm ⁻¹' (S ∩ W)) (u ∘ e.symm) (η.coeff e ∘ e.symm)) :
    IsWeakSol S u η := by
  intro e he
  set O : Bool → Set ℂ := fun b ↦ e.target ∩ e.symm ⁻¹' (S ∩ cond b W Qᶜ)
  have hOo : ∀ b, IsOpen (O b) := fun b ↦ by
    refine e.isOpen_inter_preimage_symm (hS.inter ?_)
    cases b
    exacts [hQ.isOpen_compl, hW]
  have hU : ⋃ b, O b = e.target ∩ e.symm ⁻¹' S := by
    refine Subset.antisymm (iUnion_subset fun b z hz ↦ ⟨hz.1, hz.2.1⟩) fun z hz ↦ ?_
    by_cases h : e.symm z ∈ Q
    · exact mem_iUnion.2 ⟨true, hz.1, hz.2, hQW h⟩
    · exact mem_iUnion.2 ⟨false, hz.1, hz.2, h⟩
  have hsolO : ∀ b, IsWeakDbarSol (O b) (u ∘ e.symm) (η.coeff e ∘ e.symm) := by
    rintro (_ | _)
    · refine ((differentiableOn_const (0 : ℂ)).isWeakDbarSol_zero (hOo false)).congr
        (hOo false).measurableSet (fun z hz ↦ ?_) fun z hz ↦ ?_
      · exact (hu0 _ hz.2.2).symm
      · exact (hη0 e he _ (e.map_target hz.1) hz.2.2).symm
    · exact h e he
  rw [← hU]
  exact isWeakDbarSol_iUnion hOo hsolO

/-- The solution near the end `i`: a function `u` which solves `∂̄u = η` weakly, where `η` agrees
with `ω` near the boundary curve `i` and vanishes off the domain of its coordinate. If `ω` is
locally bounded, `u` is continuous and `η` is locally bounded. -/
private theorem exists_end_weakSol (S : FiniteSurface X) (i : Fin S.numEnds) {ω : Form01 X}
    (hω : ∀ e ∈ charts X,
      LocallyIntegrableOn (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S.carrier)) :
    ∃ (u : X → ℂ) (η : Form01 X) (ρ : ℝ), IsWeakSol S.carrier u η ∧
      (ω.IsLocBddOn S.carrier → ContinuousOn u S.carrier ∧ η.IsLocBddOn S.carrier) ∧ ρ < 1 ∧
      (∀ e ∈ charts X, ∀ x ∈ e.source, x ∈ S.funnel i ρ → η.coeff e x = ω.coeff e x) ∧
      ∀ e ∈ charts X, ∀ x ∈ e.source, x ∉ (S.collar i).source → η.coeff e x = 0 := by
  have hS := S.isOpen_carrier
  obtain ⟨t, ht⟩ := exists_between (S.inner_mem i).2
  have hψ : S.collar i ∈ charts X := S.collar_mem i
  obtain ⟨v, hv, hvc⟩ :=
    exists_isWeakDbarSol_ball (locallyIntegrableOn_end_data S i hψ hω ht.1)
  obtain ⟨a, Q, ρ, has, hQ, hQψ, haQ, hat, hρ, haρ⟩ := exists_end_cutOff S i ht
  set ψ := S.collar i
  have hS1 : ∀ x ∈ ψ.source, x ∈ S.carrier → ψ x ∈ ball (0 : ℂ) 1 := fun x hx h ↦
    mem_ball_zero_iff.2 ((S.mem_carrier_iff i x hx).1 h)
  set u : X → ℂ := fun x ↦ a x * v (ψ x) with hu
  set η := ω.mulFun a + (Form01.dbar a).mulFun fun x ↦ v (ψ x)
  have hηc : ∀ e x, η.coeff e x = a x * ω.coeff e x + v (ψ x) * dbar (a ∘ e.symm) (e x) :=
    fun _ _ ↦ rfl
  -- near the points off `Q` both `a` and `∂̄a` vanish
  have hout : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∉ Q → a x = 0 ∧ dbar (a ∘ e.symm) (e x) = 0 :=
    fun e _ x hx hxQ ↦ eq_zero_and_dbar_eq_zero (haQ x hxQ) hx
  have hηQ : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∉ Q → η.coeff e x = 0 := fun e he x hx hxQ ↦ by
    rw [hηc, (hout e he x hx hxQ).1, (hout e he x hx hxQ).2, zero_mul, mul_zero, add_zero]
  have hsol : IsWeakSol S.carrier u η := by
    refine isWeakSol_of_vanish hS ψ.open_source hQ hQψ (fun x hx ↦ ?_) hηQ fun e he ↦ ?_
    · simp only [hu, (haQ x hx).self_of_nhds, Pi.zero_apply, zero_mul]
    have h := isWeakDbarSol_end hS hψ he (fun x hx h ↦ (S.mem_carrier_iff i x hx).1 h)
      (hω e he) hv has fun x hx hxt ↦ (haQ x (hat x hx hxt)).self_of_nhds
    refine h.congr (e.isOpen_inter_preimage_symm (hS.inter ψ.open_source)).measurableSet
      (fun _ _ ↦ rfl) fun z hz ↦ ?_
    rw [Function.comp_apply, hηc, e.right_inv hz.1]
  refine ⟨u, η, ρ, hsol, fun hb ↦ ?_, hρ, fun e _ x hx hxρ ↦ ?_, fun e he x hx hxψ ↦
    hηQ e he x hx fun h ↦ hxψ (hQψ h)⟩
  · have hvb := hvc (bounded_end_data S i hψ hb ht.1)
    exact continuous_end_solution hS hQ hQψ
      (hvb.comp (ψ.continuousOn.mono inter_subset_left) fun x hx ↦ hS1 x hx.1 hx.2) has haQ hb
  have h1 := haρ x hxρ
  have h2 : a ∘ e.symm =ᶠ[𝓝 (e x)] fun _ ↦ 1 := by
    have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hx)
    rw [← e.left_inv hx] at h1
    exact hc.eventually h1
  rw [hηc, h1.self_of_nhds, dbar_congr h2, dbar_const, Pi.one_apply, one_mul, mul_zero, add_zero]

omit [T2Space X] in
/-- The error term `(H ∘ c) ∂̄a` of a cut-off is smooth if `H` is holomorphic off the compact set
`M` and `a` is one near it. -/
private theorem isSmoothOn_cutOff_error {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ charts X)
    {L O Q : Set X} (hM : IsCompact (c '' L)) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (c.target ∩ (c '' L)ᶜ)) (hO : IsOpen O) {a : X → ℂ}
    (ha1 : ∀ x ∈ O, a x = 1) (hLO : L ⊆ O) (hLc : L ⊆ c.source) (hQ : IsClosed Q)
    (hQc : Q ⊆ c.source) (haQ : ∀ x ∉ Q, a =ᶠ[𝓝 x] 0) (ha : IsSmoothOn univ a) :
    ((Form01.dbar a).mulFun fun x ↦ H (c x)).IsSmoothOn univ := by
  refine Form01.isSmoothOn_mulFun_of_locally isOpen_univ fun x _ ↦ ?_
  by_cases hxL : x ∈ L
  · refine ⟨O, hO, hLO hxL, .inr fun y hy e _ hye ↦ ?_⟩
    have h1 : a ∘ e.symm =ᶠ[𝓝 (e y)] fun _ ↦ 1 := by
      have hcont : ContinuousAt e.symm (e y) := e.continuousAt_symm (e.map_source hye)
      have h : ∀ᶠ w in 𝓝 y, a w = 1 := by
        filter_upwards [hO.mem_nhds hy] with w hw using ha1 w hw
      rw [← e.left_inv hye] at h
      exact hcont.eventually h
    change H (c y) * dbar (a ∘ e.symm) (e y) = 0
    rw [dbar_congr h1, dbar_const, mul_zero]
  by_cases hxc : x ∈ c.source
  swap
  · refine ⟨Qᶜ, hQ.isOpen_compl, fun h ↦ hxc (hQc h), .inr fun y hy e _ hye ↦ ?_⟩
    change H (c y) * dbar (a ∘ e.symm) (e y) = 0
    rw [(eq_zero_and_dbar_eq_zero (haQ y hy) hye).2, mul_zero]
  -- near the other points of the domain of `c` both factors are smooth
  set W := c.source ∩ c ⁻¹' (c.target ∩ (c '' L)ᶜ)
  have hW : IsOpen W :=
    c.isOpen_inter_preimage (c.open_target.inter hM.isClosed.isOpen_compl)
  have hxW : x ∈ W := by
    refine ⟨hxc, c.map_source hxc, fun ⟨y, hy, hyx⟩ ↦ hxL ?_⟩
    rwa [c.injOn (hLc hy) hxc hyx] at hy
  have hHc : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ H (c y)) W :=
    hH.mdifferentiableOn.comp
      (((contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn one_ne_zero).mono
        inter_subset_left) fun _ hy ↦ hy.2
  exact ⟨W, hW, hxW, .inl ⟨hHc.isSmoothOn hW,
    (Form01.isSmoothOn_dbar isOpen_univ ha).mono (subset_univ _)⟩⟩

omit [T2Space X] in
/-- The cut-off Cauchy transform solves the equation on the domain of its chart, with the error
term `(H ∘ c) ∂̄a`. -/
private theorem isWeakDbarSol_piece {S : Set X} (hS : IsOpen S)
    {c e : OpenPartialHomeomorph X ℂ} (hc : c ∈ charts X) (he : e ∈ charts X) {θ : Form01 X}
    (hθ : LocallyIntegrableOn (θ.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S)) {O : Set X}
    {χ : X → ℂ} {v H : ℂ → ℂ}
    (hv : IsWeakDbarSol univ v ((c '' tsupport χ).indicator
      fun z ↦ χ (c.symm z) * θ.coeff c (c.symm z)))
    (hvH : EqOn v H (c.target ∩ (c '' tsupport χ)ᶜ)) (hχ : IsSmoothOn univ χ)
    {a : X → ℂ} (ha : IsSmoothOn univ a) (hO : IsOpen O) (ha1 : ∀ x ∈ O, a x = 1)
    (hLO : tsupport χ ⊆ O) (hLc : tsupport χ ⊆ c.source) :
    IsWeakDbarSol (e.target ∩ e.symm ⁻¹' (S ∩ c.source)) ((fun x ↦ a x * v (c x)) ∘ e.symm)
      ((θ.mulFun χ + (Form01.dbar a).mulFun fun x ↦ H (c x)).coeff e ∘ e.symm) := by
  set W := e.target ∩ e.symm ⁻¹' (S ∩ c.source)
  have hW : IsOpen W := e.isOpen_inter_preimage_symm (hS.inter c.open_source)
  have hg : LocallyIntegrableOn (fun z ↦ χ (e.symm z) * θ.coeff e (e.symm z)) W := by
    refine LocallyIntegrableOn.continuousOn_mul (hθ.mono_set fun z hz ↦ ⟨hz.1, hz.2.1⟩)
      ?_ hW.isLocallyClosed
    exact hχ.continuousOn.comp (e.continuousOn_symm.mono inter_subset_left) (mapsTo_univ _ _)
  have h := isWeakDbarSol_mul_comp hS hc he (D := univ) (fun _ _ _ ↦ mem_univ _) hv
    (ha.mono (subset_univ _)) hg fun z hz ↦ ?_
  · refine h.congr hW.measurableSet (fun _ _ ↦ rfl) fun z hz ↦ ?_
    set x := e.symm z
    have hzx : e x = z := e.right_inv hz.1
    change a x * (χ x * θ.coeff e x) + v (c x) * dbar (a ∘ e.symm) z
      = χ x * θ.coeff e x + H (c x) * dbar (a ∘ e.symm) (e x)
    rw [hzx]
    by_cases hx : x ∈ tsupport χ
    · have h1 : a ∘ e.symm =ᶠ[𝓝 z] fun _ ↦ 1 := by
        have h2 : ∀ᶠ y in 𝓝 x, a y = 1 := by
          filter_upwards [hO.mem_nhds (hLO hx)] with y hy using ha1 y hy
        exact (e.continuousAt_symm hz.1).eventually h2
      rw [ha1 x (hLO hx), dbar_congr h1, dbar_const, one_mul, mul_zero, mul_zero]
    · have hcx : c x ∈ c.target ∩ (c '' tsupport χ)ᶜ := by
        refine ⟨c.map_source hz.2.2, fun ⟨y, hy, hyx⟩ ↦ hx ?_⟩
        rwa [c.injOn (hLc hy) hz.2.2 hyx] at hy
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero, hvH hcx]
  -- the datum of the Cauchy transform, pulled back to `e`
  set x := e.symm z
  have hco := θ.change e he c hc x (e.map_target hz.1) hz.2.2
  rw [e.right_inv hz.1] at hco
  by_cases hx : x ∈ tsupport χ
  · rw [indicator_of_mem (mem_image_of_mem c hx), c.left_inv hz.2.2, hco, mul_assoc]
  · have h1 : c x ∉ c '' tsupport χ := fun ⟨y, hy, hyx⟩ ↦ hx (by
      rwa [c.injOn (hLc hy) hz.2.2 hyx] at hy)
    rw [indicator_of_notMem h1, image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

variable [CompactSpace X] [ConnectedSpace X]

omit [ConnectedSpace X] in
/-- After solving the equation near all the ends, the remaining datum has compact support in
`S`. -/
private theorem exists_compact_remainder (S : FiniteSurface X) {ω : Form01 X}
    (hω : ∀ e ∈ charts X,
      LocallyIntegrableOn (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S.carrier)) :
    ∃ (u : X → ℂ) (η : Form01 X) (K : Set X), IsCompact K ∧ K ⊆ S.carrier ∧
      IsWeakSol S.carrier u η ∧
      (∀ e ∈ charts X, ∀ x ∈ e.source, x ∈ S.carrier → x ∉ K → η.coeff e x = ω.coeff e x) ∧
      (ω.IsLocBddOn S.carrier → ContinuousOn u S.carrier ∧ η.IsLocBddOn S.carrier) := by
  have hS := S.isOpen_carrier
  choose u η ρ hsol hbdd hρ hnear hfar using fun i ↦ exists_end_weakSol S i hω
  obtain ⟨τ, hτ, -, hρτ⟩ := exists_lt_one_forall_lt hρ zero_lt_one
  refine ⟨∑ i, u i, ∑ i, η i, S.core τ, S.isCompact_core isClosed_closure.isCompact hτ,
    sdiff_subset, isWeakSol_sum hS _ fun i _ ↦ hsol i, fun e he x hx hxS hxK ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, x ∈ S.funnel j τ := by
      by_contra h
      exact hxK ⟨hxS, fun hu ↦ h (mem_iUnion.1 hu)⟩
    rw [Form01.coeff_sum, Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp),
      hnear j e he x hx (FiniteSurface.funnel_anti (hρτ j).le hj)]
    exact hfar i e he x hx fun h ↦ (S.disjoint_collar hij).ne_of_mem h hj.1 rfl
  · have e : (∑ i, u i) = fun x ↦ ∑ i, u i x := funext fun x ↦ Finset.sum_apply _ _ _
    rw [e]
    exact ⟨continuousOn_finsetSum _ fun i _ ↦ ((hbdd i) hb).1,
      Form01.IsLocBddOn.sum hS _ fun i _ ↦ ((hbdd i) hb).2⟩

/-- **Lemma 3**, first sentence, weak form: for a form with measurable and locally bounded
coefficients on `S` there is a continuous weak solution of `∂̄u = ω` on `S`. -/
theorem exists_isWeakSol_of_isLocBddOn (S : FiniteSurface X) {ω : Form01 X}
    (hω : ω.IsLocBddOn S.carrier) :
    ∃ u : X → ℂ, ContinuousOn u S.carrier ∧ IsWeakSol S.carrier u ω := by
  have hS := S.isOpen_carrier
  obtain ⟨u₀, η, K, hK, hKS, hsol, hnear, hbdd⟩ :=
    exists_compact_remainder S fun e he ↦ hω.locallyIntegrableOn hS he
  obtain ⟨hu₀, hηb⟩ := hbdd hω
  set ω' := ω + (-1 : ℂ) • η
  have hco : ∀ e x, ω'.coeff e x = ω.coeff e x - η.coeff e x := fun e x ↦ by
    change ω.coeff e x + (-1) * η.coeff e x = _
    rw [neg_one_mul, ← sub_eq_add_neg]
  have hω'b : ω'.IsLocBddOn S.carrier :=
    hω.add (Form01.IsLocBddOn.mulFun hS hηb continuousOn_const)
  have h0 : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∈ S.carrier → x ∉ K → ω'.coeff e x = 0 :=
    fun e he x hx hxS hxK ↦ by rw [hco, hnear e he x hx hxS hxK, sub_self]
  set ω'' := ω'.mulFun (K.indicator fun _ ↦ 1)
  have hω'' : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∈ S.carrier → ω''.coeff e x = ω'.coeff e x := by
    intro e he x hx hxS
    by_cases hxK : x ∈ K
    · rw [Form01.coeff_mulFun, indicator_of_mem hxK, one_mul]
    · rw [Form01.coeff_mulFun, indicator_of_notMem hxK, zero_mul, h0 e he x hx hxS hxK]
  have hadm : ω''.IsAdm K := by
    refine ⟨fun e _ x _ hxK ↦ ?_, fun e he ↦ ?_, fun e he L hL hLc ↦ ?_⟩
    · rw [Form01.coeff_mulFun, indicator_of_notMem hxK, zero_mul]
    · have h : e.target.indicator (ω''.coeff e ∘ e.symm)
          = (e.target ∩ e.symm ⁻¹' S.carrier).indicator (ω'.coeff e ∘ e.symm) := by
        funext z
        by_cases hz : z ∈ e.target
        swap
        · have h1 : z ∉ e.target ∩ e.symm ⁻¹' S.carrier := fun h ↦ hz h.1
          rw [indicator_of_notMem hz, indicator_of_notMem h1]
        by_cases hzS : e.symm z ∈ S.carrier
        · rw [indicator_of_mem hz,
            indicator_of_mem (show z ∈ e.target ∩ e.symm ⁻¹' S.carrier from ⟨hz, hzS⟩)]
          exact hω'' e he _ (e.map_target hz) hzS
        · have h1 : z ∉ e.target ∩ e.symm ⁻¹' S.carrier := fun h ↦ hzS h.2
          have h2 : e.symm z ∉ K := fun h ↦ hzS (hKS h)
          rw [indicator_of_mem hz, indicator_of_notMem h1, Function.comp_apply,
            Form01.coeff_mulFun, indicator_of_notMem h2, zero_mul]
      rw [h]
      exact hω'b.meas e he
    · obtain ⟨M, hM⟩ := hω'b.bdd e he (L ∩ K) (fun x hx ↦ ⟨hL hx.1, hKS hx.2⟩)
        (hLc.inter_right hK.isClosed)
      refine ⟨max M 0, fun x hx ↦ ?_⟩
      by_cases hxK : x ∈ K
      · rw [hω'' e he x (hL hx) (hKS hxK)]
        exact (hM x ⟨hx, hxK⟩).trans (le_max_left _ _)
      · rw [Form01.coeff_mulFun, indicator_of_notMem hxK, zero_mul, norm_zero]
        exact le_max_right _ _
  obtain ⟨p, hp⟩ := S.exists_notMem_closure
  obtain ⟨m, T, -, -, hT⟩ := exists_dbar_operator hS (fun h ↦ hp (h ▸ mem_univ p)) hK hKS
  obtain ⟨hTc, hTs, -, -⟩ := hT ω'' hadm
  refine ⟨T ω'' + u₀, hTc.add hu₀, isWeakSol_congr_form hS (hTs.add hsol) fun e he x hx ↦ ?_⟩
  rw [Form01.coeff_add, hω'' e he x hx.1 hx.2, hco, sub_add_cancel]

/-- **Lemma 3**, first sentence: for every smooth `(0,1)`-form `ω` on `S` there is a smooth
solution of `∂̄u = ω` on `S`. -/
theorem exists_isDbarSol_of_isSmoothOn (S : FiniteSurface X) {ω : Form01 X}
    (hω : ω.IsSmoothOn S.carrier) :
    ∃ u : X → ℂ, IsSmoothOn S.carrier u ∧ IsDbarSol S.carrier u ω := by
  have hS := S.isOpen_carrier
  have hωb : ω.IsLocBddOn S.carrier :=
    Form01.IsLocBddOn.of_continuousOn hS fun e he ↦ (hω e he).continuousOn
  obtain ⟨u, huc, hu⟩ := exists_isWeakSol_of_isLocBddOn S hωb
  -- near each point, `u` is a holomorphic function plus a smooth solution
  have hloc : ∀ x ∈ S.carrier, ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ S.carrier ∧
      IsSmoothOn O u ∧ IsDbarSol O u ω := by
    intro x hx
    obtain ⟨χ, hχs, -, -, hχt, O, hO, hxO, hχ1⟩ := exists_partition_of_isCompact
      (isCompact_singleton (x := x)) (U := fun _ : Unit ↦ S.carrier) (fun _ ↦ hS)
      (singleton_subset_iff.2 (mem_iUnion.2 ⟨(), hx⟩))
    set a : X → ℂ := fun y ↦ (χ () y : ℂ)
    set K := tsupport (χ ())
    have hK : IsCompact K := (isClosed_tsupport _).isCompact
    have haK : ∀ y ∉ K, a y = 0 := fun y hy ↦ by
      simp only [a, image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero]
    have hsm : (ω.mulFun a).IsSmoothOn univ := by
      refine Form01.isSmoothOn_mulFun_of_locally isOpen_univ fun y _ ↦ ?_
      by_cases hyS : y ∈ S.carrier
      · exact ⟨S.carrier, hS, hyS, .inl ⟨(hχs ()).mono (subset_univ _), hω⟩⟩
      refine ⟨Kᶜ, hK.isClosed.isOpen_compl, fun h ↦ hyS (hχt () h),
        .inr fun z hz e _ _ ↦ ?_⟩
      rw [haK z hz, zero_mul]
    have hadm : (ω.mulFun a).IsAdm K :=
      hsm.isAdm fun e _ y _ hy ↦ by rw [Form01.coeff_mulFun, haK y hy, zero_mul]
    obtain ⟨p, hp⟩ := S.exists_notMem_closure
    obtain ⟨m, T, -, -, hT⟩ :=
      exists_dbar_operator hS (fun h ↦ hp (h ▸ mem_univ p)) hK (hχt ())
    obtain ⟨hTc, hTw, hTs, -⟩ := hT _ hadm
    obtain ⟨hTsm, hTd⟩ := hTs hsm
    set W := O ∩ S.carrier
    have hW : IsOpen W := hO.inter hS
    set h : X → ℂ := u - T (ω.mulFun a)
    have hholo : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h W := by
      refine IsWeakSol.mdifferentiableOn hW (fun e he ↦ ?_)
        ((huc.sub hTc).mono inter_subset_right)
      have hsub : e.target ∩ e.symm ⁻¹' W ⊆ e.target ∩ e.symm ⁻¹' S.carrier :=
        fun z hz ↦ ⟨hz.1, hz.2.2⟩
      have hd := ((hu e he).mono hsub).sub ((hTw e he).mono hsub)
      refine hd.congr (e.isOpen_inter_preimage_symm hW).measurableSet (fun _ _ ↦ rfl)
        fun z hz ↦ ?_
      have h1 : χ () (e.symm z) = 1 := by
        simpa using hχ1 _ hz.2.1
      simp only [a, Pi.sub_apply, Function.comp_apply, Form01.coeff_mulFun, h1,
        Complex.ofReal_one, one_mul, sub_self]
      rfl
    have huh : u = h + T (ω.mulFun a) := (sub_add_cancel _ _).symm
    refine ⟨W, hW, ⟨hxO rfl, hx⟩, inter_subset_right, ?_, fun e he y hy ↦ ?_⟩
    · rw [huh]
      exact ContMDiffOn.add (hholo.isSmoothOn hW) (hTsm.mono inter_subset_right)
    · have hd := ((isDbarSol_zero_iff hW).2 hholo).add
        (fun e he y (hy : y ∈ e.source ∩ W) ↦ hTd e he y ⟨hy.1, hy.2.2⟩)
      rw [zero_add, ← huh] at hd
      refine ⟨(hd e he y hy).1, (hd e he y hy).2.trans ?_⟩
      have h1 : χ () y = 1 := by simpa using hχ1 _ hy.2.1
      simp only [a, Form01.coeff_mulFun, h1, Complex.ofReal_one, one_mul]
  refine ⟨u, fun x hx ↦ ?_, fun e he x hx ↦ ?_⟩
  · obtain ⟨O, hO, hxO, -, hs, -⟩ := hloc x hx
    exact (hs.contMDiffAt (hO.mem_nhds hxO)).contMDiffWithinAt
  · obtain ⟨O, -, hxO, -, -, hd⟩ := hloc x hx.2
    exact hd e he x ⟨hx.1, hxO⟩

omit [ConnectedSpace X] in
/-- One piece of a datum, supported in the domain of a chart `c`: the Cauchy transform in the chart,
cut off, solves the equation up to a smooth error. -/
private theorem exists_chart_piece (S : FiniteSurface X) {θ : Form01 X}
    (hθ : ∀ e ∈ charts X,
      LocallyIntegrableOn (θ.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S.carrier))
    {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ charts X) {χ : X → ℂ} (hχ : IsSmoothOn univ χ)
    (hχc : tsupport χ ⊆ c.source ∩ S.carrier) :
    ∃ (u : X → ℂ) (β : Form01 X), β.IsSmoothOn univ ∧
      IsWeakSol S.carrier u (θ.mulFun χ + β) := by
  have hS := S.isOpen_carrier
  set L := tsupport χ
  have hL : IsCompact L := (isClosed_tsupport _).isCompact
  -- a cut-off which is one near the support of `χ`
  obtain ⟨b, hbs, -, -, hbt, O, hO, hLO, hb1⟩ := exists_partition_of_isCompact hL
    (U := fun _ : Unit ↦ c.source ∩ S.carrier) (fun _ ↦ c.open_source.inter hS)
    (hχc.trans (subset_iUnion (fun _ : Unit ↦ c.source ∩ S.carrier) ()))
  set a : X → ℂ := fun x ↦ (b () x : ℂ)
  set Q := tsupport (b ())
  have hQ : IsClosed Q := isClosed_tsupport _
  have hQc : Q ⊆ c.source := (hbt ()).trans inter_subset_left
  have haQ : ∀ x ∉ Q, a =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp [a, hy]
  have hLQ : L ⊆ Q := fun x hx ↦ by
    refine subset_tsupport _ ?_
    have : b () x = 1 := by simpa using hb1 x (hLO hx)
    simp [this]
  -- the data in the chart and their Cauchy transform
  set M := c '' L
  have hM : IsCompact M :=
    hL.image_of_continuousOn (c.continuousOn.mono fun x hx ↦ (hχc hx).1)
  have hMsub : M ⊆ c.target ∩ c.symm ⁻¹' S.carrier := image_subset_iff.2 fun x hx ↦
    ⟨c.map_source (hχc hx).1, by rw [mem_preimage, c.left_inv (hχc hx).1]; exact (hχc hx).2⟩
  set g := M.indicator fun z ↦ χ (c.symm z) * θ.coeff c (c.symm z)
  have hg : Integrable g := by
    refine (integrable_indicator_iff hM.measurableSet).2 ?_
    refine IntegrableOn.continuousOn_mul ?_ ((hθ c hc).integrableOn_compact_subset hMsub hM) hM
    exact hχ.continuousOn.comp (c.continuousOn_symm.mono fun z hz ↦ (hMsub hz).1)
      (mapsTo_univ _ _)
  have hv₀ : IsWeakDbarSol univ (cauchyTransform g) g := isWeakDbarSol_cauchyTransform hg _
  -- off the support of the data the transform is holomorphic up to a null set
  have hD : IsOpen (c.target ∩ Mᶜ) := c.open_target.inter hM.isClosed.isOpen_compl
  obtain ⟨H, hH, hae⟩ : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (c.target ∩ Mᶜ) ∧
      cauchyTransform g =ᵐ[volume.restrict (c.target ∩ Mᶜ)] H := by
    refine IsWeakDbarSol.exists_differentiableOn_ae_eq ?_ hD
    exact (hv₀.mono (subset_univ _)).congr hD.measurableSet (eqOn_refl _ _) fun z hz ↦
      indicator_of_notMem hz.2 _
  classical
  set v := (c.target ∩ Mᶜ).piecewise H (cauchyTransform g)
  have hvH : EqOn v H (c.target ∩ Mᶜ) := piecewise_eqOn _ _ _
  have hv : IsWeakDbarSol univ v g := by
    refine hv₀.congr_ae ?_ Filter.EventuallyEq.rfl
    rw [Measure.restrict_univ]
    filter_upwards [(ae_restrict_iff' hD.measurableSet).1 hae] with z hz
    by_cases h : z ∈ c.target ∩ Mᶜ
    · rw [show v z = H z from hvH h, hz h]
    · exact (piecewise_eq_of_notMem _ _ _ h).symm
  set u : X → ℂ := fun x ↦ a x * v (c x) with hu
  set β := (Form01.dbar a).mulFun fun x ↦ H (c x)
  have hηQ : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∉ Q → (θ.mulFun χ + β).coeff e x = 0 := by
    intro e _ x hx hxQ
    have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxQ (hLQ h)
    have h2 := (eq_zero_and_dbar_eq_zero (haQ x hxQ) hx).2
    change χ x * θ.coeff e x + H (c x) * dbar (a ∘ e.symm) (e x) = 0
    rw [h1, h2, zero_mul, mul_zero, add_zero]
  have hβ : β.IsSmoothOn univ :=
    isSmoothOn_cutOff_error hc hM hH hO (fun x hx ↦ by simp [a, show b () x = 1 by
      simpa using hb1 x hx]) hLO (hχc.trans inter_subset_left) hQ hQc haQ
      ((hbs ()).mono (subset_univ _))
  refine ⟨u, β, hβ, isWeakSol_of_vanish hS c.open_source hQ hQc (fun x hx ↦ ?_) hηQ fun e he ↦ ?_⟩
  · simp only [hu, (haQ x hx).self_of_nhds, Pi.zero_apply, zero_mul]
  exact isWeakDbarSol_piece hS hc he (hθ e he) hv hvH hχ
    ((hbs ()).mono (subset_univ _)) hO (fun x hx ↦ by
      simp [a, show b () x = 1 by simpa using hb1 x hx]) hLO (hχc.trans inter_subset_left)

/-- **Lemma 3**, first sentence, for locally integrable coefficients. -/
private theorem exists_isWeakSol_of_locallyIntegrableOn (S : FiniteSurface X) {ω : Form01 X}
    (hω : ∀ e ∈ charts X,
      LocallyIntegrableOn (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S.carrier)) :
    ∃ u : X → ℂ, IsWeakSol S.carrier u ω := by
  have hS := S.isOpen_carrier
  obtain ⟨u₀, η, K, hK, hKS, hsol, hnear, -⟩ := exists_compact_remainder S hω
  set θ := ω + (-1 : ℂ) • η
  have hco : ∀ e x, θ.coeff e x = ω.coeff e x - η.coeff e x := fun e x ↦ by
    change ω.coeff e x + (-1) * η.coeff e x = _
    rw [neg_one_mul, ← sub_eq_add_neg]
  have hθ : ∀ e ∈ charts X,
      LocallyIntegrableOn (θ.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S.carrier) := fun e he ↦ by
    have h : θ.coeff e ∘ e.symm = ω.coeff e ∘ e.symm - η.coeff e ∘ e.symm :=
      funext fun z ↦ hco e (e.symm z)
    rw [h]
    exact (hω e he).sub (hsol e he).2.1
  -- a finite partition of unity on `K` subordinate to charts
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun w : X ↦ (chartAt ℂ w).source ∩ S.carrier)
    (fun w ↦ (chartAt ℂ w).open_source.inter hS)
    fun x hx ↦ mem_iUnion.2 ⟨x, mem_chart_source ℂ x, hKS hx⟩
  obtain ⟨χ, hχs, -, -, hχt, O, -, hKO, hsum⟩ := exists_partition_of_isCompact hK
    (U := fun w : s ↦ (chartAt ℂ (w : X)).source ∩ S.carrier)
    (fun w ↦ (chartAt ℂ (w : X)).open_source.inter hS) fun x hx ↦ by
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion.2 ⟨⟨w, hw⟩, hxw⟩
  choose u β hβ hu using fun w : s ↦ exists_chart_piece S hθ
    (c := chartAt ℂ (w : X)) (IsManifold.chart_mem_maximalAtlas _) (hχs w)
    ((closure_mono (Function.support_comp_subset Complex.ofReal_zero (χ w))).trans (hχt w))
  obtain ⟨g, hg, hgd⟩ := exists_isDbarSol_of_isSmoothOn S
    ((Form01.IsSmoothOn.sum (s := Finset.univ) fun w _ ↦ hβ w).mono (subset_univ _))
  have hgw : IsWeakSol S.carrier g (∑ w, β w) := hgd.isWeakSol hS fun e he ↦
    ((isSmoothOn_iff hS).1 hg e he).of_le (by exact_mod_cast le_top)
  have h1 := isWeakSol_sum hS Finset.univ fun w _ ↦ hu w
  refine ⟨(∑ w, u w) - g + u₀, ?_⟩
  have h2 : IsWeakSol S.carrier ((∑ w, u w) - g) θ := fun e he ↦ by
    refine ((h1 e he).sub (hgw e he)).congr (e.isOpen_inter_preimage_symm hS).measurableSet
      (eqOn_refl _ _) fun z hz ↦ ?_
    set x := e.symm z
    have hx : x ∈ e.source := e.map_target hz.1
    have hsumχ : ∑ w, (χ w x : ℂ) * θ.coeff e x = θ.coeff e x := by
      by_cases hxK : x ∈ K
      · rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum x (hKO hxK), Complex.ofReal_one, one_mul]
      · rw [hco, hnear e he x hx hz.2 hxK, sub_self]
        simp
    simp only [Pi.sub_apply, Function.comp_apply, Form01.coeff_sum, Form01.coeff_add,
      Form01.coeff_mulFun, Finset.sum_add_distrib, add_sub_cancel_right]
    exact hsumχ
  refine isWeakSol_congr_form hS (h2.add hsol) fun e _ x _ ↦ ?_
  rw [Form01.coeff_add, hco, sub_add_cancel]

/-- **Lemma 3**, first sentence, sharp form: `∂̄u = ω` has a weak solution on `S` if and only if the
coefficients of `ω` are locally integrable on `S`. -/
theorem exists_isWeakSol_iff (S : FiniteSurface X) (ω : Form01 X) :
    (∃ u, IsWeakSol S.carrier u ω) ↔ ∀ e ∈ charts X,
      LocallyIntegrableOn (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S.carrier) :=
  ⟨fun ⟨_, hu⟩ e he ↦ (hu e he).2.1, exists_isWeakSol_of_locallyIntegrableOn S⟩

end FRS
