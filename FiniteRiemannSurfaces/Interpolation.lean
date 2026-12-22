/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Interpolation.Ends

/-!
# Proposition 7: from the ends to the surface (blueprint M11)

The statements with the discs, for a norm (`interpN_iff_disc`) and for the sup norm
(`proposition7`, `interpolating_iff_disc`). The lemmas I2 (`IsInterpN.of_approx`) and I5
(`IsUniformlySeparated.finite_inter_of_isCompact`) of the blueprint are in
`Interpolation/Tools.lean`, I4 (`IsInterpN.insert`) is in `Interpolation/Setting.lean`, and
`proposition7N` is in `Interpolation/Ends.lean`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- A function on the surface that is holomorphic in the end, read in the collar. -/
private theorem mdifferentiableOn_comp_collar_symm {i : Fin S.numEnds}
    {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (S.funnel i t)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f ∘ (S.collar i).symm) {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  have hA : {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} ⊆ (S.collar i).target := fun ζ hζ ↦
    FiniteSurface.mem_collar_target (ht.1.trans hζ.1) hζ.2
  refine hf.comp (((contMDiffOn_symm_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
    one_ne_zero).mono hA) fun ζ hζ ↦ ?_
  refine ⟨(S.collar i).map_target (hA hζ), ?_⟩
  rw [(S.collar i).right_inv (hA hζ)]
  exact hζ

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- Interpolation in an end of the surface is interpolation on the annulus of the disc, for norms
which correspond to each other. -/
private theorem isInterpN_funnel_iff {N D : (X → ℂ) → ℝ≥0∞} {i : Fin S.numEnds} {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) {N' D' : (ℂ → ℂ) → ℝ≥0∞} (hN : CompareNorm S i N N')
    (hD : ∃ k : ℝ≥0, ∀ v : X → ℂ,
      let v' := (S.collar i '' (Λ ∩ S.funnel i t)).indicator (v ∘ (S.collar i).symm)
      D' v' ≤ k * D ((Λ ∩ S.funnel i t).indicator v) ∧
        D ((Λ ∩ S.funnel i t).indicator v) ≤ k * D' v') :
    IsInterpN (S.funnel i t) N (Λ ∩ S.funnel i t) D ↔
      IsInterpN {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} N' (S.collar i '' (Λ ∩ S.funnel i t)) D' := by
  set ψ := S.collar i with hψ
  set V := S.funnel i t
  set A := {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} with hA
  set Z := Λ ∩ V
  have hVo : IsOpen V := S.isOpen_funnel _
  have hVS : V ⊆ S.carrier := S.funnel_subset_carrier _
  have hAt : A ⊆ ψ.target := fun ζ hζ ↦ FiniteSurface.mem_collar_target (ht.1.trans hζ.1) hζ.2
  have hVA : MapsTo ψ V A := fun x hx ↦ hx.2
  have hZs : ∀ x ∈ Z, ψ.symm (ψ x) = x := fun x hx ↦ ψ.left_inv hx.2.1
  obtain ⟨k, hk⟩ := hN t ht
  obtain ⟨k', hk'⟩ := hD
  -- the norms of a holomorphic function in the end and of its expression in the collar
  have hmV : ∀ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V →
      MeasOn S.carrier (V.indicator f) ∧ ∀ x ∈ S.carrier, x ∉ V → V.indicator f x = 0 := by
    refine fun f hf ↦ ⟨?_, fun x _ hx ↦ indicator_of_notMem hx _⟩
    unfold MeasOn
    rw [indicator_indicator, inter_eq_right.2 hVS]
    exact measOn_of_holo hVo hf
  have hcomp : ∀ f : X → ℂ, A.indicator (V.indicator f ∘ ψ.symm) = A.indicator (f ∘ ψ.symm) := by
    refine fun f ↦ indicator_congr fun ζ hζ ↦ indicator_of_mem ?_ _
    refine ⟨ψ.map_target (hAt hζ), ?_⟩
    rw [← hψ, ψ.right_inv (hAt hζ)]
    exact hζ
  constructor
  · intro hI w hw
    set v : X → ℂ := w ∘ ψ with hv
    have hv' : (ψ '' Z).indicator (v ∘ ψ.symm) = (ψ '' Z).indicator w := by
      refine indicator_congr ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [hv, Function.comp_apply, hZs x hx]
    have h1 := (hk' v).2
    simp only [hv'] at h1
    obtain ⟨f, hf, hfN, hfv⟩ := hI v (h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hw))
    refine ⟨f ∘ ψ.symm, mdifferentiableOn_comp_collar_symm ht hf, ?_, ?_⟩
    · have h2 := (hk _ (hmV f hf).1 (hmV f hf).2).1
      rw [← hψ, ← hA, hcomp] at h2
      exact h2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfN)
    · rintro _ ⟨x, hx, rfl⟩
      rw [Function.comp_apply, hZs x hx, hfv x hx, hv, Function.comp_apply]
  · intro hI v hv
    set w : ℂ → ℂ := v ∘ ψ.symm with hw
    have h1 := (hk' v).1
    obtain ⟨g, hg, hgN, hgw⟩ := hI w (h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hv))
    have hgd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ ψ) V := hg.comp
      (((contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
        one_ne_zero).mono fun x hx ↦ hx.1) hVA
    refine ⟨g ∘ ψ, hgd, ?_, fun x hx ↦ ?_⟩
    · have h2 := (hk _ (hmV _ hgd).1 (hmV _ hgd).2).2
      have e : A.indicator ((g ∘ ψ) ∘ ψ.symm) = A.indicator g := indicator_congr fun ζ hζ ↦ by
        simp only [Function.comp_apply, ψ.right_inv (hAt hζ)]
      rw [← hψ, ← hA, hcomp, e] at h2
      exact h2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hgN)
    · rw [Function.comp_apply, hgw _ (mem_image_of_mem _ hx), hw, Function.comp_apply, hZs x hx]

/-- **Proposition 7**, with the discs: the set is interpolating if and only if the parts in the
ends are interpolating in the disc, for norms which correspond to each other. -/
theorem interpN_iff_disc {N D : (X → ℂ) → ℝ≥0∞} (h : IsInterpSetting S N Λ D)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1)
    {N' D' : Fin S.numEnds → (ℂ → ℂ) → ℝ≥0∞}
    (h' : ∀ i, IsInterpSetting (unitDisc (S.inner i) (S.inner_mem i)) (N' i)
      (S.collar i '' (Λ ∩ S.funnel i (t i))) (D' i))
    (hN : ∀ i, CompareNorm S i N (N' i))
    (hD : ∀ i, ∃ k : ℝ≥0, ∀ v : X → ℂ,
      let v' := (S.collar i '' (Λ ∩ S.funnel i (t i))).indicator (v ∘ (S.collar i).symm)
      D' i v' ≤ k * D ((Λ ∩ S.funnel i (t i)).indicator v) ∧
        D ((Λ ∩ S.funnel i (t i)).indicator v) ≤ k * D' i v') :
    IsInterpN S.carrier N Λ D ↔
      ∀ i, IsInterpN (ball 0 1) (N' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) (D' i) := by
  rw [proposition7N h t ht]
  refine forall_congr' fun i ↦ ?_
  rw [isInterpN_funnel_iff (ht i) (hN i) (hD i)]
  -- the funnel of the disc is the annulus
  have hf : (unitDisc (S.inner i) (S.inner_mem i)).funnel ⟨0, one_pos⟩ (t i)
      = {ζ : ℂ | t i < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
    ext ζ
    refine ⟨fun h ↦ h.2, fun hζ ↦ ⟨?_, hζ⟩⟩
    exact ⟨(ht i).1.trans hζ.1, hζ.2.trans ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
  have hsub : S.collar i '' (Λ ∩ S.funnel i (t i)) ∩ {ζ : ℂ | t i < ‖ζ‖ ∧ ‖ζ‖ < 1}
      = S.collar i '' (Λ ∩ S.funnel i (t i)) := by
    refine inter_eq_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2.2
  have h1 : IsInterpN (ball (0 : ℂ) 1) (N' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) (D' i) ↔
      ∀ _ : Fin 1, IsInterpN {ζ : ℂ | t i < ‖ζ‖ ∧ ‖ζ‖ < 1} (N' i)
        (S.collar i '' (Λ ∩ S.funnel i (t i))) (D' i) := by
    refine (proposition7N (h' i) (fun _ ↦ t i) fun _ ↦ ht i).trans (forall_congr' fun j ↦ ?_)
    obtain rfl : j = (⟨0, one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change IsInterpN ((unitDisc _ _).funnel ⟨0, one_pos⟩ (t i)) _ (_ ∩ (unitDisc _ _).funnel
      ⟨0, one_pos⟩ (t i)) _ ↔ _
    rw [hf, hsub]
  rw [h1, forall_const]

/-! ### The sup norm -/

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [BorelSpace X] in
/-- The sup norm over `S` of a function that vanishes outside `V ⊆ S` is its sup norm over
`V`. -/
private theorem supNorm_indicator_of_subset {V W : Set X} (h : V ⊆ W) (φ : X → ℝ) (f : X → ℂ) :
    supNorm W φ (V.indicator f) = supNorm V φ f := by
  refine le_antisymm (iSup₂_le fun x _ ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
      exact le_iSup₂ (f := fun z (_ : z ∈ V) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx
    · simp [indicator_of_notMem hx]
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun z (_ : z ∈ W) ↦
      ENNReal.ofReal (‖V.indicator f z‖ * Real.exp (-φ z))) x (h hx))
    rw [indicator_of_mem hx]

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- A weight is continuous. -/
private theorem IsWeight.continuousOn_surface {V : Set X} (hV : IsOpen V) (h : IsWeight V φ μ) :
    ContinuousOn φ V := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have hc := (h.2 e (chart_mem_atlas ℂ x)).continuousOn.continuousAt
    ((e.isOpen_inter_preimage_symm hV).mem_nhds
      ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩)
  refine (hc.comp (e.continuousAt hxe)).congr ?_
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

/-- A good pair and a uniformly separated set satisfy the hypotheses of Proposition 7 for the sup
norm. -/
theorem IsGoodPair.isInterpSetting (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) :
    IsInterpSetting S (supNorm S.carrier φ) Λ (supNorm Λ φ) where
  isCompact_closure := h.isCompact_closure
  hasFunction := h.hasFunction
  blaschke := h.blaschke
  norm := isWeightedNorm_supNorm (h.weight.continuousOn_surface S.isOpen_carrier)
  subset := hΛ
  separated := hs
  data := isDataNorm_supNorm Λ φ
  dbar := by
    obtain ⟨C, hC0, hC⟩ := theorem6 h
    refine ⟨C.toNNReal, fun η hη hfin ↦ ?_⟩
    set B := (supNorm S.carrier φ (η.lengthC S.carrier)).toReal with hB
    have hlen : ∀ x ∈ S.carrier, η.length S.carrier x
        ≤ ENNReal.ofReal (B * Real.exp (φ x)) := by
      intro x hx
      have htop : η.length S.carrier x ≠ ⊤ := by
        obtain ⟨M, -, hM⟩ := hη.exists_length_le S.isOpen_carrier h.hasFunction
          isCompact_singleton (singleton_subset_iff.2 hx)
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM x rfl)
      have h1 := ENNReal.toReal_mono hfin.ne
        (le_iSup₂ (f := fun z (_ : z ∈ S.carrier) ↦
          ENNReal.ofReal (‖η.lengthC S.carrier z‖ * Real.exp (-φ z))) x hx)
      change _ ≤ B at h1
      rw [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)),
        Form01.lengthC, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
      exact (ENNReal.le_ofReal_iff_toReal_le htop (mul_nonneg ENNReal.toReal_nonneg
        (Real.exp_nonneg _))).2 h1
    obtain ⟨u, hu, hsol, hb⟩ := hC η hη B ENNReal.toReal_nonneg hlen
    refine ⟨u, hu, hsol, iSup₂_le fun x hx ↦ ?_⟩
    have h1 : ‖u x‖ * Real.exp (-φ x) ≤ C * B := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact hb x hx
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_mul hC0.le, hB, ENNReal.ofReal_toReal hfin.ne]
    rfl
  multiplier K hK hKc := by
    obtain ⟨f, hf, ⟨C, hC⟩, -, -, hfK⟩ := lemma5 h K hK hKc
    refine ⟨f, hf, lt_of_le_of_lt (iSup₂_le fun x hx ↦ ?_) (ENNReal.ofReal_lt_top (r := C)), hfK⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hC x hx
  pp := by
    refine fun i t _ ↦ ⟨1, fun s _ u _ _ ↦ ?_⟩
    have hsub : Λ ∩ farEnd S i (s + 1) ⊆ S.carrier := inter_subset_left.trans hΛ
    rw [supNorm_indicator_of_subset inter_subset_left, ENNReal.coe_one, one_mul]
    exact biSup_mono fun x hx ↦ hsub hx

/-- **Proposition 7.** -/
theorem proposition7 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) :
    IsInterpolating S.carrier φ Λ ↔
      ∀ i, IsInterpolating (S.funnel i (t i)) φ (Λ ∩ S.funnel i (t i)) := by
  rw [← isInterpN_supNorm_iff, proposition7N (h.isInterpSetting hΛ hs) t ht]
  refine forall_congr' fun i ↦ ?_
  have hVS : S.funnel i (t i) ⊆ S.carrier := S.funnel_subset_carrier _
  rw [← isInterpN_supNorm_iff]
  simp only [IsInterpN, supNorm_indicator_of_subset hVS,
    supNorm_indicator_of_subset Subset.rfl,
    supNorm_indicator_of_subset (inter_subset_left (s := Λ) (t := S.funnel i (t i)))]

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] in
/-- A uniformly separated set of the surface is uniformly separated in the disc, in the collar of
an end. -/
private theorem isUniformlySeparated_image_collar (hc : IsCompact (closure S.carrier))
    (hH : HasFunction (closure S.carrier)) (hs : IsUniformlySeparated S.carrier Λ)
    {i : Fin S.numEnds} {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) :
    IsUniformlySeparated (ball 0 1) (S.collar i '' (Λ ∩ S.funnel i t)) := by
  obtain ⟨ε, hε, hd⟩ := hs
  obtain ⟨c, hc0, hcd⟩ := S.hypEDist_funnel hc hH i ht
  set ε' := min c (c * ε)
  refine ⟨ε', lt_min hc0 (mul_pos hc0 hε), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun e ↦ hne (congrArg _ e)
  refine disjoint_left.2 fun w hwx hwy ↦ ?_
  have hx1 : ‖S.collar i x‖ < 1 := hx.2.2.2
  have hy1 : ‖S.collar i y‖ < 1 := hy.2.2.2
  have h1 : hypEDist (ball (0 : ℂ) 1) (S.collar i x) (S.collar i y)
      < ENNReal.ofReal ε' + ENNReal.ofReal ε' := by
    refine (hypEDist_triangle _ w _).trans_lt (ENNReal.add_lt_add hwx.2 ?_)
    rw [hypEDist_comm]
    exact hwy.2
  have hε'0 : 0 ≤ ε' := (lt_min hc0 (mul_pos hc0 hε)).le
  rw [hypEDist_ball_zero_one hx1 hy1, ← ENNReal.ofReal_add hε'0 hε'0,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg _ _))] at h1
  have h2 : TauCeti.hyperbolicDist (S.collar i x) (S.collar i y) < ε' := by linarith
  have h3 := (hcd x hx.2 y hy.2).2 (h2.le.trans (min_le_left _ _))
  have h4 : hypEDist S.carrier x y < ENNReal.ofReal ε := by
    refine h3.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
    rw [inv_mul_eq_div, div_lt_iff₀ hc0, mul_comm]
    exact h2.trans_le (min_le_right _ _)
  have hyS : y ∈ S.carrier := S.funnel_subset_carrier _ hy.2
  exact (show Disjoint (hypDisc S.carrier x ε) (hypDisc S.carrier y ε) from
    hd hx.1 hy.1 hxy).le_bot ⟨⟨hyS, h4⟩,
    ⟨hyS, by rw [hypEDist_self]; exact ENNReal.ofReal_pos.2 hε⟩⟩

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [BorelSpace X] in
/-- Comparison of two sup norms on sets that correspond to each other, with weights that differ
by at most `C`. -/
private theorem supNorm_image_compare {Y : Type*} {Z : Set X} {Z' : Set Y} {e : X → Y}
    (he : Z' = e '' Z) {φ : X → ℝ} {φ' : Y → ℝ} {C : ℝ} (hC : ∀ x ∈ Z, |φ' (e x) - φ x| ≤ C)
    {f : X → ℂ} {g : Y → ℂ} (hfg : ∀ x ∈ Z, g (e x) = f x) :
    (⨆ z ∈ Z', ENNReal.ofReal (‖g z‖ * Real.exp (-φ' z)))
        ≤ (Real.exp C).toNNReal * supNorm Z φ f ∧
      supNorm Z φ f
        ≤ (Real.exp C).toNNReal * ⨆ z ∈ Z', ENNReal.ofReal (‖g z‖ * Real.exp (-φ' z)) := by
  have hmul : ∀ a b r : ℝ, 0 ≤ r → a - b ≤ C →
      ENNReal.ofReal (r * Real.exp a) ≤ (Real.exp C).toNNReal * ENNReal.ofReal
        (r * Real.exp b) := by
    intro a b r hr hab
    change _ ≤ ENNReal.ofReal (Real.exp C) * _
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hr)
  subst he
  constructor
  · refine iSup₂_le ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hfg x hx]
    refine (hmul _ (-φ x) _ (norm_nonneg _) ?_).trans (mul_le_mul_right
      (le_iSup₂ (f := fun z (_ : z ∈ Z) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx) _)
    have := neg_le_of_abs_le (hC x hx)
    linarith
  · refine iSup₂_le fun x hx ↦ ?_
    refine (hmul _ (-φ' (e x)) _ (norm_nonneg _) ?_).trans (mul_le_mul_right ?_ _)
    · have := le_of_abs_le (hC x hx)
      linarith
    · rw [← hfg x hx]
      exact le_iSup₂ (f := fun z (_ : z ∈ e '' Z) ↦
        ENNReal.ofReal (‖g z‖ * Real.exp (-φ' z))) (e x) (mem_image_of_mem _ hx)

/-- **Proposition 7** for the sup norm, with the associated weights in the discs. -/
theorem interpolating_iff_disc (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsInterpolating S.carrier φ Λ ↔
      ∀ i, IsInterpolating (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) := by
  have hball : ∀ i, S.collar i '' (Λ ∩ S.funnel i (t i)) ⊆ ball 0 1 := by
    rintro i _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 hx.2.2.2
  have key := interpN_iff_disc (h.isInterpSetting hΛ hs) t ht
    (N' := fun i ↦ supNorm (ball 0 1) (φ' i))
    (D' := fun i ↦ supNorm (S.collar i '' (Λ ∩ S.funnel i (t i))) (φ' i))
    (fun i ↦ (isGoodPair_unitDisc (S.inner_mem i) (h' i).toIsDiscWeight).isInterpSetting
      (hball i) (isUniformlySeparated_image_collar h.isCompact_closure h.hasFunction hs (ht i)))
    (fun i u hu ↦ ?_) fun i ↦ ?_
  · rw [isInterpN_supNorm_iff] at key
    simpa only [isInterpN_supNorm_iff] using key
  · obtain ⟨C, hC⟩ := (h' i).abs_sub_le u hu
    refine ⟨(Real.exp C).toNNReal, fun f _ hf0 ↦ ?_⟩
    set A := {ζ : ℂ | u < ‖ζ‖ ∧ ‖ζ‖ < 1}
    set V := S.funnel i u
    have hAt : A ⊆ (S.collar i).target := fun ζ hζ ↦
      FiniteSurface.mem_collar_target (hu.1.trans hζ.1) hζ.2
    have himg : A = S.collar i '' V := by
      refine Subset.antisymm (fun ζ hζ ↦ ⟨(S.collar i).symm ζ,
        ⟨(S.collar i).map_target (hAt hζ), ?_⟩, (S.collar i).right_inv (hAt hζ)⟩) ?_
      · rw [(S.collar i).right_inv (hAt hζ)]
        exact hζ
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2
    have hAb : A ⊆ ball 0 1 := fun ζ hζ ↦ mem_ball_zero_iff.2 hζ.2
    have e1 : supNorm S.carrier φ f = supNorm V φ f := by
      rw [← supNorm_indicator_of_subset (S.funnel_subset_carrier u) φ f]
      refine iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
      by_cases hxV : x ∈ V
      · rw [indicator_of_mem hxV]
      · rw [indicator_of_notMem hxV, hf0 x hx hxV]
    rw [supNorm_indicator_of_subset hAb, e1]
    exact supNorm_image_compare (f := f) (g := f ∘ (S.collar i).symm) himg hC fun x hx ↦ by
      rw [Function.comp_apply, (S.collar i).left_inv hx.1]
  · obtain ⟨C, hC⟩ := (h' i).abs_sub_le (t i) (ht i)
    refine ⟨(Real.exp C).toNNReal, fun v ↦ ?_⟩
    intro v'
    have e1 : supNorm (S.collar i '' (Λ ∩ S.funnel i (t i))) (φ' i) v'
        = supNorm (S.collar i '' (Λ ∩ S.funnel i (t i))) (φ' i) (v ∘ (S.collar i).symm) :=
      supNorm_indicator_of_subset Subset.rfl _ _
    have e2 : supNorm Λ φ ((Λ ∩ S.funnel i (t i)).indicator v)
        = supNorm (Λ ∩ S.funnel i (t i)) φ v :=
      supNorm_indicator_of_subset inter_subset_left _ _
    rw [e1, e2]
    exact supNorm_image_compare (Z := Λ ∩ S.funnel i (t i)) rfl (fun x hx ↦ hC x hx.2) fun x hx ↦ by
      rw [Function.comp_apply, (S.collar i).left_inv hx.2.1]

end FRS
