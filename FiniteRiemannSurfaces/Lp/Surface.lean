/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Lp.Tools

/-!
# Tools for the `L^p` theorems: the ends of the surface (blueprint M16)

The comparison of the norms of the surface with those of the discs near the ends, and the
Plancherel-Polya inequality near the ends.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS

open Disc Density

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {S : FiniteSurface X}

omit [BorelSpace X] in
/-- The hyperbolic area is comparable with Lebesgue measure on compact sets of the charts. -/
theorem isLocallyLebesgue_area {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    {A : Measure X} (hA : IsHypArea V A) : IsLocallyLebesgue V A := by
  intro e he L hL hLc
  have hm : ((A.restrict e.source).map e).restrict L
      = (volume.restrict L).withDensity fun z ↦ hypDensity V e (e.symm z) ^ 2 := by
    rw [hA.2 e he, restrict_withDensity hLc.measurableSet, Measure.restrict_restrict_of_subset hL]
  have hPc : IsCompact (e.symm '' L) :=
    hLc.image_of_continuousOn (e.continuousOn_symm.mono fun z hz ↦ (hL hz).1)
  have hPV : e.symm '' L ⊆ V ∩ e.source := image_subset_iff.2 fun z hz ↦
    ⟨(hL hz).2, e.map_target (hL hz).1⟩
  obtain ⟨a, ha, B, hB, h⟩ := exists_hypDensity_bounds hV hf
    (IsManifold.subset_maximalAtlas he) hPc hPV
  set k : ℝ≥0 := max 1 (max (B ^ 2).toNNReal (a ^ 2).toNNReal⁻¹)
  have hk1 : 1 ≤ k := le_max_left _ _
  have ha2 : (a ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hka : k⁻¹ ≤ (a ^ 2).toNNReal :=
    inv_le_of_inv_le₀ (pos_iff_ne_zero.2 ha2) ((le_max_right _ _).trans (le_max_right _ _))
  have hkB : (B ^ 2).toNNReal ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨k, hk1, ?_, ?_⟩
  · rw [hm, show ∀ μ : Measure ℂ, k⁻¹ • μ = ((k⁻¹ : ℝ≥0) : ℝ≥0∞) • μ from fun _ ↦ rfl,
      ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hLc.measurableSet] with z hz
    refine le_trans (ENNReal.coe_le_coe.2 hka) ?_
    change ENNReal.ofReal (a ^ 2) ≤ _
    rw [ENNReal.ofReal_pow ha.le]
    exact pow_le_pow_left (h _ (mem_image_of_mem _ hz)).1 2
  · rw [hm, show ∀ μ : Measure ℂ, k • μ = (k : ℝ≥0∞) • μ from fun _ ↦ rfl, ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hLc.measurableSet] with z hz
    refine le_trans ?_ (ENNReal.coe_le_coe.2 hkB)
    change _ ≤ ENNReal.ofReal (B ^ 2)
    rw [ENNReal.ofReal_pow hB.le]
    exact pow_le_pow_left (h _ (mem_image_of_mem _ hz)).2 2

omit [IsManifold 𝓘(ℂ) 1 X] [MeasurableSpace X] [BorelSpace X] in
/-- A uniformly separated set has separated images in every end. -/
theorem exists_sep_image_collar (hc : IsCompact (closure S.carrier))
    (hH : HasFunction (closure S.carrier)) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) {i : Fin S.numEnds} {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ δ > (0 : ℝ), Sep δ (S.collar i '' (Λ ∩ S.funnel i t)) := by
  obtain ⟨ε, hε, hd⟩ := hs
  obtain ⟨c, hc0, hcd⟩ := S.hypEDist_funnel hc hH i ht
  set ε' := min c (c * ε)
  refine ⟨ε', lt_min hc0 (mul_pos hc0 hε), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 hx.2.2.2
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun e ↦ hne (congrArg _ e)
  by_contra hlt
  rw [not_le] at hlt
  have h0 : 0 ≤ TauCeti.hyperbolicDist (S.collar i x) (S.collar i y) :=
    TauCeti.hyperbolicDist_nonneg _ _
  have h2 : TauCeti.hyperbolicDist (S.collar i x) (S.collar i y) < ε' := by
    unfold dd at hlt
    linarith
  have h3 := (hcd x hx.2 y hy.2).2 (h2.le.trans (min_le_left _ _))
  have h4 : hypEDist S.carrier x y < ENNReal.ofReal ε := by
    refine h3.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
    rw [inv_mul_eq_div, div_lt_iff₀ hc0, mul_comm]
    exact h2.trans_le (min_le_right _ _)
  have hyS : y ∈ S.carrier := hΛ hy.1
  exact (show Disjoint (hypDisc S.carrier x ε) (hypDisc S.carrier y ε) from
    hd hx.1 hy.1 hxy).le_bot ⟨⟨hyS, h4⟩,
    ⟨hyS, by rw [hypEDist_self]; exact ENNReal.ofReal_pos.2 hε⟩⟩

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The bound of the weight of the disc near the boundary extends to every annulus of the end. -/
theorem exists_abs_weight_sub_le {φ : X → ℝ} (hφ : ContinuousOn φ S.carrier) {Φ : ℂ → ℝ}
    (hΦ : ContinuousOn Φ (ball 0 1)) {p : ℝ} (hp : 0 < p) {i : Fin S.numEnds} {s₀ C : ℝ}
    (hs₀ : s₀ < 1)
    (hC : ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 →
      |Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2)) / p| ≤ C)
    {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ C' : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      |p * Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C' := by
  set K : Set ℂ := closedBall 0 s₀ ∩ {ζ | t ≤ ‖ζ‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hK1 : ∀ ζ ∈ K, ‖ζ‖ < 1 := fun ζ hζ ↦ (mem_closedBall_zero_iff.1 hζ.1).trans_lt hs₀
  have hKt : ∀ ζ ∈ K, ζ ∈ (S.collar i).target := fun ζ hζ ↦
    FiniteSurface.mem_collar_target (ht.1.trans_le hζ.2) (hK1 ζ hζ)
  have hKS : MapsTo (S.collar i).symm K S.carrier := fun ζ hζ ↦ by
    refine FiniteSurface.mem_carrier_of_norm_lt ((S.collar i).map_target (hKt ζ hζ)) ?_
    rw [(S.collar i).right_inv (hKt ζ hζ)]
    exact hK1 ζ hζ
  have hcont : ContinuousOn
      (fun ζ ↦ p * Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))) K := by
    refine (continuousOn_const.mul (hΦ.mono fun ζ hζ ↦ mem_ball_zero_iff.2 (hK1 ζ hζ))).sub
      ((hφ.comp ((S.collar i).continuousOn_symm.mono hKt) hKS).add
        ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).log fun ζ hζ ↦ ?_))
    have := hK1 ζ hζ
    have : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    exact this.ne'
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max (p * C) M, fun ζ h1 h2 ↦ ?_⟩
  rcases lt_or_ge s₀ ‖ζ‖ with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have := mul_le_mul_of_nonneg_left (hC ζ h h2) hp.le
    rwa [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_div_cancel₀ _ hp.ne'] at this
  · exact (hM ζ ⟨mem_closedBall_zero_iff.2 h, h1.le⟩).trans (le_max_right _ _)

/-- The `p`-th power of the `L^p` norm of a disc weight, of a function supported in an annulus,
as an integral for the area measure. -/
private theorem lpNorm_dm1_rpow {Φ : ℂ → ℝ} (hΦ : ContinuousOn Φ (ball 0 1)) {p : ℝ}
    (hp : 0 < p) {An : Set ℂ} (hAm : MeasurableSet An) (hAD : An ⊆ ball 0 1) {g : ℂ → ℂ}
    (hgm : Measurable g) (hg0 : ∀ ζ ∉ An, g ζ = 0) :
    lpNorm (ball 0 1) Φ dm1 (ENNReal.ofReal p) g ^ p
      = ∫⁻ ζ in An, ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ)))
          * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) / 4) ∂areaDisc := by
  rw [lpNorm_rpow_eq_lintegral measurableSet_ball hp
    (measurable_indicator_mul_exp isOpen_ball hΦ
      (show MeasOn (ball 0 1) g from hgm.indicator measurableSet_ball)).aestronglyMeasurable]
  have e : ∫⁻ ζ in ball 0 1, ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ))) ∂dm1
      = ∫⁻ ζ in An, ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ))) ∂dm1 := by
    refine setLIntegral_eq_of_vanish measurableSet_ball hAm hAD fun ζ _ hζ ↦ ?_
    rw [hg0 ζ hζ, norm_zero, Real.zero_rpow hp.ne', zero_mul, ENNReal.ofReal_zero]
  have hΦm : AEMeasurable (fun ζ ↦ ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ))))
      (areaDisc.restrict An) := by
    have h1 : AEMeasurable Φ (areaDisc.restrict An) :=
      (hΦ.mono hAD).aemeasurable hAm
    fun_prop
  rw [e, dm1_restrict_annulus hAm hAD,
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by
      refine AEMeasurable.mono_ac hΦm ?_
      exact Measure.AbsolutelyContinuous.rfl)]
  refine lintegral_congr fun ζ ↦ ?_
  rw [Pi.mul_apply, mul_comm]

/-- If `p Φ` is within `C` of `s + log (1 - |ζ|²)`, the integrands of the norms for `Φ` and for
the weight `s / p` are comparable. -/
private theorem integrand_compare {ζ : ℂ} (hζ : ‖ζ‖ < 1) {a s C y : ℝ} (hy : 0 ≤ y)
    (h : |a - (s + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C) :
    ENNReal.ofReal (y * Real.exp (-a)) * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) / 4)
        ≤ ENNReal.ofReal (Real.exp C / 4) * ENNReal.ofReal (y * Real.exp (-s)) ∧
      ENNReal.ofReal (y * Real.exp (-s)) ≤ ENNReal.ofReal (4 * Real.exp C)
        * (ENNReal.ofReal (y * Real.exp (-a)) * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) / 4)) := by
  have h0 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hb := abs_le.1 h
  set δ := a - (s + Real.log (1 - ‖ζ‖ ^ 2)) with hδ
  have hexp : Real.exp (-a) * ((1 - ‖ζ‖ ^ 2) / 4) = Real.exp (-δ) / 4 * Real.exp (-s) := by
    have e : Real.exp (-a) * (1 - ‖ζ‖ ^ 2) = Real.exp (-δ) * Real.exp (-s) := by
      conv_lhs => rw [← Real.exp_log h0]
      rw [← Real.exp_add, ← Real.exp_add, hδ]
      congr 1
      ring
    linear_combination e / 4
  have hX : 0 ≤ y * Real.exp (-s) := by positivity
  have heq : y * Real.exp (-a) * ((1 - ‖ζ‖ ^ 2) / 4)
      = Real.exp (-δ) / 4 * (y * Real.exp (-s)) := by
    rw [mul_assoc, hexp]
    ring
  rw [← ENNReal.ofReal_mul (by positivity), heq]
  constructor
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hX)
    have : Real.exp (-δ) ≤ Real.exp C := Real.exp_le_exp.2 (by linarith [hb.1])
    linarith
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ Real.exp C * Real.exp (-δ) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [hb.2])
    calc y * Real.exp (-s) ≤ (Real.exp C * Real.exp (-δ)) * (y * Real.exp (-s)) :=
          le_mul_of_one_le_left hX h1
      _ = _ := by ring

/-- The area measure of the disc outside the radius `t` is that of the annulus. -/
private theorem areaDisc_restrict_norm_gt (t : ℝ) :
    areaDisc.restrict {ζ | t < ‖ζ‖} = areaDisc.restrict {ζ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  have hD : areaDisc.restrict (ball (0 : ℂ) 1) = areaDisc := by
    change ((4 : ℝ≥0∞) • hyperbolicArea).restrict _ = (4 : ℝ≥0∞) • hyperbolicArea
    rw [Measure.restrict_smul, hyperbolicArea, restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, inter_self]
  conv_lhs => rw [← hD]
  rw [Measure.restrict_restrict (measurableSet_lt measurable_const measurable_norm)]
  congr 1
  ext z
  simp

/-- M10, D6(d): near an end the `L^p` norm of the surface and that of the disc weight are
comparable. -/
theorem compareNorm_lpNorm (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {A : Measure X} (hA : IsHypArea S.carrier A)
    {φ : X → ℝ} (hφ : ContinuousOn φ S.carrier) {Φ : ℂ → ℝ} (hΦ : ContinuousOn Φ (ball 0 1))
    {p : ℝ} (hp : 0 < p) {i : Fin S.numEnds}
    (hC : ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      |p * Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C) :
    CompareNorm S i (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p))
      (lpNorm (ball 0 1) Φ dm1 (ENNReal.ofReal p)) := by
  intro t ht
  obtain ⟨C, hC⟩ := hC t ht
  obtain ⟨B, hB1, hlo, hup⟩ := S.area_collar hc hf hA i ht
  set An := {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hAo : IsOpen An := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hAm := hAo.measurableSet
  have hAD : An ⊆ ball 0 1 := fun z hz ↦ mem_ball_zero_iff.2 hz.2
  have hAt : An ⊆ (S.collar i).target := fun ζ hζ ↦
    FiniteSurface.mem_collar_target (ht.1.trans hζ.1) hζ.2
  have hFo := FiniteSurface.isOpen_funnel (S := S) (i := i) t
  have hFS : S.funnel i t ⊆ S.carrier := S.funnel_subset_carrier t
  have hAF : MapsTo (S.collar i).symm An (S.funnel i t) := fun ζ hζ ↦
    ⟨(S.collar i).map_target (hAt hζ), by rw [(S.collar i).right_inv (hAt hζ)]; exact hζ⟩
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp C / 4)
  set d : ℝ≥0∞ := ENNReal.ofReal (4 * Real.exp C)
  set K : ℝ≥0∞ := c * B + B * d
  have hKtop : K ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  refine ⟨(K ^ p⁻¹).toNNReal, fun f hfm hf0 ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp.le) hKtop)]
  set g := An.indicator (f ∘ (S.collar i).symm) with hg
  have hgm : Measurable g := measurable_indicator_comp_symm _ hAo hAt
    (fun ζ hζ ↦ hFS (hAF hζ)) hfm
  set ψ := An.indicator (fun ζ ↦ φ ((S.collar i).symm ζ)) with hψ
  have hψm : Measurable ψ := by
    classical
    have h : ContinuousOn (fun ζ ↦ φ ((S.collar i).symm ζ)) An :=
      hφ.comp ((S.collar i).continuousOn_symm.mono hAt) fun ζ hζ ↦ hFS (hAF hζ)
    rw [hψ, ← piecewise_eq_indicator]
    exact h.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const hAm
  set G : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-ψ ζ)) with hG
  have hGm : Measurable G := by fun_prop
  -- the norm of the surface
  have hN : lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p) f ^ p
      = ∫⁻ ζ, G ζ ∂(A.restrict (S.funnel i t)).map (S.collar i) := by
    have haem : AEMeasurable (S.collar i) (A.restrict (S.funnel i t)) :=
      ((S.collar i).continuousOn.mono
        fun x (hx : x ∈ S.funnel i t) ↦ hx.1).aemeasurable hFo.measurableSet
    rw [lpNorm_rpow_eq_lintegral S.isOpen_carrier.measurableSet hp
      (measurable_indicator_mul_exp S.isOpen_carrier (hφ.div_const p) hfm).aestronglyMeasurable,
      lintegral_map' hGm.aemeasurable haem,
      setLIntegral_eq_of_vanish S.isOpen_carrier.measurableSet hFo.measurableSet hFS
        fun x hx hxF ↦ by rw [hf0 x hx hxF, norm_zero, Real.zero_rpow hp.ne', zero_mul,
          ENNReal.ofReal_zero]]
    refine setLIntegral_congr_fun hFo.measurableSet fun x hx ↦ ?_
    have hx' : S.collar i x ∈ An := hx.2
    have e1 : (S.collar i).symm (S.collar i x) = x := (S.collar i).left_inv hx.1
    have e2 : p * (φ x / p) = φ x := mul_div_cancel₀ _ hp.ne'
    simp only [hG, hg, hψ, indicator_of_mem hx', Function.comp_apply, e1, e2]
  -- the norm of the disc
  have hN' := lpNorm_dm1_rpow hΦ hp hAm hAD hgm fun ζ hζ ↦ indicator_of_notMem hζ _
  -- the integrands are comparable
  have hcmp : ∀ ζ ∈ An,
      ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ))) * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) / 4)
        ≤ c * G ζ ∧
      G ζ ≤ d * (ENNReal.ofReal (‖g ζ‖ ^ p * Real.exp (-(p * Φ ζ)))
        * ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) / 4)) := by
    intro ζ hζ
    have hψζ : ψ ζ = φ ((S.collar i).symm ζ) := indicator_of_mem hζ _
    exact integrand_compare hζ.2 (by positivity) (hψζ ▸ hC ζ hζ.1 hζ.2)
  have hres : areaDisc.restrict {ζ | t < ‖ζ‖} = areaDisc.restrict An :=
    areaDisc_restrict_norm_gt t
  constructor
  · refine le_rpow_inv_mul_of_rpow_le hp ?_
    rw [hN', hN]
    refine (setLIntegral_mono' hAm fun ζ hζ ↦ (hcmp ζ hζ).1).trans ?_
    rw [lintegral_const_mul _ hGm]
    have h1 : ∫⁻ ζ in An, G ζ ∂areaDisc
        ≤ B * ∫⁻ ζ, G ζ ∂(A.restrict (S.funnel i t)).map (S.collar i) := by
      have hB0 : B ≠ 0 := (zero_lt_one.trans_le hB1).ne'
      have h2 := lintegral_mono' hlo (le_refl G)
      rw [hres, show ∀ μ : Measure ℂ, B⁻¹ • μ = ((B⁻¹ : ℝ≥0) : ℝ≥0∞) • μ from fun _ ↦ rfl,
        lintegral_smul_measure, smul_eq_mul, ENNReal.coe_inv hB0] at h2
      exact (ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hB0) ENNReal.coe_ne_top).1 h2
    refine (mul_le_mul_right h1 c).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_self_add _
  · refine le_rpow_inv_mul_of_rpow_le hp ?_
    rw [hN', hN]
    refine (lintegral_mono' hup (le_refl G)).trans ?_
    rw [hres, show ∀ μ : Measure ℂ, B • μ = (B : ℝ≥0∞) • μ from fun _ ↦ rfl,
      lintegral_smul_measure, smul_eq_mul]
    refine (mul_le_mul_right (setLIntegral_mono' (μ := areaDisc) hAm fun ζ hζ ↦
      (hcmp ζ hζ).2) _).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
    exact mul_le_mul_left le_add_self _

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The comparison of the norms of the data of the surface and of the disc near an end. -/
theorem exists_compare_data {Λ : Set X} (hΛ : Λ.Countable) {φ : X → ℝ} {Φ : ℂ → ℝ} {p : ℝ}
    (hp : 0 < p) {i : Fin S.numEnds} {t C : ℝ}
    (hC : ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      |p * Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C) :
    ∃ k : ℝ≥0, ∀ v : X → ℂ,
      let Λ' := S.collar i '' (Λ ∩ S.funnel i t)
      let v' := Λ'.indicator (v ∘ (S.collar i).symm)
      lpNorm Λ' Φ (cnt1 Λ') (ENNReal.ofReal p) v'
          ≤ k * lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)
            ((Λ ∩ S.funnel i t).indicator v) ∧
        lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)
            ((Λ ∩ S.funnel i t).indicator v)
          ≤ k * lpNorm Λ' Φ (cnt1 Λ') (ENNReal.ofReal p) v' := by
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.exp C)
  refine ⟨(K ^ p⁻¹).toNNReal, fun v ↦ ?_⟩
  intro Λ' v'
  rw [ENNReal.coe_toNNReal
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp.le) ENNReal.ofReal_ne_top)]
  set T := Λ ∩ S.funnel i t
  have hTc : T.Countable := hΛ.mono inter_subset_left
  have hΛ' : Λ'.Countable := hTc.image _
  have hinj : InjOn (S.collar i) T := (S.collar i).injOn.mono fun x hx ↦ hx.2.1
  -- the two sums over `T`
  have hD : lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p) (T.indicator v) ^ p
      = ∑' l : T, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l)) := by
    rw [lpNorm_rpow_eq_tsum hΛ _ _ hp,
      tsum_subtype Λ fun x ↦ ENNReal.ofReal
        (‖T.indicator v x‖ ^ p * Real.exp (-(p * (φ x / p)))) * Measure.count {x},
      tsum_subtype T fun x ↦ ENNReal.ofReal (‖v x‖ ^ p * Real.exp (-φ x))]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx.1, indicator_of_mem hx, indicator_of_mem hx,
        Measure.count_singleton, mul_one, mul_div_cancel₀ _ hp.ne']
    · rw [indicator_of_notMem hx]
      by_cases hxΛ : x ∈ Λ
      · rw [indicator_of_mem hxΛ, indicator_of_notMem hx, norm_zero, Real.zero_rpow hp.ne',
          zero_mul, ENNReal.ofReal_zero, zero_mul]
      · rw [indicator_of_notMem hxΛ]
  have hD' : lpNorm Λ' Φ (cnt1 Λ') (ENNReal.ofReal p) v' ^ p
      = ∑' l : T, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-(p * Φ (S.collar i l))))
          * ENNReal.ofReal (1 - ‖S.collar i l‖ ^ 2) := by
    rw [lpNorm_rpow_eq_tsum hΛ' _ _ hp,
      tsum_image (g := S.collar i) (fun z ↦ ENNReal.ofReal
        (‖v' z‖ ^ p * Real.exp (-(p * Φ z))) * cnt1 Λ' {z}) hinj]
    refine tsum_congr fun l ↦ ?_
    have hl : S.collar i l ∈ Λ' := mem_image_of_mem _ l.property
    have e : v' (S.collar i l) = v l := by
      simp only [v', indicator_of_mem hl, Function.comp_apply, (S.collar i).left_inv l.property.2.1]
    rw [e, cnt1_singleton hl]
  have hcmp : ∀ l : T,
      ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-(p * Φ (S.collar i l))))
          * ENNReal.ofReal (1 - ‖S.collar i l‖ ^ 2)
        ≤ K * ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l)) ∧
      ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l))
        ≤ K * (ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-(p * Φ (S.collar i l))))
          * ENNReal.ofReal (1 - ‖S.collar i l‖ ^ 2)) := by
    intro l
    set ζ := S.collar i l
    have h1 : t < ‖ζ‖ := l.property.2.2.1
    have h2 : ‖ζ‖ < 1 := l.property.2.2.2
    have h0 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have hb := abs_le.1 (hC ζ h1 h2)
    have e1 : (S.collar i).symm ζ = l := (S.collar i).left_inv l.property.2.1
    rw [e1] at hb
    have e : Real.exp (-(p * Φ ζ)) * (1 - ‖ζ‖ ^ 2)
        = Real.exp (-(p * Φ ζ) + Real.log (1 - ‖ζ‖ ^ 2)) := by
      rw [Real.exp_add, Real.exp_log h0]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, e]
    constructor
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [hb.1])) (by positivity))
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [hb.2])) (by positivity))
  constructor
  · refine le_rpow_inv_mul_of_rpow_le hp ?_
    rw [hD, hD', ← ENNReal.tsum_mul_left]
    exact _root_.tsum_le_tsum fun l ↦ (hcmp l).1
  · refine le_rpow_inv_mul_of_rpow_le hp ?_
    rw [hD, hD', ← ENNReal.tsum_mul_left]
    exact _root_.tsum_le_tsum fun l ↦ (hcmp l).2

/-- Plancherel-Polya near the ends for the `L^p` norms of the surface. -/
theorem hasPP_lpNorm (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {A : Measure X} (hA : IsHypArea S.carrier A)
    {φ : X → ℝ} (hφ : ContinuousOn φ S.carrier) (Φ : Fin S.numEnds → ℂ → ℝ)
    (m : Fin S.numEnds → Measure ℂ) (hw : ∀ i, IsDiscWeight (Φ i) (m i)) {p : ℝ} (hp : 1 ≤ p)
    (hC : ∀ i, ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      |p * Φ i ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C)
    {Λ : Set X} (hΛc : Λ.Countable) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) :
    HasPP S (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p)) Λ
      (lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)) := by
  intro i t ht
  have hp0 : 0 < p := one_pos.trans_le hp
  have hP : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  obtain ⟨δ, hδ, hsep⟩ := exists_sep_image_collar hc hf hΛ hs ht
  obtain ⟨K, hK⟩ := exists_lpNorm_data_le (hw i) hδ hsep hP
  obtain ⟨C, hCt⟩ := hC i t ht
  obtain ⟨k, hk⟩ := exists_compare_data (S := S) hΛc (φ := φ) (Φ := Φ i) hp0 hCt
  obtain ⟨k', hk'⟩ := compareNorm_lpNorm hc hf hA hφ (hw i).weight.continuousOn hp0 (hC i) t ht
  refine ⟨k * K * k', fun s hst u hu hud ↦ ?_⟩
  set N := lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p)
  have hs0 : 0 ≤ s := le_trans (mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg _ _)) hst
  set An := {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hAo : IsOpen An := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hAt : An ⊆ (S.collar i).target := fun ζ hζ ↦
    FiniteSurface.mem_collar_target (ht.1.trans hζ.1) hζ.2
  have hFo := FiniteSurface.isOpen_funnel (S := S) (i := i) t
  have hFS : S.funnel i t ⊆ S.carrier := S.funnel_subset_carrier t
  have hAF : MapsTo (S.collar i).symm An (S.funnel i t) := fun ζ hζ ↦
    ⟨(S.collar i).map_target (hAt hζ), by rw [(S.collar i).right_inv (hAt hζ)]; exact hζ⟩
  set f := (S.funnel i t).indicator u with hfdef
  have hfm : MeasOn S.carrier f := by
    unfold MeasOn
    rw [hfdef, indicator_indicator, inter_comm, ← indicator_indicator]
    exact hu.indicator hFo.measurableSet
  have hf0 : ∀ x ∈ S.carrier, x ∉ S.funnel i t → f x = 0 := fun x _ hx ↦
    indicator_of_notMem hx _
  set u' := An.indicator (f ∘ (S.collar i).symm) with hu'
  have hu'm : Measurable u' := measurable_indicator_comp_symm _ hAo hAt
    (fun ζ hζ ↦ hFS (hAF hζ)) hfm
  have hfar : farEnd S i (s + 1) ⊆ S.funnel i t :=
    farEnd_subset_funnel ht (by linarith)
  have hdiff : DifferentiableOn ℂ u' {ζ | ζ ∈ ball (0 : ℂ) 1 ∧ s < dd 0 ζ} := by
    have ht0 : 0 ≤ t := (S.inner_mem i).1.le.trans ht.1.le
    have hsub : {ζ | ζ ∈ ball (0 : ℂ) 1 ∧ s < dd 0 ζ} ⊆ An := fun ζ hζ ↦ by
      have h1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ.1
      exact ⟨lt_norm_of_two_mul_hyperbolicDist_lt ht0 ht.2 h1 (hst.trans_lt hζ.2), h1⟩
    have hmaps : MapsTo (S.collar i).symm {ζ | ζ ∈ ball (0 : ℂ) 1 ∧ s < dd 0 ζ}
        (farEnd S i s) := fun ζ hζ ↦ by
      have hA' := hsub hζ
      have hx := hAF hA'
      refine ⟨⟨hx.1, ht.1.trans hx.2.1, hx.2.2⟩, ?_⟩
      rw [(S.collar i).right_inv (hAt hA')]
      exact hζ.2
    have h1 := hud.comp (((contMDiffOn_symm_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
      one_ne_zero).mono (hsub.trans hAt)) hmaps
    refine (mdifferentiableOn_iff_differentiableOn.1 h1).congr fun ζ hζ ↦ ?_
    have hA' := hsub hζ
    rw [hu', indicator_of_mem hA', Function.comp_apply, hfdef, indicator_of_mem (hAF hA'),
      Function.comp_apply]
  set Λf := Λ ∩ farEnd S i (s + 1)
  set v := Λf.indicator u with hv
  have hTv : (Λ ∩ S.funnel i t).indicator v = v := by
    have hsub : Λf ⊆ Λ ∩ S.funnel i t := fun x hx ↦ ⟨hx.1, hfar hx.2⟩
    rw [hv, indicator_indicator, inter_eq_right.2 hsub]
  have h1 := (hk v).2
  rw [hTv] at h1
  set Λi := S.collar i '' (Λ ∩ S.funnel i t) with hΛi
  have e : lpNorm Λi (Φ i) (cnt1 Λi) (ENNReal.ofReal p) (Λi.indicator (v ∘ (S.collar i).symm))
      = lpNorm Λi (Φ i) (cnt1 Λi) (ENNReal.ofReal p)
        ((Λi ∩ {l | s + 1 < dd 0 l}).indicator u') := by
    unfold lpNorm
    congr 1
    refine indicator_congr fun z hz ↦ ?_
    congr 1
    rw [indicator_of_mem hz]
    obtain ⟨x, hx, rfl⟩ := hz
    have ex : (S.collar i).symm (S.collar i x) = x := (S.collar i).left_inv hx.2.1
    have hzΛ : S.collar i x ∈ Λi := mem_image_of_mem _ hx
    rw [Function.comp_apply, ex]
    by_cases h : s + 1 < dd 0 (S.collar i x)
    · have hxf : x ∈ Λf := ⟨hx.1, ⟨hx.2.1, ht.1.trans hx.2.2.1, hx.2.2.2⟩, h⟩
      have hxA : S.collar i x ∈ An := hx.2.2
      rw [hv, indicator_of_mem hxf, indicator_of_mem (show S.collar i x ∈ Λi ∩ _ from ⟨hzΛ, h⟩),
        hu', indicator_of_mem hxA, Function.comp_apply, ex, hfdef, indicator_of_mem hx.2]
    · have hxf : x ∉ Λf := fun h' ↦ h h'.2.2
      rw [hv, indicator_of_notMem hxf,
        indicator_of_notMem (show S.collar i x ∉ Λi ∩ _ from fun h' ↦ h h'.2)]
  rw [e] at h1
  have h2 := hK s hs0 u' (show MeasOn (ball 0 1) u' from hu'm.indicator measurableSet_ball) hdiff
  have h3 := (hk' f hfm hf0).1
  have h4 : N f ≤ N u := by
    have hNn : IsWeightedNorm S.carrier N := isWeightedNorm_lpNorm S.isOpen_carrier
      (hφ.div_const p) (isLocallyLebesgue_area S.isOpen_carrier hf hA) hP
    refine hNn.mono _ _ hfm fun x _ ↦ ?_
    exact norm_indicator_le_norm_self _ _
  refine h1.trans ((mul_le_mul_right (h2.trans (mul_le_mul_right (h3.trans
    (mul_le_mul_right h4 _)) _)) _).trans_eq ?_)
  push_cast
  ring

end FRS
