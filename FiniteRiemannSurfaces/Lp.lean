/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Lp.Surface
public import FiniteRiemannSurfaces.Lp.Density

/-!
# Theorems 16 and 17: the `L^p` norms (blueprint M16)

`theorem16` describes the interpolating sets of `A^p_φ(S)`, `1 ≤ p < ∞`, by the upper density, and
`theorem17` is the weighted `L^p` estimate for `∂̄`. The norms and their comparison near the ends
are in `Lp/Tools.lean` and `Lp/Surface.lean`, the facts on the densities in `Lp/Density.lean`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS

open Disc Density

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X)

/-- `f` belongs to `A^p_φ(S)`: holomorphic on `S` with `∫_S |f|^p e^{-φ} dA` finite. -/
def MemAp (S : Set X) (A : Measure X) (φ : X → ℝ) (p : ℝ) (f : X → ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S ∧ ∫⁻ z in S, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-φ z)) ∂A < ∞

/-- `Λ` is interpolating for `A^p_φ(S)`. -/
def IsInterpolatingLp (S : Set X) (A : Measure X) (φ : X → ℝ) (p : ℝ) (Λ : Set X) : Prop :=
  ∀ v : X → ℂ, ∑' l : Λ, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l)) < ∞ →
    ∃ f, MemAp S A φ p f ∧ ∀ l ∈ Λ, f l = v l

omit [ChartedSpace ℂ X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] in
/-- The push-forward by a chart respects the order of measures. -/
private theorem map_chart_mono (e : OpenPartialHomeomorph X ℂ) {μ₁ μ₂ : Measure X} (h : μ₁ ≤ μ₂) :
    (μ₁.restrict e.source).map e ≤ (μ₂.restrict e.source).map e := by
  have hm : ∀ μ : Measure X, AEMeasurable e (μ.restrict e.source) := fun μ ↦
    e.continuousOn.aemeasurable e.open_source.measurableSet
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hm _) hs, Measure.map_apply_of_aemeasurable (hm _) hs]
  exact Measure.restrict_mono subset_rfl h _

omit [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A measure comparable with the hyperbolic area has a bounded Laplacian. -/
private theorem hasBoundedLaplacian_of_le {V : Set X} {A μ : Measure X} (hA : IsHypArea V A)
    {c C : ℝ≥0} (hc : 0 < c) (h₁ : c • A ≤ μ) (h₂ : μ ≤ C • A) : HasBoundedLaplacian V μ := by
  refine ⟨c, C, hc, fun e he ↦ ?_⟩
  intro B
  have hB : B = (A.restrict e.source).map e := (hA.2 e he).symm
  have hsmul : ∀ k : ℝ≥0, ((k • A).restrict e.source).map e = k • (A.restrict e.source).map e :=
    fun k ↦ by
      rw [show k • A = (k : ℝ≥0∞) • A from rfl, Measure.restrict_smul, Measure.map_smul _
        (e.continuousOn.aemeasurable e.open_source.measurableSet)]
      rfl
  rw [hB, ← hsmul, ← hsmul]
  exact ⟨map_chart_mono e h₁, map_chart_mono e h₂⟩

omit [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- P1: the hypotheses of §4 give a bounded Laplacian. -/
theorem hasBoundedLaplacian_of_area {A ν : Measure X} (hA : IsHypArea S.carrier A) {ε M : ℝ≥0}
    (hε : 0 < ε)
    (h₁ : ε • A ≤ ν) (h₂ : ν ≤ M • A) : HasBoundedLaplacian S.carrier ν ∧
    HasBoundedLaplacian S.carrier (A + ν) := by
  refine ⟨hasBoundedLaplacian_of_le hA hε h₁ h₂,
    hasBoundedLaplacian_of_le hA (c := 1 + ε) (C := 1 + M) (add_pos_of_pos_of_nonneg one_pos
      zero_le) ?_ ?_⟩
  · rw [add_smul, one_smul]
    exact add_le_add_right h₁ _
  · rw [add_smul, one_smul]
    exact add_le_add_right h₂ _

omit [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- P2: the norm of `S`. Without measurability `eLpNorm` is `∞`. -/
theorem lpNorm_rpow {A : Measure X} (φ : X → ℝ) {p : ℝ} (hp : 1 ≤ p) {f : X → ℂ} (hf : Measurable
    (S.carrier.indicator f))
    (hφ : ContinuousOn φ S.carrier) : lpNorm S.carrier (fun x ↦ φ x / p) A
    (ENNReal.ofReal p) f ^ p =
      ∫⁻ z in S.carrier, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-φ z)) ∂A := by
  have hp0 : 0 < p := one_pos.trans_le hp
  rw [lpNorm_rpow_eq_lintegral S.isOpen_carrier.measurableSet hp0
    (measurable_indicator_mul_exp S.isOpen_carrier (hφ.div_const p) hf).aestronglyMeasurable]
  simp only [mul_div_cancel₀ _ hp0.ne']

omit [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- Interpolation in `A^p_φ(S)` is interpolation for the `L^p` norms. -/
theorem isInterpolatingLp_iff {A : Measure X} {φ : X → ℝ} (hφ : ContinuousOn φ S.carrier) {p : ℝ}
    (hp : 1 ≤ p)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hc : Λ.Countable) : IsInterpolatingLp S.carrier A φ p Λ ↔
      IsInterpN S.carrier (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p)) Λ
        (lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set N := lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p) with hNdef
  set D := lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p) with hDdef
  have hidem : ∀ (V : Set X) (σ : Measure X) (g : X → ℂ),
      lpNorm V (fun x ↦ φ x / p) σ (ENNReal.ofReal p) (V.indicator g)
        = lpNorm V (fun x ↦ φ x / p) σ (ENNReal.ofReal p) g := fun V σ g ↦ by
    unfold lpNorm
    congr 1
    exact indicator_congr fun x hx ↦ by rw [indicator_of_mem hx]
  have hfin : ∀ a : ℝ≥0∞, a < ∞ ↔ a ^ p < ∞ := fun a ↦ (ENNReal.rpow_lt_top_iff_of_pos hp0).symm
  have hD : ∀ v : X → ℂ, D (Λ.indicator v) < ∞ ↔
      ∑' l : Λ, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l)) < ∞ := fun v ↦ by
    rw [hDdef, hidem, hfin, lpNorm_rpow_eq_tsum hc _ _ hp0]
    simp only [Measure.count_singleton, mul_one, mul_div_cancel₀ _ hp0.ne']
  have hN : ∀ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier →
      (N (S.carrier.indicator f) < ∞ ↔
        ∫⁻ z in S.carrier, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-φ z)) ∂A < ∞) := fun f hf ↦ by
    rw [hNdef, hidem, hfin, lpNorm_rpow S φ hp
      (measOn_of_continuousOn S.isOpen_carrier hf.continuousOn) hφ]
  constructor
  · intro h v hv
    obtain ⟨f, ⟨hf, hfN⟩, hfv⟩ := h v ((hD v).1 hv)
    exact ⟨f, hf, (hN f hf).2 hfN, hfv⟩
  · intro h v hv
    obtain ⟨f, hf, hfN, hfv⟩ := h v ((hD v).2 hv)
    exact ⟨f, ⟨hf, (hN f hf).1 hfN⟩, hfv⟩
omit [CompactSpace X] [ConnectedSpace X] in
/-- P3: the constant of interpolation in the disc, from I1 and D6(a). -/
theorem isInterpN_disc_iff {Φ : ℂ → ℝ} (hΦ : ContinuousOn Φ 𝔻) {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (hc :
    Λ.Countable)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpN 𝔻 (lpNorm 𝔻 Φ dm1 p) Λ (lpNorm Λ Φ (cnt1 Λ) p) ↔ ∃ K, IsInterpWith p Φ Λ K := by
  have hN : ∀ f : ℂ → ℂ, lpNorm 𝔻 Φ dm1 p (indicator 𝔻 f) = eLpNorm (wt Φ f) p dm1 := by
    intro f
    have e : lpNorm (ball 0 1) Φ dm1 p (indicator (ball 0 1) f) = lpNorm (ball 0 1) Φ dm1 p f := by
      unfold lpNorm
      congr 1
      exact indicator_congr fun x hx ↦ by rw [indicator_of_mem hx]
    exact e.trans (lpNorm_eq measurableSet_ball dm1_compl p f)
  have hD : ∀ v : ℂ → ℂ, lpNorm Λ Φ (cnt1 Λ) p v = eLpNorm (wt Φ v) p (cnt1 Λ) := fun v ↦
    lpNorm_eq hc.measurableSet (cnt1_compl hc) p v
  have hDi : ∀ v : ℂ → ℂ, lpNorm Λ Φ (cnt1 Λ) p (Λ.indicator v)
      = eLpNorm (wt Φ v) p (cnt1 Λ) := fun v ↦ by
    rw [← hD]
    unfold lpNorm
    congr 1
    exact indicator_congr fun x hx ↦ by rw [indicator_of_mem hx]
  constructor
  · intro h
    have hdata : IsDataNorm Λ (lpNorm Λ Φ (cnt1 Λ) p) := by
      have := isDataNorm_eLpNorm hc (cnt1_compl hc) (fun l hl ↦ by
        have h1 : ‖l‖ < 1 := mem_ball_zero_iff.1 (hΛ hl)
        have h0 : (0 : ℝ) < 1 - ‖l‖ ^ 2 := by nlinarith [norm_nonneg l]
        rw [cnt1_singleton hl]
        exact ⟨(ENNReal.ofReal_pos.2 h0).ne', ENNReal.ofReal_ne_top⟩) Φ hp
      rw [show lpNorm Λ Φ (cnt1 Λ) p = _ from funext hD]
      exact this
    obtain ⟨K, hK⟩ := IsInterpN.exists_const (V := ball (0 : ℂ) 1) isOpen_ball
      (isWeightedNorm_lpNorm isOpen_ball hΦ isLocallyLebesgue_dm1 hp) hdata subset_rfl hΛ h
    refine ⟨K, fun v hv ↦ ?_⟩
    obtain ⟨f, hf, hfv, hfN⟩ := hK v (by rwa [hDi])
    replace hfN : eLpNorm (wt Φ f) p dm1 ≤ K * eLpNorm (wt Φ v) p (cnt1 Λ) := by
      rw [← hN, ← hDi]
      exact hfN
    exact ⟨f, ⟨mdifferentiableOn_iff_differentiableOn.1 hf,
      hfN.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hv)⟩, hfv, hfN⟩
  · rintro ⟨K, hK⟩ v hv
    rw [hDi] at hv
    obtain ⟨f, hf, hfv, -⟩ := hK v hv
    refine ⟨f, mdifferentiableOn_iff_differentiableOn.2 hf.1, ?_, hfv⟩
    rw [hN]
    exact hf.2

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] in
/-- A radius larger than all the inner radii. -/
private theorem exists_radius : ∃ s₀ < (1 : ℝ), ∀ i, S.inner i < s₀ := by
  have hne : (Finset.univ : Finset (Fin S.numEnds)).Nonempty :=
    ⟨⟨0, S.numEnds_pos⟩, Finset.mem_univ _⟩
  set a := Finset.univ.sup' hne S.inner
  have ha : a < 1 := (Finset.sup'_lt_iff hne).2 fun i _ ↦ (S.inner_mem i).2
  refine ⟨(a + 1) / 2, by linarith, fun i ↦ ?_⟩
  have : S.inner i ≤ a := Finset.le_sup' S.inner (Finset.mem_univ i)
  linarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- The compactness and the existence of a function on the closure of the surface. -/
private theorem isCompact_hasFunction :
    IsCompact (closure S.carrier) ∧ HasFunction (closure S.carrier) ∧
      HasCompactDbar S.carrier := by
  obtain ⟨p, hp⟩ := S.exists_notMem_closure
  have hne : closure S.carrier ≠ univ := fun h ↦ hp (h ▸ mem_univ p)
  exact ⟨isClosed_closure.isCompact, hasFunction_of_closure_ne_univ hne,
    hasCompactDbar S.isOpen_carrier hne⟩

/-- The discs of the ends with their weights, and what they give for the `L^p` norm of `S`:
comparison with the discs, the estimate for `∂̄` and the multipliers. -/
private theorem exists_disc_data {A ν : Measure X} (hA : IsHypArea S.carrier A) {φ : X → ℝ}
    (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν)
    (h₂ : ν ≤ M • A) {p : ℝ} (hp : 1 ≤ p) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (hs₀ : s₀ < 1) :
    ∃ (Φ : Fin S.numEnds → ℂ → ℝ) (m : Fin S.numEnds → Measure ℂ),
      (∀ i, IsDiscWeight (Φ i) (m i)) ∧
      (∀ i, ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
        |p * Φ i ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C) ∧
      (∀ i, ∃ s₁ < (1 : ℝ), (p.toNNReal • m i + areaDisc).restrict {ζ | s₁ < ‖ζ‖} =
        (((A + ν).restrict (S.funnel i s₀)).map (S.collar i)).restrict {ζ | s₁ < ‖ζ‖}) ∧
      HasFiniteMultiplier S.carrier
        (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p)) ∧
      ∃ C, HasDbarN S.carrier (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p)) C := by
  obtain ⟨hc, hf, hd⟩ := isCompact_hasFunction S
  have hp0 : 0 < p := one_pos.trans_le hp
  have hP : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hφ : ContinuousOn φ S.carrier := hw.continuousOn S.isOpen_carrier
  have hpn : (p.toNNReal : ℝ) = p := Real.coe_toNNReal p hp0.le
  choose Φ m hm hbound hmeas using fun i ↦ exists_disc_weight_Lp S hc hf hA hw hε h₁ h₂
    (p := p.toNNReal) (Real.one_le_toNNReal.2 hp) i (s₀ := s₀) ⟨h₀ i, hs₀⟩
  simp only [hpn] at hbound
  have hann : ∀ i, ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
      |p * Φ i ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2))| ≤ C := fun i t ht ↦ by
    obtain ⟨C, hC⟩ := hbound i
    exact exists_abs_weight_sub_le hφ (hm i).weight.continuousOn hp0 hs₀ hC ht
  have hN : IsWeightedNorm S.carrier
      (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p)) :=
    isWeightedNorm_lpNorm S.isOpen_carrier (hφ.div_const p)
      (isLocallyLebesgue_area S.isOpen_carrier hf hA) hP
  have hcmp := fun i ↦ compareNorm_lpNorm hc hf hA hφ (hm i).weight.continuousOn hp0 (hann i)
  have hmult := hasFiniteMultiplier_of_compareNorm hc hf hd hN Φ m hm hP ENNReal.ofReal_ne_top
    hcmp
  refine ⟨Φ, m, hm, hann, hmeas, hmult, ?_⟩
  exact theorem6N hc hf hd hN
    (fun i ↦ isWeightedNorm_lpNorm isOpen_ball (hm i).weight.continuousOn isLocallyLebesgue_dm1
      hP) hcmp (fun i ↦ exists_hasDbarN_lpNorm_disc (hm i) hP)
    (coreReduction_lpNorm S.isOpen_carrier hf hc (hφ.div_const p)
      (isLocallyLebesgue_area S.isOpen_carrier hf hA) hP) hmult

/-- **Theorem 17**: for a smooth form with finite weighted `L^p` norm there is a smooth solution of
`∂̄u = η` whose norm is at most a constant times that of the form. -/
theorem theorem17 {A ν : Measure X} (hA : IsHypArea S.carrier A) {φ : X → ℝ}
    (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν) (h₂ : ν ≤
    M • A) {p : ℝ}
    (hp : 1 ≤ p) : ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn S.carrier →
      ∫⁻ x in S.carrier, η.length S.carrier x ^ p * ENNReal.ofReal (Real.exp (-φ x)) ∂A < ∞ →
      ∃ u : X → ℂ, IsSmoothOn S.carrier u ∧ IsDbarSol S.carrier u η ∧
        ∫⁻ x in S.carrier, ENNReal.ofReal (‖u x‖ ^ p * Real.exp (-φ x)) ∂A ≤
          C * ∫⁻ x in S.carrier, η.length S.carrier x ^ p * ENNReal.ofReal (Real.exp
          (-φ x)) ∂A := by
  obtain ⟨hc, -, -⟩ := isCompact_hasFunction S
  have hp0 : 0 < p := one_pos.trans_le hp
  have hφ : ContinuousOn φ S.carrier := hw.continuousOn S.isOpen_carrier
  obtain ⟨s₀, hs₀, h₀⟩ := exists_radius S
  obtain ⟨-, -, -, -, -, -, C, hC⟩ := exists_disc_data S hA hw hε h₁ h₂ hp h₀ hs₀
  refine ⟨C ^ p, fun η hη hfin ↦ ?_⟩
  set N := lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p) with hNdef
  set I := ∫⁻ x in S.carrier, η.length S.carrier x ^ p * ENNReal.ofReal (Real.exp (-φ x)) ∂A
  have hlen : N (η.lengthC S.carrier) ^ p ≤ I := by
    rw [hNdef, lpNorm_rpow S φ hp (measOn_lengthC_of_isOpen S.isOpen_carrier hc hη) hφ]
    refine lintegral_mono fun x ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hp0.le) _
    rw [Form01.lengthC, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  obtain ⟨u, hu, hsol, huN⟩ := hC η hη
    ((ENNReal.rpow_lt_top_iff_of_pos hp0).1 (hlen.trans_lt hfin))
  refine ⟨u, hu, hsol, ?_⟩
  rw [← lpNorm_rpow S φ hp (measOn_of_continuousOn S.isOpen_carrier hu.continuousOn) hφ,
    ENNReal.coe_rpow_of_nonneg _ hp0.le]
  refine (ENNReal.rpow_le_rpow huN hp0.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  exact mul_le_mul_right hlen _

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- The measure of an end, restricted to a smaller annulus, is the measure of the smaller end. -/
private theorem restrict_map_funnel {i : Fin S.numEnds} {s₀ s : ℝ} (h : s₀ ≤ s) (μ : Measure X) :
    ((μ.restrict (S.funnel i s₀)).map (S.collar i)).restrict {ζ | s < ‖ζ‖}
      = (μ.restrict (S.funnel i s)).map (S.collar i) := by
  have haem : ∀ t : ℝ, AEMeasurable (S.collar i) (μ.restrict (S.funnel i t)) := fun t ↦
    ((S.collar i).continuousOn.mono fun x (hx : x ∈ S.funnel i t) ↦ hx.1).aemeasurable
      (FiniteSurface.isOpen_funnel (S := S) (i := i) t).measurableSet
  have hΩ : MeasurableSet {ζ : ℂ | s < ‖ζ‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hF : ∀ t : ℝ, NullMeasurableSet (S.funnel i t) μ := fun t ↦
    (FiniteSurface.isOpen_funnel (S := S) (i := i) t).measurableSet.nullMeasurableSet
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable (haem s₀) (hB.inter hΩ),
    Measure.map_apply_of_aemeasurable (haem s) hB, Measure.restrict_apply₀' (hF s₀),
    Measure.restrict_apply₀' (hF s)]
  congr 1
  ext x
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3.1, h2, h3.2.2⟩, fun ⟨h1, h3⟩ ↦
    ⟨⟨h1, h3.2.1⟩, h3.1, h.trans_lt h3.2.1, h3.2.2⟩⟩

/-- The local conditions for the discs of finitely many ends hold with common constants. -/
private theorem forall_eventuallyLCp_iff {n : ℕ} (hn : 0 < n) (L : Fin n → Set ℂ)
    (μ : Fin n → Measure ℂ) :
    (∀ i, EventuallyLCp (L i) (μ i)) ↔
      ∃ ε > (0 : ℝ), ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ s < (1 : ℝ), ∀ i, LCp R ε s (L i) (μ i) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  constructor
  · intro h
    choose ε hε R₁ h using h
    refine ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff hne).2 fun i _ ↦ hε i,
      Finset.univ.sup' hne R₁, fun R hR ↦ ?_⟩
    choose s hs hL using fun i ↦ h i R ((Finset.le_sup' R₁ (Finset.mem_univ i)).trans hR)
    exact ⟨Finset.univ.sup' hne s, (Finset.sup'_lt_iff hne).2 fun i _ ↦ hs i, fun i ↦
      LCp.mono (hL i) (Finset.inf'_le ε (Finset.mem_univ i))
        (Finset.le_sup' s (Finset.mem_univ i))⟩
  · rintro ⟨ε, hε, R₁, h⟩ i
    refine ⟨ε, hε, R₁, fun R hR ↦ ?_⟩
    obtain ⟨s, hs, hL⟩ := h R hR
    exact ⟨s, hs, hL i⟩

/-- Step 5 of Theorem 16: near the end, the measure of the disc weight and `ν / p` are close, so
that they satisfy the local condition for the same sets. -/
private theorem eventuallyLCp_iff_push {A ν : Measure X} (hA : IsHypArea S.carrier A) {ε : ℝ≥0}
    (hε : 0 < ε) (h₁ : ε • A ≤ ν) {p : ℝ≥0} (hp : p ≠ 0) {i : Fin S.numEnds} {s₀ : ℝ}
    {Φ : ℂ → ℝ} {m : Measure ℂ} (hm : IsDiscWeight Φ m)
    (hmeas : ∃ s₁ < (1 : ℝ), (p • m + areaDisc).restrict {ζ | s₁ < ‖ζ‖} =
      (((A + ν).restrict (S.funnel i s₀)).map (S.collar i)).restrict {ζ | s₁ < ‖ζ‖})
    (hs₀ : s₀ < 1) (Λ : Set ℂ) :
    EventuallyLCp Λ m ↔ EventuallyLCp Λ (S.push i s₀ (p⁻¹ • ν)) := by
  obtain ⟨hc, hf, -⟩ := isCompact_hasFunction S
  obtain ⟨cm, Cm, hcm, hDW⟩ := hm.exists_isDW
  obtain ⟨s₁, hs₁, heq⟩ := hmeas
  have := sigmaFinite_areaDisc
  set c : ℝ≥0 := min cm (p⁻¹ * (ε * 2⁻¹))
  have hc0 : 0 < c := lt_min hcm (mul_pos (inv_pos.2 (pos_iff_ne_zero.2 hp))
    (mul_pos hε (by norm_num)))
  have haem : ∀ μ : Measure X, AEMeasurable (S.collar i) (μ.restrict (S.funnel i s₀)) :=
    fun μ ↦ ((S.collar i).continuousOn.mono
      fun x (hx : x ∈ S.funnel i s₀) ↦ hx.1).aemeasurable
      (FiniteSurface.isOpen_funnel (S := S) (i := i) s₀).measurableSet
  have hpush : S.push i s₀ (p⁻¹ • ν) = p⁻¹ • (ν.restrict (S.funnel i s₀)).map (S.collar i) := by
    unfold FiniteSurface.push
    rw [show p⁻¹ • ν = ((p⁻¹ : ℝ≥0) : ℝ≥0∞) • ν from rfl, Measure.restrict_smul,
      Measure.map_smul _ (haem ν)]
    rfl
  -- the comparisons near the boundary
  have key : ∀ θ : ℝ≥0, 0 < θ → ∃ s < (1 : ℝ),
      c • areaDisc.restrict {ζ | s < ‖ζ‖} ≤ S.push i s₀ (p⁻¹ • ν) ∧
      c • areaDisc.restrict {ζ | s < ‖ζ‖} ≤ m ∧
      m.restrict {ζ | s < ‖ζ‖} ≤ S.push i s₀ (p⁻¹ • ν) + θ • areaDisc ∧
      (S.push i s₀ (p⁻¹ • ν)).restrict {ζ | s < ‖ζ‖} ≤ m + θ • areaDisc := by
    intro θ hθ
    set η : ℝ≥0 := min 1 (θ * p * 2⁻¹)
    have hη0 : 0 < η := lt_min one_pos
      (mul_pos (mul_pos hθ (pos_iff_ne_zero.2 hp)) (by norm_num))
    have hηθ : p⁻¹ * (η * (1 + η)) ≤ θ := by
      have h1 : η * (1 + η) ≤ θ * p := by
        calc η * (1 + η) ≤ (θ * p * 2⁻¹) * (1 + 1) :=
              mul_le_mul' (min_le_right _ _) (add_le_add_right (min_le_left _ _) _)
          _ = θ * p := by
              rw [one_add_one_eq_two, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
      refine (mul_le_mul_right h1 _).trans_eq ?_
      rw [mul_left_comm, inv_mul_cancel₀ hp, mul_one]
    obtain ⟨s₂, hs₂, hratio⟩ := S.area_collar_ratio hc hf hA i hη0
    set s := max s₀ (max s₁ s₂)
    have hs1 : s < 1 := max_lt hs₀ (max_lt hs₁ hs₂.2)
    have h0s : s₀ ≤ s := le_max_left _ _
    have h1s : s₁ ≤ s := (le_max_left _ _).trans (le_max_right _ _)
    have h2s : s₂ ≤ s := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨hlo, hup⟩ := hratio s ⟨h2s, hs1⟩
    set Ω : Set ℂ := {ζ | s < ‖ζ‖}
    set Q := (A.restrict (S.funnel i s)).map (S.collar i) with hQ
    set N := (ν.restrict (S.funnel i s)).map (S.collar i) with hN
    have haems : ∀ μ : Measure X, AEMeasurable (S.collar i) (μ.restrict (S.funnel i s)) :=
      fun μ ↦ ((S.collar i).continuousOn.mono
        fun x (hx : x ∈ S.funnel i s) ↦ hx.1).aemeasurable
        (FiniteSurface.isOpen_funnel (S := S) (i := i) s).measurableSet
    have hsum : p • m.restrict Ω + areaDisc.restrict Ω = Q + N := by
      have hsub : Ω ⊆ {ζ | s₁ < ‖ζ‖} := fun ζ hζ ↦ h1s.trans_lt hζ
      have h := congrArg (fun μ : Measure ℂ ↦ μ.restrict Ω) heq
      simp only [Measure.restrict_restrict_of_subset hsub] at h
      rw [Measure.restrict_add, show p • m = (p : ℝ≥0∞) • m from rfl, Measure.restrict_smul,
        restrict_map_funnel S h0s, Measure.restrict_add, 
        AEMeasurable.map_add₀ (haems A) (haems ν)] at h
      exact h
    obtain ⟨ha, hb⟩ := measure_close_of_add_eq hp hsum hup hlo
    have hres : (S.push i s₀ (p⁻¹ • ν)).restrict Ω = p⁻¹ • N := by
      rw [hpush, show ∀ μ : Measure ℂ, p⁻¹ • μ = ((p⁻¹ : ℝ≥0) : ℝ≥0∞) • μ from fun _ ↦ rfl,
        Measure.restrict_smul, restrict_map_funnel S h0s]
      rfl
    have hθH : (p⁻¹ * (η * (1 + η))) • areaDisc.restrict Ω ≤ θ • areaDisc := by
      refine Measure.le_iff'.2 fun B ↦ ?_
      change ((p⁻¹ * (η * (1 + η)) : ℝ≥0) : ℝ≥0∞) * areaDisc.restrict Ω B ≤ θ * areaDisc B
      exact mul_le_mul' (ENNReal.coe_le_coe.2 hηθ) (Measure.restrict_le_self _)
    have hsmall : ∀ {a b : ℝ≥0}, a ≤ b → ∀ μ : Measure ℂ, a • μ ≤ b • μ := fun hab μ ↦
      Measure.le_iff'.2 fun B ↦ by
        change (_ : ℝ≥0∞) * μ B ≤ _ * μ B
        exact mul_le_mul_left (ENNReal.coe_le_coe.2 hab) _
    have hlowN : (ε * 2⁻¹) • areaDisc.restrict Ω ≤ N := by
      have h2 : (2⁻¹ : ℝ≥0) ≤ (1 + η)⁻¹ := by
        refine inv_anti₀ (add_pos_of_pos_of_nonneg one_pos zero_le) ?_
        rw [← one_add_one_eq_two]
        exact add_le_add_right (min_le_left _ _) _
      have h3 : ε • Q ≤ N := by
        refine Measure.le_iff.2 fun B hB ↦ ?_
        have h4 : (ε • A).restrict (S.funnel i s) ≤ ν.restrict (S.funnel i s) :=
          Measure.restrict_mono subset_rfl h₁
        change (ε : ℝ≥0∞) * Q B ≤ N B
        rw [hQ, hN, Measure.map_apply_of_aemeasurable (haems A) hB,
          Measure.map_apply_of_aemeasurable (haems ν) hB]
        rw [show ε • A = (ε : ℝ≥0∞) • A from rfl, Measure.restrict_smul] at h4
        exact h4 _
      rw [mul_smul]
      exact (nnreal_smul_measure_le ε ((hsmall h2 _).trans hlo)).trans h3
    have hmlow : c • areaDisc.restrict Ω ≤ m.restrict Ω := by
      have h := Measure.restrict_mono (subset_refl Ω) ((hsmall (min_le_left _ _) _).trans
        hDW.lower : c • areaDisc ≤ m)
      rwa [show c • areaDisc = (c : ℝ≥0∞) • areaDisc from rfl, Measure.restrict_smul] at h
    refine ⟨s, hs1, ?_, hmlow.trans Measure.restrict_le_self, ?_, ?_⟩
    · refine ((hsmall (min_le_right _ _) _).trans ?_).trans
        (hres ▸ Measure.restrict_le_self)
      rw [mul_smul]
      exact nnreal_smul_measure_le _ hlowN
    · exact ha.trans (add_le_add (hres ▸ Measure.restrict_le_self) hθH)
    · rw [hres]
      exact hb.trans (add_le_add Measure.restrict_le_self hθH)
  constructor
  · refine EventuallyLCp.of_close hc0 fun θ hθ ↦ ?_
    obtain ⟨s, hs, h1, -, h3, -⟩ := key θ hθ
    exact ⟨s, hs, h1, h3⟩
  · refine EventuallyLCp.of_close hc0 fun θ hθ ↦ ?_
    obtain ⟨s, hs, -, h2, -, h4⟩ := key θ hθ
    exact ⟨s, hs, h2, h4⟩

/-- **Theorem 16**: a uniformly separated `Λ` is interpolating for `A^p_φ(S)` if and only if the
upper density for `ν` is smaller than `1 / p`. -/
theorem theorem16 {A ν : Measure X} (hA : IsHypArea S.carrier A) {φ : X → ℝ}
    (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν) (h₂ : ν ≤
    M • A) {p : ℝ}
    (hp : 1 ≤ p) {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ) :
    IsInterpolatingLp S.carrier A φ p Λ ↔ upperDensity S.carrier ν Λ < ENNReal.ofReal (1 / p) := by
  obtain ⟨hc, hf, -⟩ := isCompact_hasFunction S
  have hp0 : 0 < p := one_pos.trans_le hp
  have hP : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hφ : ContinuousOn φ S.carrier := hw.continuousOn S.isOpen_carrier
  -- `Λ` is countable
  have hΛc : Λ.Countable := by
    obtain ⟨z, hz⟩ := S.isConnected_carrier.nonempty
    have hsub : Λ ⊆ ⋃ n : ℕ, Λ ∩ hypDisc S.carrier z n := fun l hl ↦ by
      have hfin := (N1 S hf).1 z hz l (hΛ hl)
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin
      exact mem_iUnion.2 ⟨n, hl, hΛ hl, by rwa [ENNReal.ofReal_natCast]⟩
    refine (countable_iUnion fun n : ℕ ↦ ?_).mono hsub
    obtain ⟨k, hk⟩ := (A5 S hc hf hΛ hs).1 n
    exact (finite_of_encard_le_coe (hk z hz)).countable
  obtain ⟨s₀, hs₀, h₀⟩ := exists_radius S
  obtain ⟨Φ, m, hm, hann, hmeas, hmult, hdbar⟩ := exists_disc_data S hA hw hε h₁ h₂ hp h₀ hs₀
  -- the hypotheses of Proposition 7
  have hset : IsInterpSetting S (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p)) Λ
      (lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)) := by
    refine
      { isCompact_closure := hc
        hasFunction := hf
        blaschke := S.hasBlaschke
        norm := isWeightedNorm_lpNorm S.isOpen_carrier (hφ.div_const p)
          (isLocallyLebesgue_area S.isOpen_carrier hf hA) hP
        dbar := hdbar
        multiplier := hmult
        subset := hΛ
        separated := hs
        data := ?_
        pp := hasPP_lpNorm hc hf hA hφ Φ m hm hp hann hΛc hΛ hs }
    have h0 : (Measure.count.restrict Λ) Λᶜ = 0 := by
      rw [Measure.restrict_apply hΛc.measurableSet.compl, compl_inter_self, measure_empty]
    have h1 : ∀ l ∈ Λ, (Measure.count.restrict Λ) {l} ≠ 0 ∧
        (Measure.count.restrict Λ) {l} ≠ ⊤ := fun l hl ↦ by
      rw [Measure.restrict_apply (measurableSet_singleton l),
        inter_eq_left.2 (singleton_subset_iff.2 hl), Measure.count_singleton]
      exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
    have e : lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)
        = fun v ↦ eLpNorm (fun x ↦ v x * ((Real.exp (-(φ x / p)) : ℝ) : ℂ)) (ENNReal.ofReal p)
          (Measure.count.restrict Λ) :=
      funext fun v ↦ eLpNorm_indicator_eq_eLpNorm_restrict hΛc.measurableSet.nullMeasurableSet
    rw [e]
    exact isDataNorm_eLpNorm hΛc h0 h1 _ hP
  have ht : ∀ i, s₀ ∈ Ioo (S.inner i) 1 := fun i ↦ ⟨h₀ i, hs₀⟩
  choose δ hδ hsep using fun i ↦ exists_sep_image_collar hc hf hΛ hs (ht i)
  have hball : ∀ i, S.collar i '' (Λ ∩ S.funnel i s₀) ⊆ ball 0 1 := fun i ↦ (hsep i).1
  have hcount : ∀ i, (S.collar i '' (Λ ∩ S.funnel i s₀)).Countable := fun i ↦
    (hΛc.mono inter_subset_left).image _
  have h7 := interpN_iff_disc hset (fun _ ↦ s₀) ht
    (N' := fun i ↦ lpNorm (ball 0 1) (Φ i) dm1 (ENNReal.ofReal p))
    (D' := fun i ↦ lpNorm (S.collar i '' (Λ ∩ S.funnel i s₀)) (Φ i)
      (cnt1 (S.collar i '' (Λ ∩ S.funnel i s₀))) (ENNReal.ofReal p))
    (fun i ↦ isInterpSetting_lpNorm_disc (S.inner_mem i) (hm i) hP ENNReal.ofReal_ne_top
      (hδ i) (hsep i))
    (fun i ↦ compareNorm_lpNorm hc hf hA hφ (hm i).weight.continuousOn hp0 (hann i))
    (fun i ↦ by
      obtain ⟨C, hC⟩ := hann i s₀ (ht i)
      exact exists_compare_data hΛc hp0 hC)
  -- the discs
  have hdisc : ∀ i, IsInterpN (ball 0 1) (lpNorm (ball 0 1) (Φ i) dm1 (ENNReal.ofReal p))
      (S.collar i '' (Λ ∩ S.funnel i s₀))
      (lpNorm (S.collar i '' (Λ ∩ S.funnel i s₀)) (Φ i)
        (cnt1 (S.collar i '' (Λ ∩ S.funnel i s₀))) (ENNReal.ofReal p)) ↔
      EventuallyLCp (S.pts i s₀ Λ) (S.push i s₀ (p.toNNReal⁻¹ • ν)) := by
    intro i
    obtain ⟨c, C, hc0, hDW⟩ := (hm i).exists_isDW
    refine (isInterpN_disc_iff (hm i).weight.continuousOn (hball i) (hcount i) hP).trans
      ((disc_interpWith_iff hc0 hDW (hδ i) (hsep i) hP).trans
      ((upperDensity_disc_lt_one_iff (hm i) (hδ i) (hsep i)).trans ?_))
    exact eventuallyLCp_iff_push S hA hε h₁ (Real.toNNReal_pos.2 hp0).ne' (hm i) (hmeas i) hs₀ _
  -- the density of the surface for `ν / p`
  have hp' : p.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hp0).ne'
  have hbd : HasBoundedLaplacian S.carrier (p.toNNReal⁻¹ • ν) := by
    refine (hasBoundedLaplacian_of_area S hA (ε := p.toNNReal⁻¹ * ε) (M := p.toNNReal⁻¹ * M)
      (mul_pos (inv_pos.2 (pos_iff_ne_zero.2 hp')) hε) ?_ ?_).1
    · rw [mul_smul]
      exact nnreal_smul_measure_le _ h₁
    · rw [mul_smul]
      exact nnreal_smul_measure_le _ h₂
  refine (isInterpolatingLp_iff S hφ hp hΛ hΛc).trans (h7.trans ((forall_congr' hdisc).trans
    ((forall_eventuallyLCp_iff S.numEnds_pos _ _).trans
    ((upperDensity_lt_one_iff S hc hf hΛ hbd hs s₀ h₀ hs₀).symm.trans ?_))))
  rw [upperDensity_const_mul _ _ _ (inv_ne_zero hp'), ENNReal.coe_inv hp', inv_inv,
    ENNReal.ofReal_div_of_pos hp0, ENNReal.ofReal_one,
    show ENNReal.ofReal p = (p.toNNReal : ℝ≥0∞) from rfl,
    mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 hp'))
    (Or.inl ENNReal.coe_ne_top)).symm

end FRS
