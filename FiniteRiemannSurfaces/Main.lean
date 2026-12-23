/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Interpolation
public import FiniteRiemannSurfaces.WeakLimits
public import FiniteRiemannSurfaces.Density.Compare
public import FiniteRiemannSurfaces.Disc.Density
public import FiniteRiemannSurfaces.Main.Lemmas

/-!
# Theorem 1 (blueprint M15)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS

open Disc Density

section Passage

variable {X : Type}

/-- The densities increase with the set: the case of the lower density. -/
private theorem lowerDensity_mono_points [TopologicalSpace X] [ChartedSpace ℂ X]
    [MeasurableSpace X] {V Λ Λ' : Set X} {μ : Measure X} (h : Λ' ⊆ Λ) :
    lowerDensity V μ Λ' ≤ lowerDensity V μ Λ := by
  refine liminf_le_liminf (Eventually.of_forall fun r ↦ iInf₂_mono fun z _ ↦ ?_)
  refine ENNReal.div_le_div_right ?_ _
  exact tsum_mono_subtype (fun l ↦ ENNReal.ofReal (green (hypDisc V z r) z l))
    (s := {l | l ∈ Λ' ∧ ENNReal.ofReal (1 / 2) < hypEDist V z l ∧ l ∈ hypDisc V z r})
    (t := {l | l ∈ Λ ∧ ENNReal.ofReal (1 / 2) < hypEDist V z l ∧ l ∈ hypDisc V z r})
    fun _ hl ↦ ⟨h hl.1, hl.2⟩

variable [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] (S : FiniteSurface X)

/-- Far enough in an end, the measure pushed by the collar does not depend on where the funnel
starts. -/
private theorem push_restrict_of_le [BorelSpace X] (μ : Measure X) (i : Fin S.numEnds) {s t : ℝ}
    (h : s ≤ t) : (S.push i s μ).restrict {ζ | t < ‖ζ‖} = S.push i t μ := by
  have hm : MeasurableSet {ζ : ℂ | t < ‖ζ‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hf : ∀ u, MeasurableSet (S.funnel i u) := fun u ↦
    (FiniteSurface.isOpen_funnel u).measurableSet
  have haem : ∀ u, AEMeasurable (S.collar i) (μ.restrict (S.funnel i u)) := fun u ↦
    ((S.collar i).continuousOn.mono fun x (hx : x ∈ S.funnel i u) ↦ hx.1).aemeasurable (hf u)
  unfold FiniteSurface.push
  rw [Measure.restrict_map_of_aemeasurable (haem s) hm,
    Measure.restrict_restrict₀' (hf s).nullMeasurableSet]
  congr 2
  ext x
  exact ⟨fun hx ↦ ⟨hx.2.1, hx.1, hx.2.2.2⟩,
    fun hx ↦ ⟨hx.2.1, hx.1, h.trans_lt hx.2.1, hx.2.2⟩⟩

end Passage

variable (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The data at the ends common to both parts of Theorem 1: a radius `s₀`, weights on the discs
and the comparison of the densities of a separated sequence. -/
private theorem exists_end_data (S : FiniteSurface X) {φ : X → ℝ} {μ : Measure X}
    (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ) :
    ∃ s₀ : ℝ, (∀ i, s₀ ∈ Ioo (S.inner i) 1) ∧
      ∃ (φ' : Fin S.numEnds → ℂ → ℝ) (μ' : Fin S.numEnds → Measure ℂ),
        (∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) ∧
        (∀ i, IsWeight 𝔻 (φ' i) (μ' i)) ∧ (∀ i, HasBoundedLaplacian 𝔻 (μ' i)) ∧
        ∀ Λ ⊆ S.carrier, IsUniformlySeparated S.carrier Λ →
          (∀ i, S.pts i s₀ Λ ⊆ 𝔻 ∧ IsUniformlySeparated 𝔻 (S.pts i s₀ Λ)) ∧
          (upperDensity S.carrier μ Λ < 1 ↔ ∀ i, upperDensity 𝔻 (μ' i) (S.pts i s₀ Λ) < 1) ∧
          (1 < lowerDensity S.carrier μ Λ ↔ ∀ i, 1 < lowerDensity 𝔻 (μ' i) (S.pts i s₀ Λ)) := by
  have hg := isGoodPair_of_compact hw hb
  obtain ⟨s₀, hs1, -, hs⟩ := exists_lt_one_forall_lt (fun i ↦ S.inner_lt_one i) zero_lt_one
  choose φ' μ' h' using exists_isAssociatedWeight S hg.hasFunction hw hb
  have hdisc : ∀ i, IsGoodPair (unitDisc (S.inner i) (S.inner_mem i)) (φ' i) (μ' i) := fun i ↦
    isGoodPair_unitDisc (S.inner_mem i) (h' i).toIsDiscWeight
  have hbd : ∀ i, HasBoundedLaplacian 𝔻 (μ' i) := fun i ↦ (hdisc i).bounded
  refine ⟨s₀, fun i ↦ ⟨hs i, hs1⟩, φ', μ', h', fun i ↦ (hdisc i).weight, hbd,
    fun Λ hΛ hsep ↦ ?_⟩
  -- from the radius `t` on the measures of the discs are those of the surface
  choose r hr hμ using fun i ↦ (h' i).measure_eq
  obtain ⟨t, ht1, hs₀t, hrt⟩ := exists_lt_one_forall_lt (fun i ↦ (hr i).2) hs1
  have he : ∀ i, (μ' i).restrict {ζ | t < ‖ζ‖} = (S.push i s₀ μ).restrict {ζ | t < ‖ζ‖} := by
    intro i
    have hsub : {ζ : ℂ | t < ‖ζ‖} ⊆ {ζ | r i < ‖ζ‖} := fun ζ hζ ↦ (hrt i).trans hζ
    rw [← Measure.restrict_restrict_of_subset hsub, hμ i]
    change (S.push i (r i) μ).restrict _ = _
    rw [push_restrict_of_le S μ i (hrt i).le, push_restrict_of_le S μ i hs₀t.le]
  refine ⟨fun i ↦ ?_, density_iff_disc S hg.isCompact_closure hg.hasFunction hb hΛ hsep hs hs1
    ht1 μ' hbd he⟩
  have hsub : S.pts i s₀ Λ ⊆ 𝔻 := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 hx.2.2.2
  obtain ⟨δ, hδ, h⟩ := (exists_card_le_and_separated S hg.isCompact_closure hg.hasFunction hΛ
    hsep).2 s₀ hs1 hs
  refine ⟨hsub, (uniformlySeparated_iff (unitDisc (S.inner i) (S.inner_mem i)) hsub).2
    ⟨δ, hδ, fun a ha b hb' hab ↦ ?_⟩⟩
  change _ ≤ hypEDist (ball (0 : ℂ) 1) a b
  rw [hypEDist_ball_zero_one (mem_ball_zero_iff.1 (hsub ha)) (mem_ball_zero_iff.1 (hsub hb'))]
  exact ENNReal.ofReal_le_ofReal (h i a ha b hb' hab)

/-- **Theorem 1 (A)**, with the factor `1 / π` in the density. -/
theorem theorem1A (S : FiniteSurface X) {φ : X → ℝ} {μ : Measure X} {Λ : Set X}
    (hΛ : Λ ⊆ S.carrier) (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ) :
    IsInterpolating S.carrier φ Λ ↔
      IsUniformlySeparated S.carrier Λ ∧ upperDensity S.carrier μ Λ < 1 := by
  have hg := isGoodPair_of_compact hw hb
  obtain ⟨s₀, hs, φ', μ', h', hw', hb', hΛ'⟩ := exists_end_data X S hw hb
  -- both sides need that `Λ` is uniformly separated
  have key : IsUniformlySeparated S.carrier Λ →
      (IsInterpolating S.carrier φ Λ ↔ upperDensity S.carrier μ Λ < 1) := fun hsep ↦ by
    obtain ⟨hpts, hup, -⟩ := hΛ' Λ hΛ hsep
    rw [interpolating_iff_disc hg hΛ hsep (fun _ ↦ s₀) hs φ' μ' h', hup]
    refine forall_congr' fun i ↦ ?_
    change IsInterpolating 𝔻 (φ' i) (S.pts i s₀ Λ) ↔ _
    rw [disc_interpolating_iff (hpts i).1 (hw' i) (hb' i), and_iff_right (hpts i).2]
  constructor
  · intro h
    have hsep := IsInterpolating.isUniformlySeparated S hg.isCompact_closure hg.hasFunction hw hb
      hΛ h
    exact ⟨hsep, (key hsep).1 h⟩
  · rintro ⟨hsep, h⟩
    exact (key hsep).2 h

/-- **Theorem 1 (B)**, with the factor `1 / π` in the density. -/
theorem theorem1B (S : FiniteSurface X) {φ : X → ℝ} {μ : Measure X} {E : Set X}
    (hE : E ⊆ S.carrier) (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ) :
    IsSampling S.carrier φ E ↔
      ∃ Λ ⊆ E, IsUniformlySeparated S.carrier Λ ∧ 1 < lowerDensity S.carrier μ Λ := by
  have hg := isGoodPair_of_compact hw hb
  obtain ⟨s₀, hs, φ', μ', h', hw', hb', hΛ'⟩ := exists_end_data X S hw hb
  have h9 : ∀ Λ ⊆ S.carrier, IsUniformlySeparated S.carrier Λ →
      (IsSampling S.carrier φ Λ ↔ ∀ i, IsSampling 𝔻 (φ' i) (S.pts i s₀ Λ)) := fun Λ hΛ hsep ↦
    theorem9 hg hΛ hsep (fun _ ↦ s₀) hs φ' μ' h'
  constructor
  · intro h
    obtain ⟨Λ, hΛE, hsep, hsamp⟩ := IsSampling.exists_separated S hg.isCompact_closure
      hg.hasFunction hw hb hE h
    have hΛ := hΛE.trans hE
    obtain ⟨hpts, -, hlow⟩ := hΛ' Λ hΛ hsep
    refine ⟨Λ, hΛE, hsep, hlow.2 fun i ↦ ?_⟩
    obtain ⟨Λ₁, hΛ₁, -, hD⟩ := (disc_sampling_iff (hpts i).1 (hw' i) (hb' i)).1
      ((h9 Λ hΛ hsep).1 hsamp i)
    exact hD.trans_le (lowerDensity_mono_points hΛ₁)
  · rintro ⟨Λ, hΛE, hsep, hD⟩
    have hΛ := hΛE.trans hE
    obtain ⟨hpts, -, hlow⟩ := hΛ' Λ hΛ hsep
    obtain ⟨K, hK⟩ := (h9 Λ hΛ hsep).2 fun i ↦
      (disc_sampling_iff (hpts i).1 (hw' i) (hb' i)).2
        ⟨_, subset_rfl, (hpts i).2, hlow.1 hD i⟩
    refine ⟨K, fun f hf ↦ (hK f hf).trans ?_⟩
    gcongr
    exact biSup_mono fun z hz ↦ hΛE hz

end FRS
