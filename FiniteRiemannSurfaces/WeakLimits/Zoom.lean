/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Defs
public import FiniteRiemannSurfaces.CutOff

/-!
# Zooms: the tools for weak limits (blueprint M12, C3)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- The restriction of a chart to the points that it sends into the disc of radius `ρ`. -/
noncomputable def zoomRestr (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) : OpenPartialHomeomorph X ℂ :=
  e.trans (OpenPartialHomeomorph.ofSet (ball 0 ρ) isOpen_ball)

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The restricted chart has the same values. -/
@[simp] theorem zoomRestr_apply (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) (x : X) :
    zoomRestr e ρ x = e x := rfl

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The restricted chart has the same inverse. -/
@[simp] theorem zoomRestr_symm_apply (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) (w : ℂ) :
    (zoomRestr e ρ).symm w = e.symm w := rfl

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The source of the restricted chart. -/
theorem zoomRestr_source (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) :
    (zoomRestr e ρ).source = e.source ∩ e ⁻¹' ball 0 ρ := rfl

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The target of the restriction of a chart onto a disc to a smaller disc. -/
theorem zoomRestr_target {e : OpenPartialHomeomorph X ℂ} {r ρ : ℝ} (h : e.target = ball 0 r)
    (hρ : ρ ≤ r) : (zoomRestr e ρ).target = ball 0 ρ := by
  simp [zoomRestr, h, ball_subset_ball hρ]

/-! ### Subsequences -/

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- A subsequence of an escaping sequence escapes. -/
theorem Escapes.comp {V : Set X} {z : ℕ → X} (hz : Escapes V z) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) : Escapes V (z ∘ ψ) := sorry

omit [MeasurableSpace X] in
/-- A subsequence of a zoom is a zoom. -/
theorem IsZoom.comp {V : Set X} {z : ℕ → X} {r : ℕ → ℝ} {e : ℕ → OpenPartialHomeomorph X ℂ}
    (he : IsZoom V z r e) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    IsZoom V (z ∘ ψ) (r ∘ ψ) (e ∘ ψ) := sorry

/-- A subsequence of a vaguely convergent sequence has the same limit. -/
theorem VagueDisc.comp {ν : ℕ → Measure ℂ} {ν' : Measure ℂ} (h : VagueDisc ν ν') {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) : VagueDisc (fun n ↦ ν (ψ n)) ν' := sorry

/-! ### Shrinking: the limits do not change -/

/-- Restricting the measures to discs of radius `→ 1` does not change vague limits. -/
theorem vagueDisc_restrict_ball_iff {ν : ℕ → Measure ℂ} {ν' : Measure ℂ} {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 1)) :
    VagueDisc (fun n ↦ (ν n).restrict (ball 0 (ρ n))) ν' ↔ VagueDisc ν ν' := sorry

omit [ChartedSpace ℂ X] in
/-- The measure transported by a restricted chart. -/
theorem map_zoomRestr [BorelSpace X] (μ : Measure X) (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) :
    (μ.restrict (zoomRestr e ρ).source).map (zoomRestr e ρ)
      = ((μ.restrict e.source).map e).restrict (ball 0 ρ) := sorry

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The points seen by a restricted chart. -/
theorem image_zoomRestr (Λ : Set X) (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) :
    zoomRestr e ρ '' (Λ ∩ (zoomRestr e ρ).source) = e '' (Λ ∩ e.source) ∩ ball 0 ρ := sorry

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The counting measure of the points seen by a restricted chart. -/
theorem count_zoomRestr (Λ : Set X) (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) :
    Measure.count.restrict (zoomRestr e ρ '' (Λ ∩ (zoomRestr e ρ).source))
      = (Measure.count.restrict (e '' (Λ ∩ e.source))).restrict (ball 0 ρ) := sorry

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {S : FiniteSurface X} {φ : X → ℝ} {μ : Measure X}
  {Λ : Set X} {z : ℕ → X} {r : ℕ → ℝ} {e : ℕ → OpenPartialHomeomorph X ℂ}

/-! ### C3 (b): escaping sequences go to the ends -/

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- An escaping sequence is eventually in the union of the funnels. -/
theorem FiniteSurface.eventually_mem_funnel (hz : Escapes S.carrier z) {t : Fin S.numEnds → ℝ}
    (ht : ∀ i, t i < 1) : ∀ᶠ n in atTop, ∃ i, z n ∈ S.funnel i (t i) := sorry

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- An escaping sequence has a subsequence in one funnel. -/
theorem FiniteSurface.exists_subseq_mem_funnel (hz : Escapes S.carrier z)
    {t : Fin S.numEnds → ℝ} (ht : ∀ i, t i < 1) :
    ∃ i, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, z (ψ n) ∈ S.funnel i (t i) := sorry

/-! ### C3 (a): existence of zooms -/

omit [MeasurableSpace X] in
/-- **Existence of zooms** at an escaping sequence of one funnel, with sources in the funnel. -/
theorem exists_isZoom (hH : HasFunction (closure S.carrier)) (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) (hz : ∀ n, z n ∈ S.funnel i t)
    (hesc : Escapes S.carrier z) :
    ∃ (r : ℕ → ℝ) (e : ℕ → OpenPartialHomeomorph X ℂ),
      IsZoom S.carrier z r e ∧ ∀ n, (e n).source ⊆ S.funnel i t := sorry

/-! ### C3 (c): compact control -/

omit [MeasurableSpace X] in
/-- A hyperbolic disc of fixed radius around `z n` is seen by the zoom in a fixed compact disc. -/
theorem IsZoom.exists_hypDisc_subset_image (hH : HasFunction (closure S.carrier))
    (he : IsZoom S.carrier z r e) (hz : Escapes S.carrier z) (R : ℝ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, ball 0 s ⊆ (e n).target ∧
      hypDisc S.carrier (z n) R ⊆ (e n).symm '' ball 0 s := sorry

omit [MeasurableSpace X] [T2Space X] in
/-- A fixed compact disc of the coordinate lies in a hyperbolic disc of fixed radius. -/
theorem IsZoom.exists_image_subset_hypDisc {V : Set X} (he : IsZoom V z r e) {s : ℝ}
    (hs : s < 1) : ∃ R : ℝ, ∀ᶠ n in atTop, ball 0 s ⊆ (e n).target ∧
      (e n).symm '' ball 0 s ⊆ hypDisc V (z n) R := sorry

/-! ### C3 (d): shrinking -/

omit [MeasurableSpace X] in
/-- **Shrinking** the discs of a zoom gives a zoom. -/
theorem IsZoom.restrict (hH : HasFunction (closure S.carrier)) (he : IsZoom S.carrier z r e)
    (hz : Escapes S.carrier z) {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ∈ Ioc (0 : ℝ) (r n))
    (hρ1 : Tendsto ρ atTop (𝓝 1)) :
    IsZoom S.carrier z ρ (fun n ↦ zoomRestr (e n) (ρ n)) := sorry

/-! ### C3 (e): densities -/

omit [MeasurableSpace X] [T2Space X] in
/-- In a chart onto the disc of radius `ρ` the density of `V` is at most that of the disc. -/
theorem hypDensity_symm_le {V : Set X} {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hsub : e.source ⊆ V) {ρ : ℝ}
    (htar : e.target = ball 0 ρ) {w : ℂ} (hw : ‖w‖ < ρ) :
    hypDensity V e (e.symm w) ≤ ENNReal.ofReal (2 * ρ / (ρ ^ 2 - ‖w‖ ^ 2)) := sorry

omit [MeasurableSpace X] in
/-- In the zoom the density of the surface is eventually at least half that of the unit disc. -/
theorem IsZoom.eventually_le_hypDensity (hH : HasFunction (closure S.carrier))
    (he : IsZoom S.carrier z r e) (hz : Escapes S.carrier z) {s : ℝ} (hs : s < 1) :
    ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) s,
      w ∈ (e n).target ∧
        ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2)) ≤ hypDensity S.carrier (e n) ((e n).symm w) := sorry

/-! ### C3 (f): measures -/

/-- The transported measure is the Laplacian of the weight read in the chart. -/
theorem isSubharmonicWeight_chart [BorelSpace X] (h : IsGoodPair S φ μ)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hsub : e.source ⊆ S.carrier) {ρ : ℝ} (htar : e.target = ball 0 ρ) :
    IsSubharmonicWeight (ball 0 ρ) (φ ∘ e.symm) ((μ.restrict e.source).map e) := sorry

/-- **Upper bound of the measures**, uniform for all charts onto discs of radius in `(1/2, 1]`,
on the disc of radius `2ρ - 1`. -/
theorem exists_chart_measure_le [BorelSpace X] (h : IsGoodPair S φ μ) :
    ∃ b > (0 : ℝ), ∀ e : OpenPartialHomeomorph X ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X →
      e.source ⊆ S.carrier → ∀ ρ ∈ Ioc (1 / 2 : ℝ) 1, e.target = ball 0 ρ →
      ((μ.restrict e.source).map e).restrict (ball 0 (2 * ρ - 1))
        ≤ ENNReal.ofReal b • hyperbolicArea := sorry

/-- **Lower bound of the measures** of a zoom on compact discs. -/
theorem IsZoom.exists_le_measure [BorelSpace X] (h : IsGoodPair S φ μ)
    (he : IsZoom S.carrier z r e) (hz : Escapes S.carrier z) :
    ∃ a > (0 : ℝ), ∀ s < (1 : ℝ), ∀ᶠ n in atTop,
      (ENNReal.ofReal a • hyperbolicArea).restrict (ball 0 s)
        ≤ ((μ.restrict (e n).source).map (e n)).restrict (ball 0 s) := sorry

/-! ### C3 (g): points -/

omit [MeasurableSpace X] in
/-- A compact disc strictly inside the target of a chart contains finitely many points of a
uniformly separated set. -/
theorem finite_image_chart (hH : HasFunction (closure S.carrier))
    (hs : IsUniformlySeparated S.carrier Λ) {e : OpenPartialHomeomorph X ℂ}
    (hsub : e.source ⊆ S.carrier) {ρ s : ℝ} (htar : e.target = ball 0 ρ) (hsρ : s < ρ) :
    (e '' (Λ ∩ e.source) ∩ closedBall 0 s).Finite := sorry

omit [MeasurableSpace X] [T2Space X] in
/-- The points of a uniformly separated set stay separated in the coordinates of a zoom. -/
theorem IsZoom.eventually_pairwise_le_dist (hs : IsUniformlySeparated S.carrier Λ)
    (he : IsZoom S.carrier z r e) {s : ℝ} (hs1 : s < 1) :
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      (e n '' (Λ ∩ (e n).source) ∩ closedBall 0 s).Pairwise fun a b ↦ δ ≤ dist a b := sorry

omit [MeasurableSpace X] in
/-- The source of a chart restricted to a smaller disc has compact closure in the surface. -/
theorem isCompact_closure_zoomRestr_source {V : Set X} {e : OpenPartialHomeomorph X ℂ}
    (hsub : e.source ⊆ V) {ρ s : ℝ} (htar : e.target = ball 0 ρ) (hsρ : s < ρ) :
    IsCompact (closure (zoomRestr e s).source) ∧ closure (zoomRestr e s).source ⊆ V := sorry

end FRS
