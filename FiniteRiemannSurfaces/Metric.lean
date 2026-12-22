/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Forms
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

/-!
# The Kobayashi distance and density of an open set (blueprint M03)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Metric
variable [IsManifold 𝓘(ℂ) 1 X] {V W : Set X} {p q z w : X}

theorem hypEDist_comm : hypEDist V p q = hypEDist V q p := sorry
theorem hypEDist_self (p : X) : hypEDist V p p = 0 := sorry
theorem hypEDist_triangle (p q w : X) : hypEDist V p w ≤ hypEDist V p q + hypEDist V q w := sorry
theorem hypEDist_ball_zero_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    hypEDist (ball (0 : ℂ) 1) a b = ENNReal.ofReal (2 * hyperbolicDist a b) := sorry
theorem hypDensity_ball_zero_one {ζ : ℂ} (h : ‖ζ‖ < 1) :
    hypDensity (ball (0 : ℂ) 1) (OpenPartialHomeomorph.refl ℂ) ζ
      = ENNReal.ofReal (2 / (1 - ‖ζ‖ ^ 2)) := sorry
theorem hypDensity_change {e e' : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X)
    (he' : e' ∈ charts X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    hypDensity V e x = hypDensity V e' x * ENNReal.ofReal ‖deriv (e' ∘ e.symm) (e x)‖ := sorry
theorem isOpen_hypDensity_lt (hV : IsOpen V) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X)
    (c : ℝ≥0∞) : IsOpen {x ∈ e.source | hypDensity V e x < c} := sorry
theorem measurable_hypDensity (hV : IsOpen V) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) :
    Measurable (e.target.indicator fun ζ ↦ hypDensity V e (e.symm ζ)) := sorry
theorem exists_mapsTo_of_isDisc [T2Space X]
    (hH : HasFunction (closure V)) (hp : p ∈ closure V) {N : Set X} (hN : N ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, ∃ σ ∈ Ioo (0 : ℝ) 1, ∀ f, IsDisc V f → f 0 ∈ U → MapsTo f (ball 0 σ) N := sorry
theorem hypEDist_ne_top (hV : IsOpen V) (hc : IsPreconnected V) (hp : p ∈ V) (hq : q ∈ V) :
    hypEDist V p q ≠ ∞ := sorry
theorem hypEDist_map_le {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {V' : Set Y} {F : X → Y}
    (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V) (hV : IsOpen V) (hm : MapsTo F V V') :
    hypEDist V' (F p) (F q) ≤ hypEDist V p q := sorry
/-- Local comparison with a chart, locally uniform. -/
theorem exists_local_comparison [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V))
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) (hp : p ∈ V) (hpe : p ∈ e.source) :
    ∃ U ∈ 𝓝 p, U ⊆ V ∩ e.source ∧ ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ),
      (∀ x ∈ U, ENNReal.ofReal a ≤ hypDensity V e x ∧ hypDensity V e x ≤ ENNReal.ofReal A) ∧
      (∀ x ∈ U, ∀ y ∈ U, hypEDist V x y ≤ ENNReal.ofReal (A * ‖e x - e y‖)) ∧
      ∀ x ∈ U, ∀ y, hypEDist V x y < ENNReal.ofReal δ →
        y ∈ V ∩ e.source ∧ ENNReal.ofReal (a * ‖e x - e y‖) ≤ hypEDist V x y := sorry
theorem continuousOn_hypEDist [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) (p : X) :
    ContinuousOn (hypEDist V p) V := sorry
theorem isOpen_hypDisc [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) (z : X) (r : ℝ) :
    IsOpen (hypDisc V z r) := sorry
theorem exists_almost_geodesic (hp : p ∈ V) {c : ℝ} (h : hypEDist V p q < ENNReal.ofReal c) :
    ∃ L ∈ Ico (0 : ℝ) c, ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 L) ∧ MapsTo γ (Icc 0 L) V ∧ γ 0 = p ∧
      γ L = q ∧ ∀ s ∈ Icc 0 L, ∀ s' ∈ Icc 0 L,
        hypEDist V (γ s) (γ s') ≤ ENNReal.ofReal |s - s'| := sorry
theorem exists_almost_geodesic_Icc (hp : p ∈ V) (h : hypEDist V p q ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) V ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = 0 → t n = 1 →
        ∑ k ∈ Finset.range n, hypEDist V (γ (t k)) (γ (t (k + 1)))
          ≤ hypEDist V p q + ENNReal.ofReal ε := sorry
theorem isPreconnected_hypDisc (hz : z ∈ V) (r : ℝ) : IsPreconnected (hypDisc V z r) := sorry
theorem continuousOn_hypEDist_prod [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) :
    ContinuousOn (fun x : X × X ↦ hypEDist V x.1 x.2) (V ×ˢ V) := sorry
/-- Bounds of the density, uniform on a compact set. -/
theorem exists_hypDensity_bounds [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V))
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {L : Set X} (hL : IsCompact L)
    (hLV : L ⊆ V ∩ e.source) : ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∀ x ∈ L,
      ENNReal.ofReal a ≤ hypDensity V e x ∧ hypDensity V e x ≤ ENNReal.ofReal A := sorry
/-- Comparison of the distance with a chart, uniform on a compact set. -/
theorem exists_uniform_comparison [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V))
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {L : Set X} (hL : IsCompact L)
    (hLV : L ⊆ V ∩ e.source) : ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ L,
      (∀ y ∈ e.source, ‖e x - e y‖ < δ →
        y ∈ V ∧ hypEDist V x y ≤ ENNReal.ofReal (A * ‖e x - e y‖)) ∧
      ∀ y, hypEDist V x y < ENNReal.ofReal δ →
        y ∈ V ∩ e.source ∧ ENNReal.ofReal (a * ‖e x - e y‖) ≤ hypEDist V x y := sorry
/-- A smooth form has bounded length on compact sets. -/
theorem Form01.IsSmoothOn.exists_length_le [T2Space X] (hV : IsOpen V)
    (hH : HasFunction (closure V)) {ω : Form01 X} (h : ω.IsSmoothOn V) {K : Set X}
    (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ω.length V x ≤ ENNReal.ofReal M := sorry
theorem Form01.IsSmoothOn.measurable_length [MeasurableSpace X] [BorelSpace X] (hV : IsOpen V)
    (hc : IsCompact (closure V)) {ω : Form01 X} (h : ω.IsSmoothOn V) :
    Measurable (V.indicator (ω.length V)) := sorry
theorem hypEDist_eq_of_inverse {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {V' : Set Y}
    {F : X → Y} {G : Y → X} (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V)
    (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G V') (hV : IsOpen V) (hV' : IsOpen V')
    (hm : MapsTo F V V') (hm' : MapsTo G V' V) (hGF : LeftInvOn G F V) (hFG : LeftInvOn F G V')
    (hp : p ∈ V) (hq : q ∈ V) (r : ℝ) :
    hypEDist V' (F p) (F q) = hypEDist V p q ∧ F '' hypDisc V p r = hypDisc V' (F p) r := sorry
end Metric

end FRS
