/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar

/-!
# The Green function of an open set (blueprint M05)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Green
open Laplacian
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]

/-- Open sets on which the Green function is finite. -/
theorem bddAbove_perronFamily {V : Set X} (hV : IsOpen V) (hne : V ≠ univ) (hH : HasFunction V)
    {z w : X} (hz : z ∈ V) (hw : w ≠ z) :
    BddAbove (range fun v : perronFamily V z ↦ v.val w) := sorry
theorem isHarmonicOn_green {V : Set X} (hV : IsOpen V) (hne : V ≠ univ) (hH : HasFunction V)
    {z : X} (hz : z ∈ V) : IsHarmonicOn (green V z) (V \ {z}) := sorry
theorem green_nonneg {V : Set X} (hV : IsOpen V) (hne : V ≠ univ) (hH : HasFunction V)
    {z : X} (hz : z ∈ V) (w : X) : 0 ≤ green V z w := sorry
omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
theorem green_self {V : Set X} {z : X} (hz : z ∈ V) : green V z z = 0 := by
  refine Real.iSup_of_not_bddAbove fun ⟨C, hC⟩ ↦ ?_
  classical
  let v : X → ℝ := fun x ↦ if x = z then |C| + 1 else 0
  have hv0 : ∀ x, 0 ≤ v x := fun x ↦ by simp only [v]; split_ifs <;> positivity
  have hvz : ∀ x, x ≠ z → v x = 0 := fun x hx ↦ by simp [v, hx]
  have hv : v ∈ perronFamily V z := by
    refine ⟨⟨continuousOn_const.congr fun x hx ↦ hvz x hx.2, fun x hx ↦ .of_forall fun r ↦ ?_⟩,
      ⟨{z}, singleton_subset_iff.2 hz, isCompact_singleton, hvz⟩, 0, ?_⟩
    · rw [hvz x hx.2]
      exact Real.circleAverage_nonneg_of_nonneg fun y _ ↦ hv0 _
    · have h1 : ContinuousAt (fun x ↦ ‖chartAt ℂ z x - chartAt ℂ z z‖) z :=
        (((chartAt ℂ z).continuousAt (mem_chart_source ℂ z)).sub continuousAt_const).norm
      have h2 : ∀ᶠ x in 𝓝 z, ‖chartAt ℂ z x - chartAt ℂ z z‖ < 1 :=
        h1.eventually_lt continuousAt_const (by simp)
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxz
      rw [hvz x hxz, zero_add]
      exact Real.log_nonpos (norm_nonneg _) (le_of_lt hx)
  have := hC ⟨⟨v, hv⟩, rfl⟩
  simp only [v, ite_true] at this
  linarith [le_abs_self C]
theorem green_eq_zero {V : Set X} {z w : X} (hw : w ∉ V) : green V z w = 0 := sorry
theorem green_pos {V : Set X} (hV : IsOpen V) (hc : IsPreconnected V) (hne : V ≠ univ)
    (hH : HasFunction V) {z w : X} (hz : z ∈ V) (hw : w ∈ V) (hwz : w ≠ z) :
    0 < green V z w := sorry
/-- `g` is the smallest positive superharmonic function with a pole at `z`. -/
theorem green_le_of {V : Set X} (hV : IsOpen V) (hne : V ≠ univ) {z : X} (hz : z ∈ V)
    {Φ : X → ℝ} (hΦ : IsHarmonicOn Φ (V \ {z})) (h0 : ∀ x ∈ V \ {z}, 0 ≤ Φ x)
    {c : ℝ} (hc : ∀ᶠ x in 𝓝[≠] z, c ≤ Φ x + Real.log ‖chartAt ℂ z x - chartAt ℂ z z‖) :
    ∀ x ∈ V \ {z}, green V z x ≤ Φ x := sorry
theorem exists_harmonic_green_add_log {V : Set X} (hV : IsOpen V) (hne : V ≠ univ)
    (hH : HasFunction V) {z : X} (hz : z ∈ V) {k : X → ℂ} (hk : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k V)
    (hkz : k z = 0) (hk' : deriv (k ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0)
    (hk0 : ∀ w ∈ V, w ≠ z → k w ≠ 0) :
    ∃ u, IsHarmonicOn u V ∧ ∀ w ∈ V, w ≠ z → u w = green V z w + Real.log ‖k w‖ := sorry
/-- Hyperbolic discs of the unit disc, in a collar or in any chart. -/
theorem green_chart_disc {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {a : ℂ} {T : ℝ}
    (ha : ‖a‖ < 1) (hT : T ∈ Ioc (0 : ℝ) 1)
    (hsub : {ζ : ℂ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T} ⊆ e.target)
    (hne : e.symm '' {ζ : ℂ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T} ≠ univ)
    {ζ : ℂ} (hζ : ‖ζ‖ < 1)
    (hζT : pseudoHyperbolicExpr ζ a < T) (hζa : ζ ≠ a) :
    green (e.symm '' {ζ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T}) (e.symm a) (e.symm ζ)
      = Real.log (T / pseudoHyperbolicExpr ζ a) := sorry
theorem green_mono {V V' : Set X} (hV : IsOpen V) (hV' : IsOpen V') (hne : V' ≠ univ)
    (hH : HasFunction V') (h : V ⊆ V') {z : X} (hz : z ∈ V) (w : X) :
    green V z w ≤ green V' z w := sorry
theorem green_le_circleAverage {V : Set X} (hV : IsOpen V) (hne : V ≠ univ)
    (hH : HasFunction (closure V)) {z : X} (hz : z ∈ V) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) {c : ℂ} {r : ℝ} (hr : 0 < r) (hb : closedBall c r ⊆ e.target)
    (hz' : z ∉ e.symm '' closedBall c r) :
    green V z (e.symm c) ≤ Real.circleAverage (green V z ∘ e.symm) c r := sorry

open Classical in
theorem green_weak {V : Set X} (hV : IsOpen V) (hne : V ≠ univ) (hH : HasFunction (closure V))
    {z : X} (hz : z ∈ V) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {E : ℂ → ℝ}
    (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hcs : HasCompactSupport E) (hs : tsupport E ⊆ e.target)
    (h0 : ∀ ζ, 0 ≤ E ζ) :
    -∫ ζ, green V z (e.symm ζ) * Δ E ζ
      ≤ 2 * Real.pi * (if z ∈ e.source then E (e z) else 0) := sorry

open Classical in
theorem green_weak_eq {V : Set X} (hV : IsOpen V) (hne : V ≠ univ) (hH : HasFunction (closure V))
    {z : X} (hz : z ∈ V) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {E : ℂ → ℝ}
    (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hcs : HasCompactSupport E)
    (hs : tsupport E ⊆ e.target ∩ e.symm ⁻¹' V) :
    -∫ ζ, green V z (e.symm ζ) * Δ E ζ
      = 2 * Real.pi * (if z ∈ e.source then E (e z) else 0) := sorry

variable (S : FiniteSurface X) (hc : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))
include hc hH

theorem FiniteSurface.exists_green_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ V ⊆ S.carrier, IsOpen V → ∀ z ∈ V, ∀ w,
      ENNReal.ofReal ε ≤ hypEDist S.carrier z w → green V z w ≤ C := sorry
theorem FiniteSurface.green_hypDisc_collar (i : Fin S.numEnds) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) :
    ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t, ∀ r ∈ Ioc (0 : ℝ) R,
      ∀ y ∈ S.funnel i (S.inner i), y ≠ x →
      (0 : ℝ) ⊔ Real.log (Real.tanh (r / (2 * (1 + ε)))
          / pseudoHyperbolicExpr (S.collar i y) (S.collar i x)) ≤ green (hypDisc S.carrier x r) x y ∧
        green (hypDisc S.carrier x r) x y ≤ (0 : ℝ) ⊔ Real.log (Real.tanh ((1 + ε) * r / 2)
          / pseudoHyperbolicExpr (S.collar i y) (S.collar i x)) := sorry

theorem FiniteSurface.exists_green_le_log :
    ∃ C ≥ (0 : ℝ), ∀ V ⊆ S.carrier, IsOpen V → ∀ z ∈ V, ∀ w ∈ S.carrier, w ≠ z →
      green V z w ≤ max 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹) + C := sorry

theorem FiniteSurface.exists_le_green {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier) :
    ∃ r₁ κ : ℝ, 0 < κ ∧ ∀ r ≥ r₁, ∀ z ∈ K, ∀ w ∈ K, w ≠ z →
      κ ≤ green (hypDisc S.carrier z r) z w := sorry

variable [MeasurableSpace X] [BorelSpace X] {A : Measure X}

theorem FiniteSurface.exists_integral_green_le (hA : IsHypArea S.carrier A) :
    (∀ K ⊆ S.carrier, IsCompact K → ∃ C : NNReal, ∀ z ∈ S.carrier,
      ∫⁻ w in K, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C) ∧
    ∀ a : ℝ, ∃ C : NNReal, ∀ z ∈ S.carrier,
      ∫⁻ w in hypDisc S.carrier z a, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C := sorry

end Green

end FRS
