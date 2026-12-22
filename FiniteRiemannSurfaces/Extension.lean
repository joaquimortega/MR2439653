/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar

/-!
# Weights on the discs attached to the ends: Definition 8 (blueprint M08)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

structure IsDiscWeight (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  weight : IsSubharmonicWeight (ball 0 1) φ μ
  bounds : ∃ a b : ℝ, 0 < a ∧ ENNReal.ofReal a • hyperbolicArea ≤ μ ∧
    μ ≤ ENNReal.ofReal b • hyperbolicArea

/-- Definition 8. -/
structure IsAssociatedWeight (S : FiniteSurface X) (i : Fin S.numEnds) (φ : X → ℝ) (μ : Measure X)
    (φ' : ℂ → ℝ) (μ' : Measure ℂ) : Prop extends IsDiscWeight φ' μ' where
  abs_sub_le : ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ, ∀ x ∈ S.funnel i t, |φ' (S.collar i x) - φ x| ≤ C
  measure_eq : ∃ s ∈ Ioo (S.inner i) 1,
    μ'.restrict {ζ | s < ‖ζ‖} = (μ.restrict (S.funnel i s)).map (S.collar i)

theorem exists_isAssociatedWeight [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    (S : FiniteSurface X) (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {φ : X → ℝ} {μ : Measure X}
    (h : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ) (i : Fin S.numEnds) :
    ∃ φ' μ', IsAssociatedWeight S i φ μ φ' μ' := sorry

theorem IsWeight.of_mem_maximalAtlas [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X]
    {S : Set X} (hS : IsOpen S) {φ : X → ℝ} {μ : Measure X} (h : IsWeight S φ μ)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) :
    IsSubharmonicWeight (e.target ∩ e.symm ⁻¹' S) (φ ∘ e.symm) ((μ.restrict e.source).map e) :=
  sorry

/-- The unit disc as a finite surface, inside `ℂ`. -/
noncomputable def unitDisc (ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) : FiniteSurface ℂ where
  carrier := ball 0 1
  isOpen_carrier := isOpen_ball
  isConnected_carrier := sorry
  numEnds := 1
  numEnds_pos := one_pos
  inner := fun _ ↦ ρ
  inner_mem := fun _ ↦ hρ
  collar := fun _ ↦ OpenPartialHomeomorph.ofSet {ζ | ρ < ‖ζ‖ ∧ ‖ζ‖ < ρ⁻¹} sorry
  collar_mem := sorry
  collar_target := sorry
  mem_carrier_iff := sorry
  frontier_eq := sorry
  disjoint_collar := sorry

/-- M08, E6₀: a weight that is given only on `{r₀ < |ζ| < 1}`. -/
theorem exists_discWeight_of_annulus {r₀ r₃ a b : ℝ} (h₀ : 0 < r₀) (h₃ : r₀ < r₃) (h₁ : r₃ < 1)
    (ha : 0 < a) {f : ℂ → ℝ} {ν : Measure ℂ}
    (hf : IsSubharmonicWeight {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} f ν)
    (hl : ENNReal.ofReal a • hyperbolicArea.restrict {ζ | r₀ < ‖ζ‖} ≤ ν)
    (hu : ν ≤ ENNReal.ofReal b • hyperbolicArea) :
    ∃ φ' μ', IsDiscWeight φ' μ' ∧ μ'.restrict {ζ | r₃ < ‖ζ‖} = ν.restrict {ζ | r₃ < ‖ζ‖} ∧
      ∀ t, r₀ < t → ∃ C : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 → |φ' ζ - f ζ| ≤ C := sorry

/-- M08, E9: subtraction of a multiple of the hyperbolic area. -/
theorem IsSubharmonicWeight_sub_area {Ω : Set ℂ} (hΩ : IsOpen Ω) (hD : Ω ⊆ ball 0 1) {a b s : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s) {f : ℂ → ℝ} {ν : Measure ℂ} (hf : IsSubharmonicWeight Ω f ν)
    (hl : ENNReal.ofReal (a + s) • hyperbolicArea.restrict Ω ≤ ν)
    (hu : ν ≤ ENNReal.ofReal b • hyperbolicArea) :
    ∃ ν', IsSubharmonicWeight Ω (fun ζ ↦ f ζ + s / 4 * Real.log (1 - ‖ζ‖ ^ 2)) ν' ∧
      ν' + ENNReal.ofReal s • hyperbolicArea.restrict Ω = ν ∧
      ENNReal.ofReal a • hyperbolicArea.restrict Ω ≤ ν' ∧ ν' ≤ ENNReal.ofReal b • hyperbolicArea :=
  sorry

/-- M08, E10: the disc weights of Section 4, for the exponent `p`. -/
theorem exists_disc_weight_Lp [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    (S : FiniteSurface X) (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {A ν : Measure X} (hA : IsHypArea S.carrier A)
    {φ : X → ℝ} (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν)
    (h₂ : ν ≤ M • A) {p : ℝ≥0} (hp : 1 ≤ p) (i : Fin S.numEnds) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (S.inner i) 1) :
    ∃ (Φ : ℂ → ℝ) (m : Measure ℂ), IsDiscWeight Φ m ∧
      (∃ C : ℝ, ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 →
        |Φ ζ - (φ ((S.collar i).symm ζ) + Real.log (1 - ‖ζ‖ ^ 2)) / p| ≤ C) ∧
      ∃ s₁ < (1 : ℝ), (p • m + areaDisc).restrict {ζ | s₁ < ‖ζ‖} =
        (((A + ν).restrict (S.funnel i s₀)).map (S.collar i)).restrict {ζ | s₁ < ‖ζ‖} := sorry

end FRS
