/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Metric

/-!
# The first Cousin problem with bounds (blueprint M02)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

theorem exists_bounded_cousin {S : Set X} (hS : IsOpen S) (hc : IsCompact (closure S))
    (hH : HasFunction (closure S)) (hd : HasCompactDbar S) {ι : Type}
    [Finite ι] {U : ι → Set X} (hU : ∀ a, IsOpen (U a)) (hcov : closure S ⊆ ⋃ a, U a)
    (hfr : ∀ a b, a ≠ b → U a ∩ U b ∩ frontier S = ∅) :
    ∃ C : ℝ, ∀ c : ι → ι → X → ℂ,
      (∀ a b, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c a b) (U a ∩ U b ∩ S)) →
      (∀ a b, ∀ x ∈ U a ∩ U b ∩ S, ‖c a b x‖ ≤ 1) →
      (∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d ∩ S, c a b x + c b d x = c a d x) →
      ∃ G : ι → X → ℂ, (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G a) (U a ∩ S)) ∧
        (∀ a, ∀ x ∈ U a ∩ S, ‖G a x‖ ≤ C) ∧
        ∀ a b, ∀ x ∈ U a ∩ U b ∩ S, G a x - G b x = c a b x := sorry

end FRS
