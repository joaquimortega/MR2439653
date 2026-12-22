/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Forms

/-!
# Lemma 3: bounded solutions of `∂̄u = ω` for data with compact support (blueprint M02)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Lemma3
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

section Compact
variable [CompactSpace X] [ConnectedSpace X]

theorem hasFunction_of_closure_ne_univ {S : Set X} (h : closure S ≠ univ) :
    HasFunction (closure S) := sorry

theorem exists_dbar_operator {S K : Set X} (hS : IsOpen S) (hne : closure S ≠ univ)
    (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ (m : ℕ) (T : Form01 X → X → ℂ),
      (∀ ω η, ω.IsAdm K → η.IsAdm K → T (ω + η) = T ω + T η) ∧
      (∀ (c : ℂ) ω, ω.IsAdm K → T (c • ω) = c • T ω) ∧
      ∀ ω, ω.IsAdm K → ContinuousOn (T ω) S ∧ IsWeakSol S (T ω) ω ∧
        (ω.IsSmoothOn univ → IsSmoothOn S (T ω) ∧ IsDbarSol S (T ω) ω) ∧
        ∀ x, ENNReal.ofReal ‖T ω x‖ ≤ 12 * m * ⨆ y ∈ K, ω.length S y := sorry

theorem hasCompactDbar {S : Set X} (hS : IsOpen S) (hne : closure S ≠ univ) :
    HasCompactDbar S := sorry
end Compact

end Lemma3

end FRS
