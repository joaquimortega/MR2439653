/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Theorem13.Sufficiency
public import FiniteRiemannSurfaces.WeakLimits.Theorem13.Necessity

/-!
# Theorem 13: sampling sets and weak limits (blueprint M12, D)

A uniformly separated sequence is sampling for `A_φ(S)` if and only if it is a uniqueness set for
`A_φ(S)` and every weak limit is a uniqueness set for its space on the disc.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-- **Theorem 13.** -/
theorem theorem13 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) :
    IsSampling S.carrier φ Λ ↔ IsUniquenessSet S.carrier φ Λ ∧
      ∀ φ' Λ', IsWeakLimit S.carrier μ Λ φ' Λ' → IsUniquenessSet (ball 0 1) φ' Λ' :=
  ⟨fun hsam ↦ ⟨isUniquenessSet_of_isSampling hsam, fun _ _ hw ↦
    isUniquenessSet_of_isWeakLimit h hΛ hs hsam hw⟩,
    fun hu ↦ isSampling_of_isUniquenessSet h hΛ hs hu.1 hu.2⟩

end FRS
