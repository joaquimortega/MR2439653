/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Defs
public import FiniteRiemannSurfaces.WeakLimits.Uniqueness

/-!
# Uniqueness sets, weak limits and sampling: Lemma 10, Theorems 13 and 9 (blueprint M12)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-- **Lemma 10**, corrected. -/
theorem lemma10 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hf : ∀ K ⊆ S.carrier, IsCompact K → (Λ ∩ K).Finite) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsUniquenessSet S.carrier φ Λ ↔
      ∃ i, IsUniquenessSet (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) := sorry

/-- **Theorem 13.** -/
theorem theorem13 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) :
    IsSampling S.carrier φ Λ ↔ IsUniquenessSet S.carrier φ Λ ∧
      ∀ φ' Λ', IsWeakLimit S.carrier μ Λ φ' Λ' → IsUniquenessSet (ball 0 1) φ' Λ' := sorry

/-- **Lemma 14.** -/
theorem lemma14 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i))
    (φ₀ : ℂ → ℝ) (Λ₀ : Set ℂ) :
    IsWeakLimit S.carrier μ Λ φ₀ Λ₀ ↔
      ∃ i, IsWeakLimit (ball 0 1) (μ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) φ₀ Λ₀ := sorry

/-- **Theorem 9.** -/
theorem theorem9 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsSampling S.carrier φ Λ ↔
      ∀ i, IsSampling (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) := sorry

end FRS
