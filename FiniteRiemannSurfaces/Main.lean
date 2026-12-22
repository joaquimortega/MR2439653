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

/-!
# Theorem 1 (blueprint M15)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS

open Disc Density

section Lemmas

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

include hS hH

variable {φ : X → ℝ} {μ : Measure X}

theorem uniformlySeparated_iff {Λ : Set X} (hΛ : Λ ⊆ S.carrier) : IsUniformlySeparated S.carrier Λ ↔
    ∃ δ > (0 : ℝ), ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ENNReal.ofReal δ ≤ hypEDist S.carrier a b := sorry

/-- need N4 of M15: `exists_uniform_discs` of M04 -/
theorem uniform_discs : ∃ r₁ ∈ Ioc (0 : ℝ) 1, ∃ B ≥ (1 : ℝ), ∀ p ∈ S.carrier, ∃ h : ℂ → X,
    IsDisc S.carrier h ∧
    InjOn h 𝔻 ∧ h 0 = p ∧ ∀ q ∈ S.carrier, dS S p q < r₁ → ∃ b, h b = q ∧ ‖b‖ ≤ 1 / 2 ∧ ‖b‖ ≤ B *
    dS S p q := sorry

theorem lipschitz_weighted (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ) :
    ∃ C ≥ (0 : ℝ), ∀ f, MemA S.carrier φ f → ∀ p ∈ S.carrier, ∀ q ∈ S.carrier,
      |‖f p‖ * Real.exp (-φ p) - ‖f q‖ * Real.exp (-φ q)| ≤
        C * dS S p q * (supNorm S.carrier φ f).toReal := sorry

theorem IsInterpolating.isUniformlySeparated (hw : IsWeight S.carrier φ μ)
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (h : IsInterpolating S.carrier φ Λ) : IsUniformlySeparated S.carrier Λ := sorry

theorem IsSampling.exists_separated (hw : IsWeight S.carrier φ μ) (hb :
    HasBoundedLaplacian S.carrier μ)
    {E : Set X} (hE : E ⊆ S.carrier) (h : IsSampling S.carrier φ E) :
    ∃ Λ ⊆ E, IsUniformlySeparated S.carrier Λ ∧ IsSampling S.carrier φ Λ := sorry

end Lemmas

variable (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Theorem 1 (A)**, with the factor `1 / π` in the density. -/
theorem theorem1A : Theorem1A X := sorry

/-- **Theorem 1 (B)**, with the factor `1 / π` in the density. -/
theorem theorem1B : Theorem1B X := sorry

end FRS
