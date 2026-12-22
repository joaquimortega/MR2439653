/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Defs
public import OrtegaCerdaMultipliers

/-!
# Multipliers and the equation `∂̄u = g` in the disc (blueprint M07)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

theorem exists_multiplier_disc {a b : ℝ} (ha : 0 < a) :
    ∃ (δ C : ℝ) (c : ℝ → ℝ), 0 < δ ∧ 0 < C ∧ (∀ ε > 0, 0 < c ε) ∧
      ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ), IsSubharmonicWeight (ball 0 1) ψ μ →
        ENNReal.ofReal a • hyperbolicArea ≤ μ → μ ≤ ENNReal.ofReal b • hyperbolicArea →
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ C * Real.exp (ψ z)) ∧
          (∀ ε > 0, ∀ z ∈ ball (0 : ℂ) 1,
            (∀ w ∈ ball (0 : ℂ) 1, h w = 0 → ε ≤ TauCeti.hyperbolicDist z w) →
              c ε * Real.exp (ψ z) ≤ ‖h z‖) ∧
          (∀ w ∈ ball (0 : ℂ) 1, h w = 0 → analyticOrderAt h w = 1) ∧
          ∀ w ∈ ball (0 : ℂ) 1, ∀ w' ∈ ball (0 : ℂ) 1, h w = 0 → h w' = 0 → w ≠ w' →
            δ ≤ TauCeti.hyperbolicDist w w' := sorry

theorem exists_multipliers_disc {a b : ℝ} (ha : 0 < a) :
    ∃ (n : ℕ) (C : ℝ), 0 < C ∧
      ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ), IsSubharmonicWeight (ball 0 1) ψ μ →
        ENNReal.ofReal a • hyperbolicArea ≤ μ → μ ≤ ENNReal.ofReal b • hyperbolicArea →
        ∃ h : Fin n → ℂ → ℂ, (∀ j, DifferentiableOn ℂ (h j) (ball 0 1)) ∧
          (∀ j, ∀ z ∈ ball (0 : ℂ) 1, ‖h j z‖ ≤ C * Real.exp (ψ z)) ∧
          ∀ z ∈ ball (0 : ℂ) 1, ∃ j, C⁻¹ * Real.exp (ψ z) ≤ ‖h j z‖ := sorry

theorem dbar_sup_disc {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ), IsSubharmonicWeight (ball 0 1) ψ μ →
        ENNReal.ofReal a • hyperbolicArea ≤ μ → μ ≤ ENNReal.ofReal b • hyperbolicArea →
        ∀ g : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g (ball 0 1) → ∀ B : ℝ, 0 ≤ B →
          (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ * (1 - ‖z‖ ^ 2) ≤ B * Real.exp (ψ z)) →
          ∃ u : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, dbar u z = g z) ∧
            ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ C * B * Real.exp (ψ z) := sorry

/-- M07, D2 for smooth data and all exponents. -/
theorem dbar_smooth_disc {a b : ℝ} (ha : 0 < a) (m₁ : Measure ℂ)
    (hm : m₁ = (volume.restrict (ball 0 1)).withDensity
      fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2))) :
    ∃ C : ℝ≥0, ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ), IsSubharmonicWeight (ball 0 1) ψ μ →
      ENNReal.ofReal a • hyperbolicArea ≤ μ → μ ≤ ENNReal.ofReal b • hyperbolicArea →
      ∀ g : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g (ball 0 1) →
        (∃ p : ℝ≥0∞, 1 ≤ p ∧
          eLpNorm (fun z ↦ g z * ((1 - ‖z‖ ^ 2) * Real.exp (-ψ z) : ℝ)) p m₁ < ⊤) →
        ∃ u : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, dbar u z = g z) ∧
          ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm (fun z ↦ u z * (Real.exp (-ψ z) : ℝ)) p m₁ ≤
            C * eLpNorm (fun z ↦ g z * ((1 - ‖z‖ ^ 2) * Real.exp (-ψ z) : ℝ)) p m₁ := sorry

end FRS
