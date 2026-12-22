/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.GoodPair
public import FiniteRiemannSurfaces.Disc.Tools

/-!
# Lemma 5: multipliers on the surface (blueprint M09)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

theorem exists_zpow_mul_exp {a b : ℝ} (ha : 0 < a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < b})
    (h0 : ∀ ζ : ℂ, a < ‖ζ‖ → ‖ζ‖ < b → f ζ ≠ 0) :
    ∃ (k : ℤ) (L : ℂ → ℂ), DifferentiableOn ℂ L {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < b} ∧
      ∀ ζ : ℂ, a < ‖ζ‖ → ‖ζ‖ < b → f ζ = ζ ^ k * Complex.exp (L ζ) := sorry

/-- Conclusion of Lemma 5. -/
def HasMultipliers (V : Set X) (φ : X → ℝ) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧
    (∃ C : ℝ, ∀ x ∈ V, ‖f x‖ ≤ C * Real.exp (φ x)) ∧
    (∀ ε > 0, ∃ c > 0, ∀ x ∈ V, (∀ w ∈ V, f w = 0 → ENNReal.ofReal ε ≤ hypEDist V x w) →
      c * Real.exp (φ x) ≤ ‖f x‖) ∧
    IsUniformlySeparated V {w ∈ V | f w = 0} ∧ ∀ x ∈ K, f x ≠ 0

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

theorem exists_glue (hd : HasCompactDbar S.carrier) (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier))
    (α α' β : Fin S.numEnds → ℝ) (g : Fin S.numEnds → ℂ → ℂ)
    (hα : ∀ i, S.inner i < α i ∧ α i < α' i ∧ α' i < β i ∧ β i < 1)
    (hg : ∀ i, DifferentiableOn ℂ (g i) {ζ | α i < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (h0 : ∀ i, ∀ ζ : ℂ, α i < ‖ζ‖ → ‖ζ‖ < β i → g i ζ ≠ 0) :
    ∃ F : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F S.carrier ∧ ∃ C : ℝ, 1 ≤ C ∧
      (∀ i, ∀ x ∈ (S.collar i).source, α' i ≤ ‖S.collar i x‖ → ‖S.collar i x‖ < 1 →
        C⁻¹ * ‖g i (S.collar i x)‖ ≤ ‖F x‖ ∧ ‖F x‖ ≤ C * ‖g i (S.collar i x)‖) ∧
      ∀ x ∈ S.carrier, (∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i) →
        C⁻¹ ≤ ‖F x‖ ∧ ‖F x‖ ≤ C := sorry

/-- M09, G4 in the general form: `φ` is a weight only near the ends. -/
theorem hasMultipliers_of_ends (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) (hd : HasCompactDbar S.carrier)
    (hφ : ContinuousOn φ S.carrier)
    (h : ∀ i, ∃ (φ' : ℂ → ℝ) (μ' : Measure ℂ) (t C : ℝ), IsDiscWeight φ' μ' ∧ t < 1 ∧
      ∀ x ∈ S.funnel i t, |φ' (S.collar i x) - φ x| ≤ C) : HasMultipliers S.carrier φ := sorry

/-- **Lemma 5.** -/
theorem lemma5 (h : IsGoodPair S φ μ) : HasMultipliers S.carrier φ := sorry

end FRS
