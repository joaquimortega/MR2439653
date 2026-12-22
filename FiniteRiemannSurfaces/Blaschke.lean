/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Green
public import FiniteRiemannSurfaces.Lemma3
public import FiniteRiemannSurfaces.Cousin

/-!
# Proposition 4: functions with one zero (blueprint M06)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Blaschke
variable [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (S : FiniteSurface X)

theorem FiniteSurface.exists_bounded_log_norm :
    ∃ C : ℝ, ∀ u : X → ℝ, IsHarmonicOn u S.carrier → ∃ f : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier ∧ (∀ x ∈ S.carrier, f x ≠ 0) ∧
        ∀ x ∈ S.carrier, |Real.log ‖f x‖ - u x| ≤ C := sorry

theorem FiniteSurface.exists_one_zero {z : X} (hz : z ∈ S.carrier) :
    ∃ k : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k S.carrier ∧ k z = 0 ∧
      deriv (k ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧
      ∀ w ∈ S.carrier, w ≠ z → k w ≠ 0 := sorry

theorem FiniteSurface.exists_blaschke :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∃ h : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h S.carrier ∧ h z = 0 ∧
      deriv (h ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧
      ∀ w ∈ S.carrier, w ≠ z → h w ≠ 0 ∧ |Real.log ‖h w‖ + green S.carrier z w| ≤ C := sorry
/-- Proposition 4: one `C` and one function `c` for all `z`, and `h` does not depend on `ε`. -/
theorem FiniteSurface.exists_blaschke_bounds :
    ∃ (C : ℝ) (c : ℝ → ℝ), (∀ ε > 0, 0 < c ε) ∧ ∀ z ∈ S.carrier, ∃ h : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h S.carrier ∧ h z = 0 ∧
      deriv (h ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧
      (∀ w ∈ S.carrier, w ≠ z → h w ≠ 0 ∧ |Real.log ‖h w‖ + green S.carrier z w| ≤ C) ∧
      (∀ w ∈ S.carrier, ‖h w‖ ≤ Real.exp C) ∧
      ∀ ε > 0, ∀ w ∈ S.carrier, ENNReal.ofReal ε ≤ hypEDist S.carrier z w → c ε ≤ ‖h w‖ := sorry

/-- Proposition 4, the part that is used. -/
def HasBlaschke (V : Set X) : Prop :=
  ∀ z ∈ V, ∃ h : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h V ∧ h z = 0 ∧ (∃ C : ℝ, ∀ x ∈ V, ‖h x‖ ≤ C) ∧
    ∀ ε > 0, ∃ c > 0, ∀ w ∈ V, ENNReal.ofReal ε ≤ hypEDist V z w → c ≤ ‖h w‖

theorem FiniteSurface.hasBlaschke : HasBlaschke S.carrier := by
  obtain ⟨C, c, hc, h⟩ := S.exists_blaschke_bounds
  intro z hz
  obtain ⟨f, h1, h2, -, -, h3, h4⟩ := h z hz
  exact ⟨f, h1, h2, ⟨_, h3⟩, fun ε hε ↦ ⟨c ε, hc ε hε, h4 ε hε⟩⟩
end Blaschke

end FRS
