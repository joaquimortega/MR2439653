/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.Distance
public import FiniteRiemannSurfaces.Disc.Kernel

/-!
# Two estimates for the Green function of a hyperbolic disc (blueprint M14, part B)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

include hS hH

theorem mass_lower {A : Measure X} (hA : IsHypArea S.carrier A) : ∃ c C : ℝ, 0 < c ∧
    ∀ z ∈ S.carrier, ∀ r > 0, ENNReal.ofReal (c * r - C) ≤
      ∫⁻ w in hypDisc S.carrier z r, ENNReal.ofReal (green (hypDisc S.carrier z r) z w) ∂A := sorry

theorem shell_estimate {A : Measure X} (hA : IsHypArea S.carrier A) (a η : ℝ) (ha : 0 < a)
    (hη : 0 < η) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∫⁻ w in {w ∈ hypDisc S.carrier z r | ENNReal.ofReal (r - a) ≤ hypEDist S.carrier z w},
        ENNReal.ofReal (green (hypDisc S.carrier z r) z w) ∂A ≤ ENNReal.ofReal (η * r + C) := sorry

theorem B3 {A : Measure X} (hA : IsHypArea S.carrier A) {s a η : ℝ} (hs : s < 1) (ha : 0 < a)
    (hη : 0 < η) :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∫⁻ w in bad S s a r z, ENNReal.ofReal (P S r z w) ∂A ≤ ENNReal.ofReal (η * r + C) := sorry

/-- the sub-mean value over a Euclidean disc centred at `ψᵢ l`, for `P` extended by `0` off `V` -/
theorem B4_mean {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V) (i :
    Fin S.numEnds)
    {l : ℂ} (hl : ‖l‖ < 1) {c : ℝ} (hc : 0 < c) (hsub : ball l (c * (1 - ‖l‖ ^ 2)) ⊆
    {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (hne : ∀ ζ ∈ ball l (c * (1 - ‖l‖ ^ 2)), (S.collar i).symm ζ ≠ z) :
    ENNReal.ofReal (green V z ((S.collar i).symm l)) ≤ ENNReal.ofReal ((1 + 2 * c) ^ 2 / (4 *
    Real.pi * c ^ 2)) *
      ∫⁻ ζ in ball l (c * (1 - ‖l‖ ^ 2)), ENNReal.ofReal (green V z
      ((S.collar i).symm ζ)) ∂areaDisc := sorry

theorem B4 {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s a η : ℝ}
    (hs : s < 1)
    (ha : 0 < a) (hη : 0 < η) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∑' l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) ≤
        ENNReal.ofReal (η * r + C) := sorry

end FRS.Density
