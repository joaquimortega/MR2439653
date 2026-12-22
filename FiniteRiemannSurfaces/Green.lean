/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar
public import FiniteRiemannSurfaces.Green.Weak

/-!
# The Green function of an open set (blueprint M05)

The general theory is in the files `Green/Subharmonic`, `Green/Perron`, `Green/Pole` and
`Green/Weak`; here are the estimates on a finite surface.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Green
open Laplacian
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]

variable (S : FiniteSurface X) (hc : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))
include hc hH

/-- The Green functions of the subsets of `S` are uniformly bounded away from the pole. -/
theorem FiniteSurface.exists_green_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ V ⊆ S.carrier, IsOpen V → ∀ z ∈ V, ∀ w,
      ENNReal.ofReal ε ≤ hypEDist S.carrier z w → green V z w ≤ C := sorry
/-- Near the boundary the Green function of a hyperbolic disc is close to the one of the unit
disc. -/
theorem FiniteSurface.green_hypDisc_collar (i : Fin S.numEnds) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) :
    ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t, ∀ r ∈ Ioc (0 : ℝ) R,
      ∀ y ∈ S.funnel i (S.inner i), y ≠ x →
      (0 : ℝ) ⊔ Real.log (Real.tanh (r / (2 * (1 + ε)))
          / pseudoHyperbolicExpr (S.collar i y) (S.collar i x))
        ≤ green (hypDisc S.carrier x r) x y ∧
        green (hypDisc S.carrier x r) x y ≤ (0 : ℝ) ⊔ Real.log (Real.tanh ((1 + ε) * r / 2)
          / pseudoHyperbolicExpr (S.collar i y) (S.collar i x)) := sorry

/-- The logarithmic upper bound for the Green function, uniform in the two points. -/
theorem FiniteSurface.exists_green_le_log :
    ∃ C ≥ (0 : ℝ), ∀ V ⊆ S.carrier, IsOpen V → ∀ z ∈ V, ∀ w ∈ S.carrier, w ≠ z →
      green V z w ≤ max 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹) + C := sorry

/-- A uniform lower bound for the Green functions of large discs with centre in a compact set. -/
theorem FiniteSurface.exists_le_green {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier) :
    ∃ r₁ κ : ℝ, 0 < κ ∧ ∀ r ≥ r₁, ∀ z ∈ K, ∀ w ∈ K, w ≠ z →
      κ ≤ green (hypDisc S.carrier z r) z w := sorry

variable [MeasurableSpace X] [BorelSpace X] {A : Measure X}

/-- The integrals of the Green function with respect to the hyperbolic area are uniformly
bounded. -/
theorem FiniteSurface.exists_integral_green_le (hA : IsHypArea S.carrier A) :
    (∀ K ⊆ S.carrier, IsCompact K → ∃ C : NNReal, ∀ z ∈ S.carrier,
      ∫⁻ w in K, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C) ∧
    ∀ a : ℝ, ∃ C : NNReal, ∀ z ∈ S.carrier,
      ∫⁻ w in hypDisc S.carrier z a, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C := sorry

end Green

end FRS
