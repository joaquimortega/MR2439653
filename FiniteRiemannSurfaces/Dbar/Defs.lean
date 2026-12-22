/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Dbar.Tools

/-!
# The norms and the statements of Theorem 6 (blueprint M10)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- Conclusion of Theorem 6, for smooth forms. -/
def HasDbarSup (V : Set X) (φ : X → ℝ) (C : ℝ) : Prop :=
  ∀ η : Form01 X, η.IsSmoothOn V → ∀ B : ℝ, 0 ≤ B →
    (∀ x ∈ V, η.length V x ≤ ENNReal.ofReal (B * Real.exp (φ x))) →
    ∃ u : X → ℂ, IsSmoothOn V u ∧ IsDbarSol V u η ∧ ∀ x ∈ V, ‖u x‖ ≤ C * B * Real.exp (φ x)

/-- The length of a form, as a complex valued function: the argument of the norms. -/
noncomputable def Form01.lengthC (V : Set X) (η : Form01 X) (x : X) : ℂ :=
  ((η.length V x).toReal : ℂ)

/-- Theorem 6 (sup norm) and Theorem 17 (`L^p`) in one statement. -/
def HasDbarN (V : Set X) (N : (X → ℂ) → ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ η : Form01 X, η.IsSmoothOn V → N (η.lengthC V) < ⊤ →
    ∃ u : X → ℂ, IsSmoothOn V u ∧ IsDbarSol V u η ∧ N u ≤ C * N (η.lengthC V)

/-- The norm `N` on `S` and the norm `N'` on the disc are comparable on the functions supported
in the end `i`. -/
def CompareNorm (S : FiniteSurface X) (i : Fin S.numEnds) (N : (X → ℂ) → ℝ≥0∞)
    (N' : (ℂ → ℂ) → ℝ≥0∞) : Prop :=
  ∀ t ∈ Ioo (S.inner i) 1, ∃ k : ℝ≥0, ∀ f : X → ℂ, MeasOn S.carrier f →
    (∀ x ∈ S.carrier, x ∉ S.funnel i t → f x = 0) →
    N' (indicator {ζ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} (f ∘ (S.collar i).symm)) ≤ k * N f ∧
    N f ≤ k * N' (indicator {ζ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} (f ∘ (S.collar i).symm))

/-- Data with support in `K` are reduced to bounded data. Trivial for the sup norm. -/
def CoreReduction (V : Set X) (N : (X → ℂ) → ℝ≥0∞) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ K' ⊆ V, IsCompact K' ∧ ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn V →
    (∀ x ∈ V, x ∉ K → η.length V x = 0) → N (η.lengthC V) < ⊤ →
    ∃ (v : X → ℂ) (η' : Form01 X), IsSmoothOn V v ∧ η'.IsSmoothOn V ∧ N v ≤ C * N (η.lengthC V) ∧
      (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ V,
        η.coeff e x = dbar (v ∘ e.symm) (e x) + η'.coeff e x) ∧
      (∀ x ∈ V, x ∉ K' → η'.length V x = 0) ∧ ∀ x ∈ V, η'.length V x ≤ C * N (η.lengthC V)

/-- There are holomorphic functions with finite norm without zeros on a given compact set. -/
def HasFiniteMultiplier (V : Set X) (N : (X → ℂ) → ℝ≥0∞) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ N f < ⊤ ∧ ∀ x ∈ K, f x ≠ 0

end FRS
