/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Dbar

/-!
# Uniqueness sets, zooms and weak limits: definitions (blueprint M12)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- `Λ` is a uniqueness set for `A_φ(V)`: a function of this space that vanishes on `Λ`
vanishes on `V`. -/
def IsUniquenessSet (V : Set X) (φ : X → ℝ) (Λ : Set X) : Prop :=
  ∀ f, MemA V φ f → (∀ l ∈ Λ, f l = 0) → ∀ x ∈ V, f x = 0

/-- A zoom at the points `z n`: charts onto discs of radius `r n → 1`, centred at `z n`, which
contain every fixed hyperbolic disc in the end. -/
structure IsZoom (V : Set X) (z : ℕ → X) (r : ℕ → ℝ) (e : ℕ → OpenPartialHomeomorph X ℂ) :
    Prop where
  /-- The radii are between `0` and `1`. -/
  mem_Ioc : ∀ n, r n ∈ Ioc (0 : ℝ) 1
  /-- The radii tend to `1`. -/
  tendsto_radius : Tendsto r atTop (𝓝 1)
  /-- The charts are holomorphic. -/
  mem_maximalAtlas : ∀ n, e n ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X
  /-- The charts are defined in `V`. -/
  source_subset : ∀ n, (e n).source ⊆ V
  /-- The image of a chart is a disc with centre `0`. -/
  target_eq : ∀ n, (e n).target = ball 0 (r n)
  /-- The point `z n` is in the domain of the chart. -/
  mem_source : ∀ n, z n ∈ (e n).source
  /-- The chart sends `z n` to `0`. -/
  apply_eq : ∀ n, e n (z n) = 0
  /-- Every hyperbolic disc of fixed radius is in the domain of the chart, for large `n`. -/
  hypDisc_subset : ∀ R : ℝ, ∀ᶠ n in atTop, hypDisc V (z n) R ⊆ (e n).source

/-- A sequence of points of `V` which leaves every compact subset of `V`. -/
def Escapes (V : Set X) (z : ℕ → X) : Prop :=
  (∀ n, z n ∈ V) ∧ ∀ K ⊆ V, IsCompact K → ∀ᶠ n in atTop, z n ∉ K

/-- Vague convergence on the unit disc. -/
def VagueDisc (ν : ℕ → Measure ℂ) (ν' : Measure ℂ) : Prop :=
  ∀ χ : ℂ → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ ball 0 1 →
    Tendsto (fun n ↦ ∫ ζ, χ ζ ∂ν n) atTop (𝓝 (∫ ζ, χ ζ ∂ν'))

/-- Definitions 11 and 12: `(𝔻, φ', Λ') ∈ W(V, φ, Λ)`. -/
def IsWeakLimit (V : Set X) (μ : Measure X) (Λ : Set X) (φ' : ℂ → ℝ) (Λ' : Set ℂ) : Prop :=
  Λ' ⊆ ball 0 1 ∧ (∀ s < (1 : ℝ), (Λ' ∩ closedBall 0 s).Finite) ∧
  ∃ (z : ℕ → X) (r : ℕ → ℝ) (e : ℕ → OpenPartialHomeomorph X ℂ) (μ' : Measure ℂ),
    Escapes V z ∧ IsZoom V z r e ∧ IsSubharmonicWeight (ball 0 1) φ' μ' ∧
    VagueDisc (fun n ↦ (μ.restrict (e n).source).map (e n)) μ' ∧
    VagueDisc (fun n ↦ Measure.count.restrict (e n '' (Λ ∩ (e n).source)))
      (Measure.count.restrict Λ')

end FRS
