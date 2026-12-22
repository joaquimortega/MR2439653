/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Extension
public import FiniteRiemannSurfaces.Blaschke

/-!
# The hypotheses on the surface and the weight (blueprint M10, D5)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

structure IsGoodPair (S : FiniteSurface X) (φ : X → ℝ) (μ : Measure X) : Prop where
  isCompact_closure : IsCompact (closure S.carrier)
  hasFunction : HasFunction (closure S.carrier)
  weight : IsWeight S.carrier φ μ
  bounded : HasBoundedLaplacian S.carrier μ
  compactDbar : HasCompactDbar S.carrier
  blaschke : HasBlaschke S.carrier

theorem isGoodPair_unitDisc {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : IsDiscWeight φ μ) : IsGoodPair (unitDisc ρ hρ) φ μ := sorry

/-- On a compact Riemann surface every weight with bounded Laplacian is admissible. -/
theorem isGoodPair_of_compact [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {S : FiniteSurface X} {φ : X → ℝ} {μ : Measure X} (hw : IsWeight S.carrier φ μ)
    (hb : HasBoundedLaplacian S.carrier μ) : IsGoodPair S φ μ := sorry

end FRS
