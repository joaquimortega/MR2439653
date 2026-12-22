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
public import FiniteRiemannSurfaces.Main.Lemmas

/-!
# Theorem 1 (blueprint M15)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS

open Disc Density

variable (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Theorem 1 (A)**, with the factor `1 / π` in the density. -/
theorem theorem1A : Theorem1A X := sorry

/-- **Theorem 1 (B)**, with the factor `1 / π` in the density. -/
theorem theorem1B : Theorem1B X := sorry

end FRS
