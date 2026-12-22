/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Dbar

/-!
# Proposition 7: from the ends to the surface (blueprint M11)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-- The part of the end `i` at distance more than `s` from the centre of the disc. -/
def farEnd (S : FiniteSurface X) (i : Fin S.numEnds) (s : ℝ) : Set X :=
  {x ∈ S.funnel i (S.inner i) | s < 2 * TauCeti.hyperbolicDist 0 (S.collar i x)}

/-- Plancherel-Polya near the ends. Trivial for the sup norm. -/
def HasPP (S : FiniteSurface X) (N : (X → ℂ) → ℝ≥0∞) (Λ : Set X) (D : (X → ℂ) → ℝ≥0∞) : Prop :=
  ∀ i, ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ≥0, ∀ s, 2 * TauCeti.hyperbolicDist 0 (t : ℂ) ≤ s →
    ∀ u : X → ℂ, MeasOn S.carrier u → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (farEnd S i s) →
      D ((Λ ∩ farEnd S i (s + 1)).indicator u) ≤ C * N u

/-- The hypotheses of Proposition 7 for a norm. -/
structure IsInterpSetting (S : FiniteSurface X) (N : (X → ℂ) → ℝ≥0∞) (Λ : Set X)
    (D : (X → ℂ) → ℝ≥0∞) : Prop where
  isCompact_closure : IsCompact (closure S.carrier)
  hasFunction : HasFunction (closure S.carrier)
  blaschke : HasBlaschke S.carrier
  norm : IsWeightedNorm S.carrier N
  dbar : ∃ C, HasDbarN S.carrier N C
  multiplier : HasFiniteMultiplier S.carrier N
  subset : Λ ⊆ S.carrier
  separated : IsUniformlySeparated S.carrier Λ
  data : IsDataNorm Λ D
  pp : HasPP S N Λ D

/-- **Proposition 7** for a norm. -/
theorem proposition7N {N D : (X → ℂ) → ℝ≥0∞} (h : IsInterpSetting S N Λ D)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) :
    IsInterpN S.carrier N Λ D ↔
      ∀ i, IsInterpN (S.funnel i (t i)) N (Λ ∩ S.funnel i (t i)) D := sorry

theorem interpN_iff_disc {N D : (X → ℂ) → ℝ≥0∞} (h : IsInterpSetting S N Λ D)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1)
    {N' D' : Fin S.numEnds → (ℂ → ℂ) → ℝ≥0∞}
    (h' : ∀ i, IsInterpSetting (unitDisc (S.inner i) (S.inner_mem i)) (N' i)
      (S.collar i '' (Λ ∩ S.funnel i (t i))) (D' i))
    (hN : ∀ i, CompareNorm S i N (N' i))
    (hD : ∀ i, ∃ k : ℝ≥0, ∀ v : X → ℂ,
      let v' := (S.collar i '' (Λ ∩ S.funnel i (t i))).indicator (v ∘ (S.collar i).symm)
      D' i v' ≤ k * D ((Λ ∩ S.funnel i (t i)).indicator v) ∧
        D ((Λ ∩ S.funnel i (t i)).indicator v) ≤ k * D' i v') :
    IsInterpN S.carrier N Λ D ↔
      ∀ i, IsInterpN (ball 0 1) (N' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) (D' i) := sorry

/-- **Proposition 7.** -/
theorem proposition7 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) :
    IsInterpolating S.carrier φ Λ ↔
      ∀ i, IsInterpolating (S.funnel i (t i)) φ (Λ ∩ S.funnel i (t i)) := sorry

theorem interpolating_iff_disc (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsInterpolating S.carrier φ Λ ↔
      ∀ i, IsInterpolating (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) := sorry

end FRS
