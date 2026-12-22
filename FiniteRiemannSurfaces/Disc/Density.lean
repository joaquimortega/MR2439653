/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Sufficiency
public import FiniteRiemannSurfaces.Disc.Necessity
public import FiniteRiemannSurfaces.Disc.Sampling

/-!
# The density theorems in the disc (blueprint M13, part F)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

theorem disc_interpWith_iff {c C : ℝ≥0} (hc : 0 < c) {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ)
    {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hΛ : Sep δ Λ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∃ K, IsInterpWith p φ Λ K) ↔ FRS.upperDensity 𝔻 μ Λ < 1 := sorry

theorem disc_interpolating_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻)
    (hw : IsWeight 𝔻 φ μ) (hb : HasBoundedLaplacian 𝔻 μ) :
    IsInterpolating 𝔻 φ Λ ↔ IsUniformlySeparated 𝔻 Λ ∧ FRS.upperDensity 𝔻 μ Λ < 1 := sorry

theorem disc_sampling_iff {φ : ℂ → ℝ} {μ : Measure ℂ} {E : Set ℂ} (hE : E ⊆ 𝔻)
    (hw : IsWeight 𝔻 φ μ) (hb : HasBoundedLaplacian 𝔻 μ) :
    IsSampling 𝔻 φ E ↔ ∃ Λ ⊆ E, IsUniformlySeparated 𝔻 Λ ∧ 1 < FRS.lowerDensity 𝔻 μ Λ := sorry

end FRS.Disc
