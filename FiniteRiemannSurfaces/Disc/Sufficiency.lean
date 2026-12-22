/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.SuffKernel
public import FiniteRiemannSurfaces.Disc.Local
public import TauCeti.Analysis.Complex.PrescribedZeros

/-!
# Interpolation in the disc: the density condition is sufficient (blueprint M13, part C)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

theorem C4 {q : ℝ → ℝ} {b : ℝ} (hp : AnalysisToolkit.IsRadialProfile (prof q) b) (hb : b < 1)
    {w : ℂ} (hw : w ∈ 𝔻) {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ 𝔻) :
    ∫ z, AnalysisToolkit.radialPotential (prof q) b (AnalysisToolkit.discInvolution w z) *
        Laplacian.laplacian χ z =
      (∫ z in 𝔻, 4 * qk q z w / ((1 - ‖z‖ ^ 2) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) * χ z) -
        χ w := sorry

/-- the averaged potential of C5 -/
noncomputable def Vq (q : ℝ → ℝ) (b : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ w in 𝔻, AnalysisToolkit.radialPotential (prof q) b (AnalysisToolkit.discInvolution w z) ∂μ

theorem C5 {q : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp : AnalysisToolkit.IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2)) {c C : ℝ≥0}
    {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) :
    ContinuousOn (Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ) 𝔻 ∧ ∀ z ∈ 𝔻,
      0 ≤ Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ z ∧
      Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ z ≤ 2 * C * Real.log (Real.cosh ((R + 1) / 2)) := sorry

theorem C6 (c C : ℝ≥0) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ C₆ > (0 : ℝ), ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) →
      ∃ (F : ℂ → ℂ) (τ : ℂ → ℝ) (ω : Measure ℂ), IsDW (ε * c / 2) C τ ω ∧ DifferentiableOn ℂ F 𝔻 ∧
        (∀ z ∈ 𝔻, F z = 0 ↔ z ∈ Λ) ∧ (∀ z ∈ Λ, deriv F z ≠ 0) ∧
        (∀ z ∈ 𝔻, ‖F z‖ ≤ C₆ * Real.exp (φ z - τ z)) ∧
        ∀ z ∈ 𝔻, (∀ l ∈ Λ, δ / 8 ≤ dd z l) → C₆⁻¹ * Real.exp (φ z - τ z) ≤ ‖F z‖ := sorry

theorem interp_of_discSum_le (c C : ℝ≥0) (hc : 0 < c) (δ ε : ℝ) (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ K : ℝ≥0, ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) →
      ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ K := sorry

end FRS.Disc
