/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Jensen
public import TauCeti.Analysis.Complex.PrescribedZeros

/-!
# Interpolation in the disc: the density condition is sufficient (blueprint M13, part C)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

theorem C1 {R θ : ℝ} (hR : 2 ≤ R) (hθ : 0 < θ) (hθ' : θ ≤ 1) : ∃ q : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧
    (∀ x, 0 ≤ q x) ∧ (∀ x ≤ Real.tanh (1 / 8) ^ 2, q x = 0) ∧ (∀ x ≥ Real.tanh ((R + 1) / 2) ^ 2,
    q x = 0) ∧
    (∀ d ≥ 1 / 2, gR R d ≤ q (Real.tanh (d / 2) ^ 2) ∧ q (Real.tanh (d / 2) ^ 2) ≤ gR R d + 2 * θ) ∧
    ∀ d ∈ Icc (0 : ℝ) (1 / 2), q (Real.tanh (d / 2) ^ 2) ≤ 4 := sorry

/-- the kernel of C1 at the points `z, w` -/
noncomputable def qk (q : ℝ → ℝ) (z w : ℂ) : ℝ := q (Real.tanh (dd z w / 2) ^ 2)

theorem C2 (c C : ℝ≥0) (hc : 0 < c) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ R₀ ≥ (2 : ℝ), ∀ R ≥ R₀, ∃ θ ∈ Ioc (0 : ℝ) 1, ∀ q : ℝ → ℝ, Continuous q → (∀ x, 0 ≤ q x) →
      (∀ x ≥ Real.tanh ((R + 1) / 2) ^ 2, q x = 0) →
      (∀ d ≥ 1 / 2, gR R d ≤ q (Real.tanh (d / 2) ^ 2) ∧ q (Real.tanh (d / 2) ^ 2) ≤ gR R d + 2 *
      θ) →
      (∀ d ∈ Icc (0 : ℝ) (1 / 2), q (Real.tanh (d / 2) ^ 2) ≤ 4) →
      ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
        (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) →
        ∀ z ∈ 𝔻, ∑' l : Λ, ENNReal.ofReal (qk q z l) ≤ ENNReal.ofReal (1 - ε / 2) *
          ((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ) / ENNReal.ofReal (2 * Real.pi)) := sorry

/-- the profile of C3 -/
noncomputable def prof (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 1 then 4 * Real.pi * q x / ((1 - x) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) else 0

theorem C3 {q : ℝ → ℝ} {x₀ b : ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (h0 : ∀ x, 0 ≤ q x) (hx₀ : 0 < x₀)
    (hb : b ∈ Ioo x₀ 1) (h₁ : ∀ x ≤ x₀, q x = 0) (h₂ : ∀ x ≥ b, q x = 0) (hne : ∃ x, q x ≠ 0) :
    AnalysisToolkit.IsRadialProfile (prof q) b := sorry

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

theorem C7 (C : ℝ≥0) (r : ℝ) : ∃ A : ℝ, ∀ c φ μ, IsDW c C φ μ → ∀ a ∈ 𝔻, ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H (𝔻 ∩ {z | dd z a < r}) ∧ ∀ z ∈ 𝔻, dd z a < r → |(H z).re - φ z| ≤ A :=
    sorry

theorem C9 (c C : ℝ≥0) (hc : 0 < c) : ∃ K₁ : ℝ≥0, ∀ φ μ, IsDW c C φ μ →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ z ∈ 𝔻, ∃ f, MemP p φ f ∧
      f z = (Real.exp (φ z) * (1 - ‖z‖ ^ 2) ^ (-(p.toReal)⁻¹) : ℝ) ∧ eLpNorm (wt φ f) p dm1 ≤
      K₁ := sorry

theorem interp_of_discSum_le (c C : ℝ≥0) (hc : 0 < c) (δ ε : ℝ) (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ K : ℝ≥0, ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) →
      ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ K := sorry

end FRS.Disc
