/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Jensen

/-!
# Local estimates in the disc (blueprint M13, C7, C9 and E1)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

/-- Local phases: on a hyperbolic disc of radius `r` the weight is the real part of a holomorphic
function up to an error that depends only on `C` and `r`. -/
theorem C7 (C : ℝ≥0) (r : ℝ) : ∃ A : ℝ, ∀ c φ μ, IsDW c C φ μ → ∀ a ∈ 𝔻, ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H (𝔻 ∩ {z | dd z a < r}) ∧ ∀ z ∈ 𝔻, dd z a < r → |(H z).re - φ z| ≤ A :=
    sorry

/-- Peak functions: at every point of the disc there is a function of uniformly bounded weighted
`L^p` norm with the largest possible value there. -/
theorem C9 (c C : ℝ≥0) (hc : 0 < c) : ∃ K₁ : ℝ≥0, ∀ φ μ, IsDW c C φ μ →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ z ∈ 𝔻, ∃ f, MemP p φ f ∧
      f z = (Real.exp (φ z) * (1 - ‖z‖ ^ 2) ^ (-(p.toReal)⁻¹) : ℝ) ∧ eLpNorm (wt φ f) p dm1 ≤
      K₁ := sorry

/-- The weighted modulus of a holomorphic function is Lipschitz for the hyperbolic distance. -/
theorem lipschitz_wt (C : ℝ≥0) : ∃ C_L ≥ (1 : ℝ), ∀ c φ μ, IsDW c C φ μ → ∀ f, MemP ∞ φ f →
    ∀ z ∈ 𝔻, ∀ w ∈ 𝔻, |‖wt φ f z‖ - ‖wt φ f w‖| ≤ C_L * dd z w * (nrm φ 𝔻 f).toReal := sorry

end FRS.Disc
