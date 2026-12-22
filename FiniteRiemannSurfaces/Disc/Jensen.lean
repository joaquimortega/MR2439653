/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Kernel
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Complex.Conformal.Laplacian

/-!
# Jensen formulas for weights and functions (blueprint M13, part B)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

theorem greenRep {C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : AnalysisToolkit.IsSubharmonicWeight 𝔻 φ μ) (hC : μ ≤ C • areaDisc) {t : ℝ} (ht : t ∈ Ioo
    (0 : ℝ) 1) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 t) ∧ ∀ z ∈ ball (0 : ℂ) t,
      (H z).re = φ z + (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) t, Gt t z w ∂μ := sorry

theorem jensen_weight {C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : AnalysisToolkit.IsSubharmonicWeight 𝔻 φ μ) (hC : μ ≤ C • areaDisc) {s : ℝ} (hs : s ∈ Ioo
    (0 : ℝ) 1) :
    Real.circleAverage φ 0 s - φ 0 =
      (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ := sorry

theorem torsion {R : ℝ} (hR : 0 < R) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (tR R)) :
    ∫ w in ball (0 : ℂ) (tR R), Gt (tR R) ζ w ∂areaDisc =
        4 * Real.pi * Real.log (Real.cosh (R / 2) / Real.cosh (dd 0 ζ / 2)) ∧
      ∫ w in ball (0 : ℂ) (tR R), Gt (tR R) ζ w ∂areaDisc ≤ 2 * Real.pi * (R - dd 0 ζ) := sorry

theorem jensen_fun {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 s))
    (h0 : f 0 ≠ 0) (Z : Finset ℂ) (hZ : ∀ a ∈ Z, a ∈ ball (0 : ℂ) s ∧ f a = 0) :
    Real.log ‖f 0‖ + ∑ a ∈ Z, Real.log (s / ‖a‖) ≤ Real.circleAverage
    (fun z ↦ Real.log ‖f z‖) 0 s := sorry

theorem isDW_comp {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {a : ℂ} (ha : a ∈ 𝔻) :
    IsDW c C (φ ∘ AnalysisToolkit.discInvolution a)
      ((μ.restrict 𝔻).map (AnalysisToolkit.discInvolution a)) := sorry

end FRS.Disc
