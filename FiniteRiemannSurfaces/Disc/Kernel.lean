/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Basic

/-!
# The truncated Green function of the disc (blueprint M13, part A)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

theorem A1 {d : ℝ} (hd : 0 < d) : hh d ≤ 2 / Real.sinh d := sorry

theorem A1_convex : ConvexOn ℝ (Ioi 0) hh ∧ ∀ d > 0, HasDerivAt hh (-(Real.sinh d)⁻¹) d := sorry

theorem A2 {R d η : ℝ} (hR : 0 < R) (hd : 1 / 2 < d) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    (1 + η / 2) * gR R d ≤ gR R (d - η) := sorry

theorem A3 {R d η : ℝ} (hR : 0 < R) (hd : 1 / 2 < d) (hη : 0 < η) (hη' : η ≤ 1) :
    gR R (d + η) ≤ (1 - η / 9) * gR R d := sorry

theorem A4 {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ 𝔻) :
    ∫ w, gR R (dd z w) ∂areaDisc = 4 * Real.pi * Real.log (Real.cosh (R / 2)) := sorry

theorem A4_kap {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ 𝔻) :
    4 * Real.pi * Real.log (Real.cosh (R / 2)) - 2 ≤ ∫ w, kap R z w ∂areaDisc ∧
      ∫ w, kap R z w ∂areaDisc ≤ 4 * Real.pi * Real.log (Real.cosh (R / 2)) := sorry

/-- A5, upper bounds: any measure. -/
theorem A5_upper {C : ℝ≥0} {μ : Measure ℂ} (h : μ ≤ C • areaDisc) {R : ℝ} (hR : 1 ≤ R) {z : ℂ}
    (hz : z ∈ 𝔻) :
    discMass R μ z ≤ ENNReal.ofReal (C * R) ∧
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd z w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) ≤
        discMass R μ z + ENNReal.ofReal (C / Real.pi) ∧
      discMass (R + 1) μ z ≤ discMass R μ z + ENNReal.ofReal (2 * C) := sorry

/-- A5, lower bound: `μ` is bounded below only on the disc `D(z, R)`. -/
theorem A5_lower {c : ℝ≥0} {μ : Measure ℂ} {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : z ∈ 𝔻)
    (h : c • areaDisc.restrict {w | dd z w < R} ≤ μ) : ENNReal.ofReal (c * (R - 2)) ≤
    discMass R μ z := sorry

theorem A5 {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {R : ℝ} (hR : 1 ≤ R) {z : ℂ}
    (hz : z ∈ 𝔻) :
    ENNReal.ofReal (c * (R - 2)) ≤ discMass R μ z ∧ discMass R μ z ≤ ENNReal.ofReal (C * R) ∧
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd z w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) ≤
        discMass R μ z + ENNReal.ofReal (C / Real.pi) ∧
      discMass (R + 1) μ z ≤ discMass R μ z + ENNReal.ofReal (2 * C) := by
  refine ⟨A5_lower hR hz (le_trans (Measure.le_iff'.2 fun s ↦ ?_) h.lower), A5_upper h.upper hR hz⟩
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  gcongr
  exact Measure.restrict_le_self

theorem A6 {δ R : ℝ} {Λ : Set ℂ} (hδ : 0 < δ) (hR : 0 < R) (hΛ : Sep δ Λ) {z : ℂ} (hz : z ∈ 𝔻) :
    (Λ ∩ {w | dd z w < R}).Finite ∧ ((Λ ∩ {w | dd z w < R}).ncard : ℝ) ≤ pack δ R := sorry

theorem Sep.locFin {δ : ℝ} {Λ : Set ℂ} (hδ : 0 < δ) (hΛ : Sep δ Λ) : LocFin Λ := sorry

end FRS.Disc
