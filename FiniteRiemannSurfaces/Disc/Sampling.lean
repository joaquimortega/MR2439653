/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Jensen

/-!
# Sampling in the disc (blueprint M13, part E)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

theorem lipschitz_wt (C : ℝ≥0) : ∃ C_L ≥ (1 : ℝ), ∀ c φ μ, IsDW c C φ μ → ∀ f, MemP ∞ φ f →
    ∀ z ∈ 𝔻, ∀ w ∈ 𝔻, |‖wt φ f z‖ - ‖wt φ f w‖| ≤ C_L * dd z w * (nrm φ 𝔻 f).toReal := sorry

def IsSampW (φ : ℂ → ℝ) (E : Set ℂ) (K : ℝ≥0) : Prop :=
  ∀ f, MemP ∞ φ f → nrm φ 𝔻 f ≤ K * nrm φ E f

theorem E2 (C : ℝ≥0) {K : ℝ≥0} (hK : 1 ≤ K) : ∃ δ > (0 : ℝ), ∀ c φ μ, IsDW c C φ μ → ∀ E ⊆ 𝔻,
    IsSampW φ E K →
    (∃ Λ ⊆ E, Sep δ Λ ∧ IsSampW φ Λ (2 * K)) ∧
    ∀ e : ℂ → ℂ, (∀ x ∈ E, e x ∈ 𝔻 ∧ dd (e x) x ≤ δ) → IsSampW φ (e '' E) (2 * K) := sorry

theorem cutoffDisc : ∃ C_X > (0 : ℝ), ∀ a ∈ 𝔻, ∀ L ≥ (1 : ℝ), ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
    (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ 𝔻 ∩ {z | dd z a ≤ L + 2} ∧ χ a = 1 ∧
    ∀ z ∈ 𝔻, (1 - ‖z‖ ^ 2) * ‖AnalysisToolkit.dbar (fun z ↦ (χ z : ℂ)) z‖ ≤ C_X / L := sorry

theorem E4 (c C : ℝ≥0) (hc : 0 < c) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ R₀ : ℝ, ∀ R ≥ R₀,
    ∃ K : ℝ≥0,
    ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      (∀ z ∈ 𝔻, ENNReal.ofReal (1 + ε) * discMass R μ z ≤ discSum R Λ z) → IsSampW φ Λ K := sorry

theorem E5 (c C : ℝ≥0) (hc : 0 < c) (K : ℝ≥0) : ∃ m₀ : ℝ, ∀ φ μ, IsDW c C φ μ →
    ∀ Λ, LocFin Λ → IsSampW φ Λ K → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ ball (0 : ℂ) t \ Λ,
      (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) t, Gt t ζ w ∂μ - ∑' l : ↥(Λ ∩ ball (0 : ℂ) t),
      Gt t ζ l ≤ m₀ := sorry

theorem E6 (c C : ℝ≥0) (hc : 0 < c) (K : ℝ≥0) : ∃ m₀ : ℝ, ∀ φ μ, IsDW c C φ μ →
    ∀ Λ, LocFin Λ → IsSampW φ Λ K → ∀ z ∈ 𝔻, ∀ R ≥ (1 : ℝ),
      discMass R μ z ≤ discSum R Λ z +
        ENNReal.ofReal (m₀ + 2 * (Λ ∩ {w | dd z w ≤ 1 / 2}).ncard) := sorry

theorem E7 (c C : ℝ≥0) (hc : 0 < c) (K : ℝ≥0) (hK : 1 ≤ K) : ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ B : ℝ,
    ∀ φ μ, IsDW c C φ μ → ∀ E ⊆ 𝔻, IsSampW φ E K → ∃ Λ ⊆ E, Sep δ Λ ∧ ∀ z ∈ 𝔻, ∀ R ≥ (1 : ℝ),
      discMass R μ z ≤ ENNReal.ofReal (1 - η / 9) * discSum R Λ z + ENNReal.ofReal B := sorry

end FRS.Disc
