/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.Green

/-!
# The densities of the surface and of the discs (blueprint M14, parts C-E)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

theorem C1 {R : ℝ} (hR : 1 ≤ R) {l : ℂ} (hl : l ∈ 𝔻) {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ w ∈ 𝔻, dd w l ≤ R → w ∈ U) (hu : InnerProductSpace.HarmonicOnNhd u U) :
    ∫ w, u w * kap R w l ∂areaDisc = (∫ w, kap R 0 w ∂areaDisc) * u l := sorry

/-- E3: `LCp` is stable under a small change of the measure. -/
theorem LCp_of_measure_close {R ε s : ℝ} (hR : 3 ≤ R) (hε : 0 < ε) (hε' : ε < 1) (hs : s < 1)
    {c θ : ℝ≥0} (hc : 0 < c)
    (hθ : (θ : ℝ) ≤ ε * c / 4) {μ μ' : Measure ℂ} {s₁ : ℝ} (hs₁ : s₁ < 1)
    (h₁ : c • areaDisc.restrict {ζ | s₁ < ‖ζ‖} ≤ μ') (h₂ : μ.restrict {ζ | s₁ < ‖ζ‖} ≤ μ' +
    θ • areaDisc)
    {Λ : Set ℂ} (h : LCp R ε s Λ μ) : ∃ s' < (1 : ℝ), LCp R (ε / 2) s' Λ μ' := sorry

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

include hS hH

theorem C3 {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ R ε s η : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε < 1) (hs : s < 1)
    (hη : 0 < η)
    (h : ∀ i, LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) ≤
        ENNReal.ofReal (1 - ε) * ((∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 *
        Real.pi)) +
          ENNReal.ofReal (η * r + C) := sorry

theorem C4 {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ R ε s η : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (hR : 1 ≤ R) (hε : 0 < ε) (hs : s < 1) (hη : 0 < η)
    (h : ∀ i, LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ENNReal.ofReal (1 + ε) * ((∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 *
      Real.pi)) ≤
        ∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) + ENNReal.ofReal (η *
        r + C) := sorry

theorem upperDensity_lt_one_of_LCp {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1)
    (h : ∃ ε > 0, ∃ R ≥ 1, ∃ s < 1, ∀ i, LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    upperDensity S.carrier μ Λ < 1 := sorry

theorem one_lt_lowerDensity_of_LCm {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1)
    (h : ∃ ε > 0, ∃ R ≥ 1, ∃ s < 1, ∀ i, LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    1 < lowerDensity S.carrier μ Λ := sorry

theorem upperDensity_lt_one_iff {μ : Measure X} {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hb : HasBoundedLaplacian S.carrier μ)
    (hs : IsUniformlySeparated S.carrier Λ) (s₀ : ℝ) (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) :
    upperDensity S.carrier μ Λ < 1 ↔ ∃ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ s < 1, ∀ i,
      LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ) := sorry

theorem one_lt_lowerDensity_iff {μ : Measure X} {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hb : HasBoundedLaplacian S.carrier μ)
    (hs : IsUniformlySeparated S.carrier Λ) (s₀ : ℝ) (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) :
    1 < lowerDensity S.carrier μ Λ ↔ ∃ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ s < 1, ∀ i,
      LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ) := sorry

theorem density_iff_disc {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ s₁ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ :
    s₀ < 1) (hs₁ : s₁ < 1)
    (μ' : Fin S.numEnds → Measure ℂ)
    (hb' : ∀ i, HasBoundedLaplacian 𝔻 (μ' i))
    (he : ∀ i, (μ' i).restrict {ζ | s₁ < ‖ζ‖} = (S.push i s₀ μ).restrict {ζ | s₁ < ‖ζ‖}) :
    (upperDensity S.carrier μ Λ < 1 ↔ ∀ i, upperDensity 𝔻 (μ' i) (S.pts i s₀ Λ) < 1) ∧
    (1 < lowerDensity S.carrier μ Λ ↔ ∀ i, 1 < lowerDensity 𝔻 (μ' i) (S.pts i s₀ Λ)) := sorry

end FRS.Density
