/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Basic
public import FiniteRiemannSurfaces.Green
public import FiniteRiemannSurfaces.Extension

/-!
# Densities on the surface: local conditions near the ends, and the facts used (blueprint M14)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

noncomputable def _root_.FRS.FiniteSurface.pts (S : FiniteSurface X) (i : Fin S.numEnds) (s : ℝ)
    (Λ : Set X) : Set ℂ :=
  S.collar i '' (Λ ∩ S.funnel i s)

noncomputable def _root_.FRS.FiniteSurface.push (S : FiniteSurface X) (i : Fin S.numEnds) (s : ℝ)
    (μ : Measure X) : Measure ℂ := (μ.restrict (S.funnel i s)).map (S.collar i)

/-- Local conditions near the end. -/
def LCp (R ε s : ℝ) (Λ : Set ℂ) (μ : Measure ℂ) : Prop := ∀ ζ : ℂ, s < ‖ζ‖ → ‖ζ‖ < 1 →
  discSum R Λ ζ ≤ ENNReal.ofReal (1 - ε) * discMass R μ ζ

def LCm (R ε s : ℝ) (Λ : Set ℂ) (μ : Measure ℂ) : Prop := ∀ ζ : ℂ, s < ‖ζ‖ → ‖ζ‖ < 1 →
  ENNReal.ofReal (1 + ε) * discMass R μ ζ ≤ discSum R Λ ζ

noncomputable def P (S : FiniteSurface X) (r : ℝ) (z w : X) : ℝ := green (hypDisc S.carrier z r) z w

noncomputable def dS (S : FiniteSurface X) (p q : X) : ℝ := (hypEDist S.carrier p q).toReal

/-- the part of the disc where the averaging fails -/
def bad (S : FiniteSurface X) (s a r : ℝ) (z : X) : Set X :=
  {w ∈ S.carrier | w ∈ S.core s ∨ dS S z w < a ∨ (r - a ≤ dS S z w ∧ dS S z w < r)}

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

section Needs
include hS hH

theorem N1 : (∀ p ∈ S.carrier, ∀ q ∈ S.carrier, hypEDist S.carrier p q ≠ ∞) ∧
    ContinuousOn (fun x : X × X ↦ dS S x.1 x.2) (S.carrier ×ˢ S.carrier) ∧
    ∀ p q x, hypEDist S.carrier p x ≤ hypEDist S.carrier p q + hypEDist S.carrier q x := sorry

theorem N2 {p q : X} (hp : p ∈ S.carrier) (hq : q ∈ S.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) S.carrier ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = 0 → t n = 1 →
        ∑ k ∈ Finset.range n, dS S (γ (t k)) (γ (t (k + 1))) ≤ dS S p q + ε := sorry

theorem N3 {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier) (r : ℝ) :
    ∃ L ⊆ S.carrier, IsCompact L ∧ ∀ z ∈ K, hypDisc S.carrier z r ⊆ L := sorry

theorem N4 {η : ℝ} (hη : 0 < η) : ∃ s < (1 : ℝ), ∀ i, ∀ p ∈ S.funnel i s, ∀ q ∈ S.funnel i s,
    (dS S p q ≤ 1 ∨ dd (S.collar i p) (S.collar i q) ≤ 1) →
      dd (S.collar i p) (S.collar i q) ≤ (1 + η) * dS S p q ∧
      dS S p q ≤ (1 + η) * dd (S.collar i p) (S.collar i q) := sorry

theorem N5 {A : Measure X} (hA : IsHypArea S.carrier A) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ :
    s₀ < 1) :
    ∃ B ≥ (1 : ℝ≥0), ∀ i, B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A ∧
      S.push i s₀ A ≤ B • areaDisc.restrict {ζ | s₀ < ‖ζ‖} := sorry

/-- from M08, E3' -/
theorem N5_mu {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ) {s₀ : ℝ} (h₀ : ∀ i,
    S.inner i < s₀) (h₁ : s₀ < 1) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ i, c • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ μ ∧
      S.push i s₀ μ ≤ C • areaDisc.restrict {ζ | s₀ < ‖ζ‖} := sorry

theorem N5_ratio {A : Measure X} (hA : IsHypArea S.carrier A) {η : ℝ≥0} (hη : 0 < η) : ∃ s < (1 :
    ℝ), ∀ i,
    (1 + η)⁻¹ • areaDisc.restrict {ζ | s < ‖ζ‖} ≤ S.push i s A ∧
      S.push i s A ≤ (1 + η) • areaDisc.restrict {ζ | s < ‖ζ‖} := sorry

theorem N6 {A : Measure X} (hA : IsHypArea S.carrier A) {a : ℝ} (ha : 0 < a) : ∃ B ≥ (1 : ℝ≥0),
    ∀ z ∈ S.carrier, (B : ℝ≥0∞)⁻¹ ≤ A (hypDisc S.carrier z a) ∧ A (hypDisc S.carrier z a) ≤ B :=
    sorry

theorem G1 {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V) :
    (∀ w ≠ z, 0 ≤ green V z w) ∧ (∀ w ∉ V, green V z w = 0) ∧
      ∀ V', IsOpen V' → V ⊆ V' → V' ⊆ S.carrier → ∀ w ≠ z, green V z w ≤ green V' z w := sorry

theorem G1_bound {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ w ∈ S.carrier, ε ≤ dS S z w →
    green S.carrier z w ≤ C := sorry

theorem G2 {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V) (i :
    Fin S.numEnds) :
    InnerProductSpace.HarmonicOnNhd (green V z ∘ (S.collar i).symm)
      ((S.collar i).target ∩ (S.collar i).symm ⁻¹' (V \ {z})) ∧
    ∀ a ρ, 0 < ρ → closedBall a ρ ⊆ {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1} →
      (∀ ζ ∈ closedBall a ρ, (S.collar i).symm ζ ≠ z) →
      green V z ((S.collar i).symm a) ≤ Real.circleAverage (green V z ∘ (S.collar i).symm) a ρ :=
      sorry

theorem G3 {V : Set X} (hV : IsOpen V) (hVS : closure V ⊆ S.carrier) {z : X} (hz : z ∈ V) (i :
    Fin S.numEnds)
    {E : ℂ → ℝ} (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hc : HasCompactSupport E)
    (hs : tsupport E ⊆ {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1}) :
    ((∀ ζ, 0 ≤ E ζ) → -∫ ζ, green V z ((S.collar i).symm ζ) * Laplacian.laplacian E ζ ≤
      2 * Real.pi * (S.collar i).source.indicator (E ∘ S.collar i) z) ∧
    (tsupport E ⊆ S.collar i '' ((S.collar i).source ∩ V) →
      -∫ ζ, green V z ((S.collar i).symm ζ) * Laplacian.laplacian E ζ =
        2 * Real.pi * (S.collar i).source.indicator (E ∘ S.collar i) z) := sorry

theorem G4 {A : Measure X} (hA : IsHypArea S.carrier A) :
    (∀ K ⊆ S.carrier, IsCompact K → ∃ C : ℝ≥0, ∀ z ∈ S.carrier,
      ∫⁻ w in K, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C) ∧
    ∀ a : ℝ, ∃ C : ℝ≥0, ∀ z ∈ S.carrier,
      ∫⁻ w in hypDisc S.carrier z a, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C := sorry

theorem G5 {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier) : ∃ κ > (0 : ℝ), ∃ r₁ : ℝ, ∀ r ≥ r₁,
    ∀ z ∈ K, ∀ w ∈ K, z ≠ w → κ ≤ P S r z w := sorry

theorem G6 (i : Fin S.numEnds) {ζ : ℂ} {R : ℝ} (hζ : ζ ∈ 𝔻) (hR : 0 < R)
    (hsub : ∀ w ∈ 𝔻, dd ζ w < R → S.inner i < ‖w‖) {w : ℂ} (hw : w ∈ 𝔻) (hwR : dd ζ w < R) (hne :
    w ≠ ζ) :
    green ((S.collar i).symm '' {w ∈ 𝔻 | dd ζ w < R}) ((S.collar i).symm ζ) ((S.collar i).symm w) =
      gR R (dd ζ w) := sorry
end Needs

end FRS.Density
