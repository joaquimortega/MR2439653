/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Metric

/-!
# The metric near the ends (blueprint M04)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The hyperbolic area of `S`. -/
def IsHypArea [MeasurableSpace X] (S : Set X) (A : Measure X) : Prop :=
  A Sᶜ = 0 ∧ ∀ e ∈ atlas ℂ X, (A.restrict e.source).map e =
    (volume.restrict (e.target ∩ e.symm ⁻¹' S)).withDensity fun ζ ↦ hypDensity S e (e.symm ζ) ^ 2

/-- The set `t < |ζ| < 1` of the collar `i`. -/
def FiniteSurface.funnel (S : FiniteSurface X) (i : Fin S.numEnds) (t : ℝ) : Set X :=
  {x ∈ (S.collar i).source | t < ‖S.collar i x‖ ∧ ‖S.collar i x‖ < 1}

/-- The complement of the funnels. -/
def FiniteSurface.core (S : FiniteSurface X) (t : ℝ) : Set X := S.carrier \ ⋃ i, S.funnel i t

/-- The area of the disc for the density `2 / (1 - |ζ|²)`. -/
noncomputable def areaDisc : Measure ℂ := (4 : NNReal) • hyperbolicArea

section Collar
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] (S : FiniteSurface X)
  (hc : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))
include hc hH

theorem FiniteSurface.localize (i : Fin S.numEnds) {s : ℝ} (hs : s < 1) :
    ∃ B ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ f, IsDisc S.carrier f → f 0 ∈ (S.collar i).source →
      1 - ‖S.collar i (f 0)‖ ^ 2 < δ → ∀ w, ‖w‖ ≤ s → f w ∈ (S.collar i).source ∧
        1 - ‖S.collar i (f w)‖ ^ 2 ≤ B * (1 - ‖S.collar i (f 0)‖ ^ 2) := sorry

theorem FiniteSurface.hypDensity_collar (i : Fin S.numEnds) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t,
      ENNReal.ofReal ((1 + ε)⁻¹ * (2 / (1 - ‖S.collar i x‖ ^ 2)))
          ≤ hypDensity S.carrier (S.collar i) x ∧
        hypDensity S.carrier (S.collar i) x
          ≤ ENNReal.ofReal ((1 + ε) * (2 / (1 - ‖S.collar i x‖ ^ 2))) := sorry

theorem FiniteSurface.hypEDist_collar (i : Fin S.numEnds) {R ε t₀ : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht₀ : t₀ < 1) :
    ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t,
      (∀ y, hypEDist S.carrier x y < ENNReal.ofReal R → y ∈ S.funnel i t₀ ∧
        ENNReal.ofReal (2 * hyperbolicDist (S.collar i x) (S.collar i y))
          ≤ ENNReal.ofReal (1 + ε) * hypEDist S.carrier x y) ∧
      ∀ ζ : ℂ, ‖ζ‖ < 1 → 2 * hyperbolicDist (S.collar i x) ζ < R →
        max t₀ (S.inner i) < ‖ζ‖ ∧ hypEDist S.carrier x ((S.collar i).symm ζ)
          ≤ ENNReal.ofReal ((1 + ε) * (2 * hyperbolicDist (S.collar i x) ζ)) := sorry

theorem FiniteSurface.isCompact_closedBall {z : X} (hz : z ∈ S.carrier) (R : ℝ) :
    IsCompact {w ∈ S.carrier | hypEDist S.carrier z w ≤ ENNReal.ofReal R} := sorry

theorem FiniteSurface.isCompact_core {t : ℝ} (ht : ∀ i, S.inner i < t) (h1 : t < 1) :
    IsCompact (S.core t) := sorry
theorem FiniteSurface.exists_subset_core {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier)
    {t₀ : ℝ} (ht₀ : t₀ < 1) : ∃ t ∈ Ioo t₀ 1, K ⊆ S.core t := sorry
theorem FiniteSurface.exists_uniform_discs :
    ∃ r₁ ∈ Ioc (0 : ℝ) 1, ∃ B ≥ (1 : ℝ), ∀ p ∈ S.carrier, ∃ h : ℂ → X, IsDisc S.carrier h ∧
      InjOn h (ball 0 1) ∧ h 0 = p ∧ ∀ q, hypEDist S.carrier p q < ENNReal.ofReal r₁ →
        ∃ b, h b = q ∧ ‖b‖ ≤ 1 / 2 ∧ ‖b‖ ≤ B * (hypEDist S.carrier p q).toReal := sorry
theorem FiniteSurface.hypDensity_collar_global (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) : ∃ k ≥ (1 : ℝ), ∀ x ∈ S.funnel i t,
      ENNReal.ofReal (k⁻¹ * (2 / (1 - ‖S.collar i x‖ ^ 2)))
          ≤ hypDensity S.carrier (S.collar i) x ∧
        hypDensity S.carrier (S.collar i) x
          ≤ ENNReal.ofReal (k * (2 / (1 - ‖S.collar i x‖ ^ 2))) := sorry
theorem FiniteSurface.hypEDist_funnel (i : Fin S.numEnds) {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ c > (0 : ℝ), ∀ x ∈ S.funnel i t, ∀ y ∈ S.funnel i t,
      ENNReal.ofReal (min 1 (c * hyperbolicDist (S.collar i x) (S.collar i y)))
          ≤ hypEDist S.carrier x y ∧
        (hyperbolicDist (S.collar i x) (S.collar i y) ≤ c → hypEDist S.carrier x y
          ≤ ENNReal.ofReal (c⁻¹ * hyperbolicDist (S.collar i x) (S.collar i y))) := sorry
theorem FiniteSurface.hypEDist_ends {i j : Fin S.numEnds} (hij : i ≠ j) {t t' : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) (ht' : t' ∈ Ioo (S.inner j) 1) :
    ∃ c > (0 : ℝ), ∀ x ∈ S.funnel i t, ∀ y ∈ S.funnel j t',
      ENNReal.ofReal c ≤ hypEDist S.carrier x y := sorry
theorem FiniteSurface.hypDisc_collar (i : Fin S.numEnds) {R ε t₀ : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht₀ : t₀ < 1) :
    ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t, ∀ r ∈ Ioc (0 : ℝ) R,
      hypDisc S.carrier x r ⊆ S.funnel i t₀ ∧
      {ζ : ℂ | ‖ζ‖ < 1 ∧ 2 * hyperbolicDist (S.collar i x) ζ < r / (1 + ε)}
        ⊆ S.collar i '' hypDisc S.carrier x r ∧
      S.collar i '' hypDisc S.carrier x r
        ⊆ {ζ : ℂ | ‖ζ‖ < 1 ∧ 2 * hyperbolicDist (S.collar i x) ζ < (1 + ε) * r} ∧
      {ζ : ℂ | ‖ζ‖ < 1 ∧ 2 * hyperbolicDist (S.collar i x) ζ < (1 + ε) * r}
        ⊆ {ζ : ℂ | max t₀ (S.inner i) < ‖ζ‖ ∧ ‖ζ‖ < 1} := sorry

theorem FiniteSurface.exists_dist_ratio {η : ℝ} (hη : 0 < η) :
    ∃ s < (1 : ℝ), ∀ i, S.inner i < s ∧ ∀ x ∈ S.funnel i s, ∀ y ∈ S.funnel i s,
      (hypEDist S.carrier x y ≤ 1 ∨ 2 * hyperbolicDist (S.collar i x) (S.collar i y) ≤ 1) →
      ENNReal.ofReal (2 * hyperbolicDist (S.collar i x) (S.collar i y))
          ≤ ENNReal.ofReal (1 + η) * hypEDist S.carrier x y ∧
        hypEDist S.carrier x y
          ≤ ENNReal.ofReal ((1 + η) * (2 * hyperbolicDist (S.collar i x) (S.collar i y))) := sorry

theorem FiniteSurface.exists_isCompact_iUnion_hypDisc {K : Set X} (hK : IsCompact K)
    (hKS : K ⊆ S.carrier) (R : ℝ) :
    ∃ K' ⊆ S.carrier, IsCompact K' ∧ ∀ z ∈ K, hypDisc S.carrier z R ⊆ K' := sorry

section
variable [MeasurableSpace X] [BorelSpace X] {A : Measure X}

omit hc hH in
theorem FiniteSurface.exists_isHypArea (hc : IsCompact (closure S.carrier)) :
    ∃ A : Measure X, IsHypArea S.carrier A := sorry

theorem FiniteSurface.area_collar (hA : IsHypArea S.carrier A) (i : Fin S.numEnds) {s : ℝ}
    (hs : s ∈ Ioo (S.inner i) 1) : ∃ B : NNReal, 1 ≤ B ∧
      B⁻¹ • areaDisc.restrict {ζ | s < ‖ζ‖} ≤ (A.restrict (S.funnel i s)).map (S.collar i) ∧
      (A.restrict (S.funnel i s)).map (S.collar i) ≤ B • areaDisc.restrict {ζ | s < ‖ζ‖} := sorry
theorem FiniteSurface.area_collar_ratio (hA : IsHypArea S.carrier A) (i : Fin S.numEnds)
    {η : NNReal} (hη : 0 < η) :
    ∃ s₁ ∈ Ioo (S.inner i) 1, ∀ s ∈ Ico s₁ 1,
      (1 + η)⁻¹ • areaDisc.restrict {ζ | s < ‖ζ‖} ≤ (A.restrict (S.funnel i s)).map (S.collar i) ∧
      (A.restrict (S.funnel i s)).map (S.collar i)
        ≤ (1 + η) • areaDisc.restrict {ζ | s < ‖ζ‖} := sorry

theorem FiniteSurface.area_hypDisc (hA : IsHypArea S.carrier A) {a : ℝ} (ha : 0 < a) :
    (∃ C : NNReal, ∀ z ∈ S.carrier, ∀ ρ ∈ Ioc (0 : ℝ) 1,
      A (hypDisc S.carrier z ρ) ≤ ENNReal.ofReal (C * ρ ^ 2)) ∧
    (∃ C : NNReal, ∀ z ∈ S.carrier, A (hypDisc S.carrier z a) ≤ C) ∧
      ∃ c : NNReal, 0 < c ∧ ∀ z ∈ S.carrier, c ≤ A (hypDisc S.carrier z a) := sorry
end
end Collar

end FRS
