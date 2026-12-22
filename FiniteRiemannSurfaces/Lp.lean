/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Main
public import FiniteRiemannSurfaces.LpNorm

/-!
# Theorems 16 and 17: the `L^p` norms (blueprint M16)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS

open Disc Density

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X)

def MemAp (S : Set X) (A : Measure X) (φ : X → ℝ) (p : ℝ) (f : X → ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S ∧ ∫⁻ z in S, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-φ z)) ∂A < ∞

def IsInterpolatingLp (S : Set X) (A : Measure X) (φ : X → ℝ) (p : ℝ) (Λ : Set X) : Prop :=
  ∀ v : X → ℂ, ∑' l : Λ, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l)) < ∞ →
    ∃ f, MemAp S A φ p f ∧ ∀ l ∈ Λ, f l = v l

/-- P1: the hypotheses of §4 give a bounded Laplacian. -/
theorem hasBoundedLaplacian_of_area {A ν : Measure X} (hA : IsHypArea S.carrier A) {ε M : ℝ≥0}
    (hε : 0 < ε)
    (h₁ : ε • A ≤ ν) (h₂ : ν ≤ M • A) : HasBoundedLaplacian S.carrier ν ∧
    HasBoundedLaplacian S.carrier (A + ν) := sorry

/-- P2: the norm of `S`. Without measurability `eLpNorm` is `∞`. -/
theorem lpNorm_rpow {A : Measure X} (φ : X → ℝ) {p : ℝ} (hp : 1 ≤ p) {f : X → ℂ} (hf : Measurable
    (S.carrier.indicator f))
    (hφ : ContinuousOn φ S.carrier) : lpNorm S.carrier (fun x ↦ φ x / p) A
    (ENNReal.ofReal p) f ^ p =
      ∫⁻ z in S.carrier, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-φ z)) ∂A := sorry

theorem isInterpolatingLp_iff {A : Measure X} {φ : X → ℝ} (hφ : ContinuousOn φ S.carrier) {p : ℝ}
    (hp : 1 ≤ p)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hc : Λ.Countable) : IsInterpolatingLp S.carrier A φ p Λ ↔
      IsInterpN S.carrier (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p)) Λ
        (lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)) := sorry
omit [CompactSpace X] [ConnectedSpace X] in
/-- P3: the constant of interpolation in the disc, from I1 and D6(a). -/
theorem isInterpN_disc_iff {Φ : ℂ → ℝ} (hΦ : ContinuousOn Φ 𝔻) {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (hc :
    Λ.Countable)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpN 𝔻 (lpNorm 𝔻 Φ dm1 p) Λ (lpNorm Λ Φ (cnt1 Λ) p) ↔ ∃ K, IsInterpWith p Φ Λ K := sorry

/-- **Theorem 17**, for smooth forms. -/
theorem theorem17 {A ν : Measure X} (hA : IsHypArea S.carrier A) {φ : X → ℝ}
    (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν) (h₂ : ν ≤
    M • A) {p : ℝ}
    (hp : 1 ≤ p) : ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn S.carrier →
      ∫⁻ x in S.carrier, η.length S.carrier x ^ p * ENNReal.ofReal (Real.exp (-φ x)) ∂A < ∞ →
      ∃ u : X → ℂ, IsSmoothOn S.carrier u ∧ IsDbarSol S.carrier u η ∧
        ∫⁻ x in S.carrier, ENNReal.ofReal (‖u x‖ ^ p * Real.exp (-φ x)) ∂A ≤
          C * ∫⁻ x in S.carrier, η.length S.carrier x ^ p * ENNReal.ofReal (Real.exp
          (-φ x)) ∂A := sorry

/-- **Theorem 16.** -/
theorem theorem16 {A ν : Measure X} (hA : IsHypArea S.carrier A) {φ : X → ℝ}
    (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν) (h₂ : ν ≤
    M • A) {p : ℝ}
    (hp : 1 ≤ p) {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ) :
    IsInterpolatingLp S.carrier A φ p Λ ↔ upperDensity S.carrier ν Λ < ENNReal.ofReal (1 / p) :=
    sorry

end FRS
