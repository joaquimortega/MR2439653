/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.Basic

/-!
# Distances in the ends (blueprint M14, part A)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

section PartA
include hS hH

theorem A1 (i : Fin S.numEnds) {s : ℝ} (hs : S.inner i < s) (hs' : s < 1) {p x : X} (hp :
    p ∈ S.funnel i s)
    (hx : x ∈ S.carrier \ S.funnel i s) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ (S.collar i).source, ‖S.collar i u‖ = s ∧ dS S p u + dS S u x ≤ dS S p x + ε := sorry

theorem A2 {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤
    1 / 4) :
    ∃ C : ℝ, ∀ i, ∀ p ∈ S.funnel i s₀, ∀ q ∈ S.funnel i s₀,
      (1 - η) * dd (S.collar i p) (S.collar i q) - C ≤ dS S p q ∧
      dS S p q ≤ (1 + η) * dd (S.collar i p) (S.collar i q) + C := sorry

theorem A3 {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤
    1 / 4) :
    ∃ C : ℝ, ∀ i, ∀ z ∈ S.carrier \ S.funnel i s₀, ∃ b ≥ (0 : ℝ), ∀ x ∈ S.funnel i s₀,
      b + (1 - η) * dd 0 (S.collar i x) - C ≤ dS S z x ∧
      dS S z x ≤ b + (1 + η) * dd 0 (S.collar i x) + C := sorry

theorem A4 {R η : ℝ} (hR : 1 ≤ R) (hη : 0 < η) (hη' : η ≤ 1) : ∃ s < (1 : ℝ), ∀ i,
    ∀ p ∈ S.funnel i s,
    (∀ w ∈ 𝔻, dd (S.collar i p) w < R / (1 + η) → w ∈ S.collar i ''
    ((S.collar i).source ∩ hypDisc S.carrier p R)) ∧
    ∀ q ∈ hypDisc S.carrier p R, q ∈ (S.collar i).source ∧ dd (S.collar i p) (S.collar i q) <
    (1 + η) * R := sorry

theorem A5 {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ) :
    (∀ a : ℝ, ∃ N : ℕ, ∀ z ∈ S.carrier, (Λ ∩ hypDisc S.carrier z a).encard ≤ N) ∧
    ∀ s₀ < (1 : ℝ), (∀ i, S.inner i < s₀) → ∃ δ > (0 : ℝ), ∀ i, ∀ a ∈ S.pts i s₀ Λ,
    ∀ b ∈ S.pts i s₀ Λ,
      a ≠ b → δ ≤ dd a b := sorry
end PartA

end FRS.Density
