/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Dbar

/-!
# Uniqueness sets, weak limits and sampling: Lemma 10, Theorems 13 and 9 (blueprint M12)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

def IsUniquenessSet (V : Set X) (φ : X → ℝ) (Λ : Set X) : Prop :=
  ∀ f, MemA V φ f → (∀ l ∈ Λ, f l = 0) → ∀ x ∈ V, f x = 0

/-- A zoom at the points `z n`: charts onto discs of radius `r n → 1`, centred at `z n`, which
contain every fixed hyperbolic disc in the end. -/
structure IsZoom (V : Set X) (z : ℕ → X) (r : ℕ → ℝ) (e : ℕ → OpenPartialHomeomorph X ℂ) :
    Prop where
  mem_Ioc : ∀ n, r n ∈ Ioc (0 : ℝ) 1
  tendsto_radius : Tendsto r atTop (𝓝 1)
  mem_maximalAtlas : ∀ n, e n ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X
  source_subset : ∀ n, (e n).source ⊆ V
  target_eq : ∀ n, (e n).target = ball 0 (r n)
  mem_source : ∀ n, z n ∈ (e n).source
  apply_eq : ∀ n, e n (z n) = 0
  hypDisc_subset : ∀ R : ℝ, ∀ᶠ n in atTop, hypDisc V (z n) R ⊆ (e n).source

def Escapes (V : Set X) (z : ℕ → X) : Prop :=
  (∀ n, z n ∈ V) ∧ ∀ K ⊆ V, IsCompact K → ∀ᶠ n in atTop, z n ∉ K

/-- Vague convergence on the unit disc. -/
def VagueDisc (ν : ℕ → Measure ℂ) (ν' : Measure ℂ) : Prop :=
  ∀ χ : ℂ → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ ball 0 1 →
    Tendsto (fun n ↦ ∫ ζ, χ ζ ∂ν n) atTop (𝓝 (∫ ζ, χ ζ ∂ν'))

/-- Definitions 11 and 12: `(𝔻, φ', Λ') ∈ W(V, φ, Λ)`. -/
def IsWeakLimit (V : Set X) (μ : Measure X) (Λ : Set X) (φ' : ℂ → ℝ) (Λ' : Set ℂ) : Prop :=
  Λ' ⊆ ball 0 1 ∧ (∀ s < (1 : ℝ), (Λ' ∩ closedBall 0 s).Finite) ∧
  ∃ (z : ℕ → X) (r : ℕ → ℝ) (e : ℕ → OpenPartialHomeomorph X ℂ) (μ' : Measure ℂ),
    Escapes V z ∧ IsZoom V z r e ∧ IsSubharmonicWeight (ball 0 1) φ' μ' ∧
    VagueDisc (fun n ↦ (μ.restrict (e n).source).map (e n)) μ' ∧
    VagueDisc (fun n ↦ Measure.count.restrict (e n '' (Λ ∩ (e n).source)))
      (Measure.count.restrict Λ')

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-- **Lemma 10**, corrected. -/
theorem lemma10 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hf : ∀ K ⊆ S.carrier, IsCompact K → (Λ ∩ K).Finite) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsUniquenessSet S.carrier φ Λ ↔
      ∃ i, IsUniquenessSet (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) := sorry

/-- **Theorem 13.** -/
theorem theorem13 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) :
    IsSampling S.carrier φ Λ ↔ IsUniquenessSet S.carrier φ Λ ∧
      ∀ φ' Λ', IsWeakLimit S.carrier μ Λ φ' Λ' → IsUniquenessSet (ball 0 1) φ' Λ' := sorry

/-- **Lemma 14.** -/
theorem lemma14 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i))
    (φ₀ : ℂ → ℝ) (Λ₀ : Set ℂ) :
    IsWeakLimit S.carrier μ Λ φ₀ Λ₀ ↔
      ∃ i, IsWeakLimit (ball 0 1) (μ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) φ₀ Λ₀ := sorry

/-- The repair: a sampling set is a uniqueness set for every funnel. -/
theorem eq_zero_of_isSampling (h : IsGoodPair S φ μ) (hΛ : IsSampling S.carrier φ Λ)
    (i : Fin S.numEnds) {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) {f : X → ℂ}
    (hf : MemA (S.funnel i t) φ f) (h0 : ∀ l ∈ Λ ∩ S.funnel i t, f l = 0) :
    ∀ x ∈ S.funnel i t, f x = 0 := sorry

/-- **Theorem 9.** -/
theorem theorem9 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsSampling S.carrier φ Λ ↔
      ∀ i, IsSampling (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) := sorry

end FRS
