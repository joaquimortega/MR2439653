/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Multiplier
public import FiniteRiemannSurfaces.Norms

/-!
# Theorem 6: weighted estimates for `∂̄` on the surface (blueprint M10)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- Conclusion of Theorem 6, for smooth forms. -/
def HasDbarSup (V : Set X) (φ : X → ℝ) (C : ℝ) : Prop :=
  ∀ η : Form01 X, η.IsSmoothOn V → ∀ B : ℝ, 0 ≤ B →
    (∀ x ∈ V, η.length V x ≤ ENNReal.ofReal (B * Real.exp (φ x))) →
    ∃ u : X → ℂ, IsSmoothOn V u ∧ IsDbarSol V u η ∧ ∀ x ∈ V, ‖u x‖ ≤ C * B * Real.exp (φ x)

noncomputable def Form01.lengthC (V : Set X) (η : Form01 X) (x : X) : ℂ :=
  ((η.length V x).toReal : ℂ)

/-- Theorem 6 (sup norm) and Theorem 17 (`L^p`) in one statement. -/
def HasDbarN (V : Set X) (N : (X → ℂ) → ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ η : Form01 X, η.IsSmoothOn V → N (η.lengthC V) < ⊤ →
    ∃ u : X → ℂ, IsSmoothOn V u ∧ IsDbarSol V u η ∧ N u ≤ C * N (η.lengthC V)

def CompareNorm (S : FiniteSurface X) (i : Fin S.numEnds) (N : (X → ℂ) → ℝ≥0∞)
    (N' : (ℂ → ℂ) → ℝ≥0∞) : Prop :=
  ∀ t ∈ Ioo (S.inner i) 1, ∃ k : ℝ≥0, ∀ f : X → ℂ, MeasOn S.carrier f →
    (∀ x ∈ S.carrier, x ∉ S.funnel i t → f x = 0) →
    N' (indicator {ζ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} (f ∘ (S.collar i).symm)) ≤ k * N f ∧
    N f ≤ k * N' (indicator {ζ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} (f ∘ (S.collar i).symm))

/-- Data with support in `K` are reduced to bounded data. Trivial for the sup norm. -/
def CoreReduction (V : Set X) (N : (X → ℂ) → ℝ≥0∞) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ K' ⊆ V, IsCompact K' ∧ ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn V →
    (∀ x ∈ V, x ∉ K → η.length V x = 0) → N (η.lengthC V) < ⊤ →
    ∃ (v : X → ℂ) (η' : Form01 X), IsSmoothOn V v ∧ η'.IsSmoothOn V ∧ N v ≤ C * N (η.lengthC V) ∧
      (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ V,
        η.coeff e x = dbar (v ∘ e.symm) (e x) + η'.coeff e x) ∧
      (∀ x ∈ V, x ∉ K' → η'.length V x = 0) ∧ ∀ x ∈ V, η'.length V x ≤ C * N (η.lengthC V)

def HasFiniteMultiplier (V : Set X) (N : (X → ℂ) → ℝ≥0∞) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ N f < ⊤ ∧ ∀ x ∈ K, f x ≠ 0

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-- **Theorem 6** for a norm. -/
theorem theorem6N (hc : IsCompact (closure S.carrier)) (hf : HasFunction (closure S.carrier))
    (hd : HasCompactDbar S.carrier) {N : (X → ℂ) → ℝ≥0∞} {N' : Fin S.numEnds → (ℂ → ℂ) → ℝ≥0∞}
    (hN : IsWeightedNorm S.carrier N) (hN' : ∀ i, IsWeightedNorm (ball 0 1) (N' i))
    (hcmp : ∀ i, CompareNorm S i N (N' i)) (hdisc : ∀ i, ∃ C, HasDbarN (ball 0 1) (N' i) C)
    (hcore : CoreReduction S.carrier N) (hm : HasFiniteMultiplier S.carrier N) :
    ∃ C, HasDbarN S.carrier N C := sorry

theorem coreReduction_supNorm {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    (hc : IsCompact (closure V)) (hφ : ContinuousOn φ V) :
    CoreReduction V (supNorm V φ) := sorry

/-- **Theorem 6.** -/
theorem theorem6 (h : IsGoodPair S φ μ) : ∃ C : ℝ, 0 < C ∧ HasDbarSup S.carrier φ C := sorry

theorem HasDbarSup.exists_holomorphic {V : Set X} (hV : IsOpen V) {C : ℝ} (h : HasDbarSup V φ C)
    {p : X → ℂ} (hp : IsSmoothOn V p) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ V, (Form01.dbar p).length V x ≤ ENNReal.ofReal (B * Real.exp (φ x))) :
    ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧
      ∀ x ∈ V, ‖f x - p x‖ ≤ C * B * Real.exp (φ x) := sorry

end FRS
