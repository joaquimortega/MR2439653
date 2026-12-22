/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Interpolation
public import FiniteRiemannSurfaces.Disc.Necessity

/-!
# The `L^p` norms (blueprint M10, D6 and M11)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-- `σ` is comparable to Lebesgue measure in the charts, on compact sets. -/
def IsLocallyLebesgue (V : Set X) (σ : Measure X) : Prop :=
  ∀ e ∈ atlas ℂ X, ∀ L ⊆ e.target ∩ e.symm ⁻¹' V, IsCompact L → ∃ k : ℝ≥0, 1 ≤ k ∧
    k⁻¹ • volume.restrict L ≤ ((σ.restrict e.source).map e).restrict L ∧
    ((σ.restrict e.source).map e).restrict L ≤ k • volume.restrict L

noncomputable def lpNorm (V : Set X) (w : X → ℝ) (σ : Measure X) (p : ℝ≥0∞) (f : X → ℂ) : ℝ≥0∞ :=
  eLpNorm (V.indicator fun x ↦ f x * (Real.exp (-w x) : ℝ)) p σ

theorem isWeightedNorm_lpNorm {V : Set X} (hV : IsOpen V) {w : X → ℝ} (hw : ContinuousOn w V)
    {σ : Measure X} (hσ : IsLocallyLebesgue V σ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsWeightedNorm V (lpNorm V w σ p) := sorry

theorem lpNorm_eq {V : Set X} (hV : MeasurableSet V) {w : X → ℝ} {σ : Measure X} (hσ : σ Vᶜ = 0)
    (p : ℝ≥0∞) (f : X → ℂ) :
    lpNorm V w σ p f = eLpNorm (fun x ↦ f x * ((Real.exp (-w x) : ℝ) : ℂ)) p σ := sorry

theorem isLocallyLebesgue_dm1 : IsLocallyLebesgue Disc.𝔻 Disc.dm1 := sorry

theorem isDataNorm_eLpNorm [MeasurableSingletonClass X] {Λ : Set X} (hΛ : Λ.Countable)
    {m : Measure X} (hm : m Λᶜ = 0) (h0 : ∀ l ∈ Λ, m {l} ≠ 0 ∧ m {l} ≠ ⊤) (w : X → ℝ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    IsDataNorm Λ fun v ↦ eLpNorm (fun x ↦ v x * ((Real.exp (-w x) : ℝ) : ℂ)) p m := sorry

theorem coreReduction_lpNorm {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    (hc : IsCompact (closure V)) {w : X → ℝ} (hw : ContinuousOn w V)
    {σ : Measure X} (hσ : IsLocallyLebesgue V σ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    CoreReduction V (lpNorm V w σ p) := sorry

end FRS
