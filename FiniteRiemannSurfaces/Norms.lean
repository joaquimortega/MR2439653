/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Defs

/-!
# Norms on functions, interpolation for a norm (blueprint M10, section Norms)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

def MeasOn (V : Set X) (f : X → ℂ) : Prop := Measurable (V.indicator f)

/-- What the proofs use of the norm; `P` is the class of admissible functions. -/
structure IsLatticeNorm (V : Set X) (P : (X → ℂ) → Prop) (N : (X → ℂ) → ℝ≥0∞) : Prop where
  mono : ∀ f g, P f → (∀ x ∈ V, ‖f x‖ ≤ ‖g x‖) → N f ≤ N g
  smul_le : ∀ (c : ℂ) f, P f → N (c • f) ≤ ‖c‖ₑ * N f
  add_le : ∀ f g, P f → P g → N (f + g) ≤ N f + N g
  fatou : ∀ (F : ℕ → X → ℂ) f, (∀ n, P (F n)) → P f →
    (∀ x ∈ V, Tendsto (F · x) atTop (𝓝 (f x))) → N f ≤ liminf (fun n ↦ N (F n)) atTop

structure IsWeightedNorm (V : Set X) (N : (X → ℂ) → ℝ≥0∞) : Prop
    extends IsLatticeNorm V (MeasOn V) N where
  finite_of_isCompact : ∀ K ⊆ V, IsCompact K → N (K.indicator 1) < ⊤
  exists_le : ∀ W ⊆ V, IsOpen W → ∀ K ⊆ W, IsCompact K → ∃ C : ℝ≥0, ∀ f,
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f W → ∀ x ∈ K, ‖f x‖ₑ ≤ C * N (W.indicator f)

/-- The norm of the data on `Λ`. -/
structure IsDataNorm (Λ : Set X) (D : (X → ℂ) → ℝ≥0∞) : Prop
    extends IsLatticeNorm Λ (fun _ ↦ True) D where
  finite_single : ∀ l ∈ Λ, D (indicator {l} 1) < ⊤
  exists_le : ∀ l ∈ Λ, ∃ C : ℝ≥0, ∀ v, ‖v l‖ₑ ≤ C * D v

section Countable
variable {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] {Λ : Set α} {m : Measure α}

/-- Every function is a.e. strongly measurable for a measure carried by a countable set. -/
theorem aestronglyMeasurable_of_countable (hΛ : Λ.Countable) (hm : m Λᶜ = 0) (v : α → ℂ) :
    AEStronglyMeasurable v m := by
  have h : Measurable (Λ.indicator v) := by
    intro s _
    have : Λ.indicator v ⁻¹' s = (Λ ∩ v ⁻¹' s) ∪ (Λᶜ ∩ {_x | (0 : ℂ) ∈ s}) := by
      ext x; by_cases hx : x ∈ Λ <;> simp [hx]
    rw [this]
    exact (hΛ.mono inter_subset_left).measurableSet.union
      (hΛ.measurableSet.compl.inter (MeasurableSet.const _))
  refine ⟨Λ.indicator v, h.stronglyMeasurable, ?_⟩
  filter_upwards [compl_mem_ae_iff.2 hm] with x hx
  rw [indicator_of_mem (by simpa using hx)]

end Countable

section Passage
variable {α : Type} {φ : α → ℝ}

theorem enorm_mul_exp (f : α → ℂ) (x : α) :
    ‖f x * ((Real.exp (-φ x) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) := by
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

variable [MeasurableSpace α] {V Λ : Set α} {m : Measure α}

theorem eLpNorm_top_eq_supNorm_of_countable [MeasurableSingletonClass α] (hΛ : Λ.Countable)
    (hm : m Λᶜ = 0) (hpos : ∀ l ∈ Λ, m {l} ≠ 0) (v : α → ℂ) :
    eLpNorm (fun x ↦ v x * ((Real.exp (-φ x) : ℝ) : ℂ)) ∞ m = supNorm Λ φ v := by
  have hv := aestronglyMeasurable_of_countable hΛ hm (fun x ↦ v x * ((Real.exp (-φ x) : ℝ) : ℂ))
  rw [eLpNorm_exponent_top hv]
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun l hl ↦ ?_)
  · filter_upwards [compl_mem_ae_iff.2 hm] with x hx
    rw [enorm_mul_exp]
    exact le_iSup₂ (f := fun z (_ : z ∈ Λ) ↦ ENNReal.ofReal (‖v z‖ * Real.exp (-φ z))) x
      (by simpa using hx)
  · rw [← enorm_mul_exp]
    by_contra hlt
    have := ae_le_eLpNormEssSup (f := fun x ↦ v x * ((Real.exp (-φ x) : ℝ) : ℂ)) (μ := m)
    exact hpos l hl (measure_mono_null (by simpa using hlt) (ae_iff.1 this))

theorem eLpNorm_top_eq_supNorm_of_isOpen [TopologicalSpace α] [OpensMeasurableSpace α]
    (hV : IsOpen V)
    (hφ : ContinuousOn φ V) (hm : m Vᶜ = 0) (hpos : ∀ U ⊆ V, IsOpen U → U.Nonempty → m U ≠ 0)
    {f : α → ℂ} (hf : ContinuousOn f V) :
    eLpNorm (fun x ↦ f x * ((Real.exp (-φ x) : ℝ) : ℂ)) ∞ m = supNorm V φ f := by
  have hg : ContinuousOn (fun x ↦ f x * ((Real.exp (-φ x) : ℝ) : ℂ)) V :=
    hf.mul (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hφ.neg))
  have hae : ∀ᵐ x ∂m, x ∈ V := by
    filter_upwards [compl_mem_ae_iff.2 hm] with x hx using by simpa using hx
  have hv : AEStronglyMeasurable (fun x ↦ f x * ((Real.exp (-φ x) : ℝ) : ℂ)) m := by
    classical
    refine ⟨V.indicator _, (hg.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const
      hV.measurableSet).stronglyMeasurable, ?_⟩
    filter_upwards [hae] with x hx
    simp [hx]
  rw [eLpNorm_exponent_top hv]
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun l hl ↦ ?_)
  · filter_upwards [hae] with x hx
    rw [enorm_mul_exp]
    exact le_iSup₂ (f := fun z (_ : z ∈ V) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx
  · rw [← enorm_mul_exp]
    by_contra hlt
    rw [not_le] at hlt
    have h := ae_le_eLpNormEssSup (f := fun x ↦ f x * ((Real.exp (-φ x) : ℝ) : ℂ)) (μ := m)
    refine hpos _ inter_subset_left (hg.eNorm.isOpen_inter_preimage hV isOpen_Ioi) ⟨l, hl, hlt⟩
      (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 h))
    simpa using hx.2

end Passage

theorem isWeightedNorm_supNorm {V : Set X} {φ : X → ℝ} (hV : IsOpen V) (hφ : ContinuousOn φ V) :
    IsWeightedNorm V (supNorm V φ) := sorry

theorem isDataNorm_supNorm (Λ : Set X) (φ : X → ℝ) : IsDataNorm Λ (supNorm Λ φ) := sorry

/-- Interpolation for a norm. -/
def IsInterpN (V : Set X) (N : (X → ℂ) → ℝ≥0∞) (Λ : Set X) (D : (X → ℂ) → ℝ≥0∞) : Prop :=
  ∀ v : X → ℂ, D (Λ.indicator v) < ⊤ →
    ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ N (V.indicator f) < ⊤ ∧ ∀ l ∈ Λ, f l = v l

theorem isInterpN_supNorm_iff {V Λ : Set X} {φ : X → ℝ} (hΛ : Λ ⊆ V) :
    IsInterpN V (supNorm V φ) Λ (supNorm Λ φ) ↔ IsInterpolating V φ Λ := sorry

/-- I1: the constant of interpolation. -/
theorem IsInterpN.exists_const {V Λ Λ₀ : Set X} (hV : IsOpen V) {N D : (X → ℂ) → ℝ≥0∞}
    (hN : IsWeightedNorm V N) (hD : IsDataNorm Λ₀ D) (h₀ : Λ ⊆ Λ₀) (hΛ : Λ ⊆ V)
    (h : IsInterpN V N Λ D) : ∃ K : ℝ≥0, ∀ v : X → ℂ, D (Λ.indicator v) < ⊤ →
      ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ (∀ l ∈ Λ, f l = v l) ∧
        N (V.indicator f) ≤ K * D (Λ.indicator v) := sorry

end FRS
