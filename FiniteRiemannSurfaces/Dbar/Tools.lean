/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Multiplier
public import FiniteRiemannSurfaces.Norms
public import FiniteRiemannSurfaces.Dbar.DiscForm

/-!
# Tools for Theorem 6 (blueprint M10)

Smooth radial cut-offs and elementary facts on lattice norms.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

/-! ### Radial cut-offs -/

/-- A smooth radial cut-off: `0` for `‖ζ‖ ≤ a`, `1` for `‖ζ‖ ≥ b`. -/
noncomputable def radCut (a b : ℝ) (ζ : ℂ) : ℝ :=
  Real.smoothTransition ((‖ζ‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

/-- The radial cut-off is smooth. -/
theorem contDiff_radCut (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun ζ ↦ (radCut a b ζ : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))

/-- The radial cut-off is at most one in modulus. -/
theorem norm_radCut_le (a b : ℝ) (ζ : ℂ) : ‖(radCut a b ζ : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, radCut, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The radial cut-off vanishes inside the radius `a`. -/
theorem radCut_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {ζ : ℂ} (h : ‖ζ‖ ≤ a) :
    radCut a b ζ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · exact sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) h 2)
  · exact sub_nonneg.2 (pow_le_pow_left₀ ha hab.le 2)

/-- The radial cut-off is one outside the radius `b`. -/
theorem radCut_eq_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {ζ : ℂ} (h : b ≤ ‖ζ‖) :
    radCut a b ζ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (sub_pos.2 (pow_lt_pow_left₀ hab ha two_ne_zero))]
  exact sub_le_sub_right (pow_le_pow_left₀ (ha.trans hab.le) h 2) _

/-- The `∂̄` of the radial cut-off is bounded. -/
theorem exists_norm_dbar_radCut_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ : ℂ, ‖dbar (fun z ↦ (radCut a b z : ℂ)) ζ‖ ≤ M := by
  have hc : Continuous (dbar fun z ↦ (radCut a b z : ℂ)) := by
    refine continuousOn_univ.1 (ContDiffOn.continuousOn (𝕜 := ℝ) (n := 0) ?_)
    exact AnalysisToolkit.contDiffOn_dbar (m := 0) isOpen_univ
      (contDiff_radCut a b).contDiffOn (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) b).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun ζ ↦ ?_⟩
  by_cases h : ζ ∈ closedBall (0 : ℂ) b
  · exact (hM ζ h).trans (le_max_left _ _)
  have hb : b < ‖ζ‖ := by simpa using h
  have e : (fun z ↦ (radCut a b z : ℂ)) =ᶠ[𝓝 ζ] fun _ ↦ 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hb] with z hz
    simp [radCut_eq_one ha hab hz.le]
  rw [AnalysisToolkit.dbar_congr e, AnalysisToolkit.dbar_const, norm_zero]
  exact le_max_right _ _

/-! ### Lattice norms -/

section Norm
variable {X : Type} [MeasurableSpace X] {V : Set X} {N : (X → ℂ) → ℝ≥0∞}

/-- The sum of two functions measurable on `V` is measurable on `V`. -/
theorem MeasOn.add {f g : X → ℂ} (hf : MeasOn V f) (hg : MeasOn V g) : MeasOn V (f + g) := by
  have h := Measurable.add hf hg
  rwa [← show V.indicator (f + g) = V.indicator f + V.indicator g from indicator_add' _ _ _] at h

/-- A multiple of a function measurable on `V` is measurable on `V`. -/
theorem MeasOn.const_smul {f : X → ℂ} (hf : MeasOn V f) (c : ℂ) : MeasOn V (c • f) := by
  have h := Measurable.const_smul hf c
  rwa [← show V.indicator (c • f) = c • V.indicator f from
    funext fun x ↦ by by_cases hx : x ∈ V <;> simp [hx]] at h

/-- The zero function is measurable on every set. -/
theorem measOn_zero : MeasOn V (0 : X → ℂ) := by
  have h : V.indicator (0 : X → ℂ) = 0 := indicator_zero _ _
  rw [MeasOn, h]
  exact measurable_const

/-- A finite sum of functions measurable on `V` is measurable on `V`. -/
theorem MeasOn.sum {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, MeasOn V (f i)) :
    MeasOn V (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact measOn_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The norm of zero vanishes. -/
theorem IsLatticeNorm.map_zero (hN : IsLatticeNorm V (MeasOn V) N) : N 0 = 0 := by
  have h := hN.smul_le 0 0 measOn_zero
  rw [zero_smul, eNorm_zero, zero_mul] at h
  exact nonpos_iff_eq_zero.1 h

/-- The triangle inequality for finite sums. -/
theorem IsLatticeNorm.sum_le (hN : IsLatticeNorm V (MeasOn V) N) {ι : Type} (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, MeasOn V (f i)) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hN.map_zero]
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self _ _)
    have h2 : ∀ i ∈ t, MeasOn V (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hN.add_le _ _ h1 (MeasOn.sum t h2)).trans (add_le_add le_rfl (ih h2))

/-- A bound `‖f‖ ≤ c ‖g‖` on `V` gives a bound of the norms. -/
theorem IsLatticeNorm.le_mul (hN : IsLatticeNorm V (MeasOn V) N) {f g : X → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hf : MeasOn V f) (hg : MeasOn V g) (h : ∀ x ∈ V, ‖f x‖ ≤ c * ‖g x‖) :
    N f ≤ ENNReal.ofReal c * N g := by
  refine (hN.mono f ((c : ℂ) • g) hf fun x hx ↦ ?_).trans ((hN.smul_le _ _ hg).trans_eq ?_)
  · rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
    exact h x hx
  · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc]

end Norm

/-! ### Measurability in a chart -/

section Chart
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]

omit [ChartedSpace ℂ X] in
/-- A function measurable on `V`, read in a chart on an open set which is mapped into `V`. -/
theorem measurable_indicator_comp_symm (e : OpenPartialHomeomorph X ℂ) {A : Set ℂ} {V : Set X}
    (hA : IsOpen A) (hAe : A ⊆ e.target) (hAV : MapsTo e.symm A V) {h : X → ℂ}
    (hh : MeasOn V h) : Measurable (A.indicator (h ∘ e.symm)) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : A = ∅ := eq_empty_of_forall_notMem fun z _ ↦ hX.false (e.symm z)
    simp only [this, indicator_empty]
    exact measurable_const
  have hm : Measurable (A.piecewise e.symm fun _ ↦ x₀) :=
    (e.continuousOn_symm.mono hAe).measurable_piecewise continuousOn_const hA.measurableSet
  have heq : A.indicator (h ∘ e.symm)
      = A.indicator (V.indicator h ∘ A.piecewise e.symm fun _ ↦ x₀) := by
    refine indicator_congr fun z hz ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, piecewise_eq_of_mem _ _ _ hz,
      indicator_of_mem (hAV hz)]
  rw [heq]
  exact (Measurable.comp hh hm).indicator hA.measurableSet

omit [ChartedSpace ℂ X] in
/-- A function continuous on an open set is measurable on every larger set. -/
theorem measOn_indicator {W V : Set X} (hW : IsOpen W) (hWV : W ⊆ V) {f : X → ℂ}
    (hf : ContinuousOn f W) : MeasOn V (W.indicator f) := by
  classical
  rw [MeasOn, indicator_indicator, inter_eq_right.2 hWV]
  exact hf.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const hW.measurableSet

omit [ChartedSpace ℂ X] in
/-- A function continuous on an open set is measurable on it. -/
theorem measOn_of_continuousOn {V : Set X} (hV : IsOpen V) {f : X → ℂ} (hf : ContinuousOn f V) :
    MeasOn V f := by
  classical
  exact hf.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const hV.measurableSet

end Chart

/-- Solutions of the equations `∂̄u = ω` add up, for finite sums. -/
theorem isDbarSol_sum {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {U : Set X} (hU : IsOpen U) {ι : Type} (s : Finset ι) {u : ι → X → ℂ} {ω : ι → Form01 X}
    (h : ∀ i ∈ s, IsDbarSol U (u i) (ω i)) : IsDbarSol U (∑ i ∈ s, u i) (∑ i ∈ s, ω i) := by
  classical
  induction s using Finset.induction with
  | empty => exact (isDbarSol_zero_iff hU).2 (mdifferentiableOn_const (c := (0 : ℂ)))
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end FRS
