/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.WeakDbar
public import AnalysisToolkit.Complex.Wirtinger.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.RingTheory.Complex

/-!
# The weak `∂̄` equation: gluing and holomorphic change of variables (M01, Lemmas 6 and 7)
-/

@[expose] public section

open Set Function MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ComplexConjugate

namespace FRS

/-- A locally integrable function times a continuous function with compact support is
integrable. -/
private theorem integrable_mul_of_tsupport {Ω : Set ℂ} {u a : ℂ → ℂ}
    (hu : LocallyIntegrableOn u Ω) (ha : Continuous a) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ Ω) : Integrable fun z ↦ u z * a z := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport a) fun z hz ↦ ?_).1
    ((hu.integrableOn_compact_subset hs hc).mul_continuousOn ha.continuousOn hc)
  exact subset_tsupport a (right_ne_zero_of_mul hz)

/-- **Gluing.** A weak solution on two open sets is a weak solution on their union. -/
theorem isWeakDbarSol_union {Ω₁ Ω₂ : Set ℂ} {u g : ℂ → ℂ} (h₁o : IsOpen Ω₁) (h₂o : IsOpen Ω₂)
    (hu : LocallyIntegrableOn u (Ω₁ ∪ Ω₂)) (hg : LocallyIntegrableOn g (Ω₁ ∪ Ω₂))
    (h₁ : IsWeakDbarSol Ω₁ u g) (h₂ : IsWeakDbarSol Ω₂ u g) :
    IsWeakDbarSol (Ω₁ ∪ Ω₂) u g := by
  refine ⟨hu, hg, fun α hα hc hs ↦ ?_⟩
  have hU : ∀ i, IsOpen (![Ω₁, Ω₂] i) := Fin.forall_fin_two.2 ⟨h₁o, h₂o⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_tsupport α)
    ![Ω₁, Ω₂] hU (hs.trans (by
      rintro x (hx | hx)
      · exact mem_iUnion.2 ⟨0, hx⟩
      · exact mem_iUnion.2 ⟨1, hx⟩))
  set β : Fin 2 → ℂ → ℂ := fun i z ↦ (ρ i z : ℂ) * α z with hβ
  have hβs (i) : ContDiff ℝ (⊤ : ℕ∞) (β i) :=
    (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.1 (ρ i).contMDiff)).mul hα
  have hβc (i) : HasCompactSupport (β i) := hc.mul_left
  have hβα (i) : tsupport (β i) ⊆ tsupport α := tsupport_mul_subset_right
  have hβΩ (i) : tsupport (β i) ⊆ ![Ω₁, Ω₂] i := by
    refine Subset.trans ?_ (hρ i)
    refine closure_mono fun z hz h ↦ hz ?_
    simp [hβ, h]
  have hsum : α = β 0 + β 1 := by
    funext z
    by_cases hz : z ∈ tsupport α
    · have h := ρ.sum_eq_one hz
      rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two] at h
      simp only [hβ, Pi.add_apply, ← add_mul, ← Complex.ofReal_add, h, Complex.ofReal_one,
        one_mul]
    · simp [hβ, image_eq_zero_of_notMem_tsupport hz]
  have hd (i) : Differentiable ℝ (β i) := (hβs i).differentiable (by simp)
  have hda : dbar α = fun z ↦ dbar (β 0) z + dbar (β 1) z := by
    funext z
    conv_lhs => rw [hsum]
    exact dbar_add (hd 0 z) (hd 1 z)
  have hiu (i) : Integrable fun z ↦ u z * dbar (β i) z :=
    integrable_mul_of_tsupport hu (continuous_dbar ((hβs i).of_le (by exact_mod_cast le_top)))
      (hasCompactSupport_dbar (hβc i)) ((tsupport_dbar_subset _).trans ((hβα i).trans hs))
  have hig (i) : Integrable fun z ↦ g z * β i z :=
    integrable_mul_of_tsupport hg (hβs i).continuous (hβc i) ((hβα i).trans hs)
  have e₁ := h₁.2.2 _ (hβs 0) (hβc 0) (hβΩ 0)
  have e₂ := h₂.2.2 _ (hβs 1) (hβc 1) (hβΩ 1)
  have hga : ∫ z, g z * α z = (∫ z, g z * β 0 z) + ∫ z, g z * β 1 z := by
    rw [← integral_add (hig 0) (hig 1)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    change g z * α z = g z * β 0 z + g z * β 1 z
    conv_lhs => rw [hsum]
    exact mul_add _ _ _
  simp only [hda, mul_add]
  rw [integral_add (hiu 0) (hiu 1), e₁, e₂, hga, neg_add]

/-- The real Jacobian determinant of a holomorphic function is `‖φ'‖²`. -/
private theorem abs_det_restrictScalars (c : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det| = ‖c‖ ^ 2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det
      = Complex.normSq c := by
    change LinearMap.det ((LinearMap.toSpanSingleton ℂ ℂ c).restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_ring]
    simp
  rw [h, abs_of_nonneg (Complex.normSq_nonneg c), Complex.normSq_eq_norm_sq]

/-- A smooth function on an open set that vanishes off a compact subset, extended by zero. -/
theorem contDiff_indicator_of_eq_zero {n : WithTop ℕ∞} {a : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (ha : ContDiffOn ℝ n a Ω) {L : Set ℂ} (hL : IsCompact L) (hLΩ : L ⊆ Ω)
    (h0 : ∀ z ∈ Ω, z ∉ L → a z = 0) :
    ContDiff ℝ n (Ω.indicator a) ∧ tsupport (Ω.indicator a) ⊆ L := by
  have hs : ∀ z ∉ L, Ω.indicator a z = 0 := fun z hz ↦ by
    by_cases h : z ∈ Ω
    · rw [indicator_of_mem h, h0 z h hz]
    · exact indicator_of_notMem h _
  refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz (hs z h)) hL.isClosed⟩
  by_cases hz : z ∈ L
  · refine ((ha z (hLΩ hz)).contDiffAt (hΩ.mem_nhds (hLΩ hz))).congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds (hLΩ hz)] with y hy using indicator_of_mem hy _
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hz] with y hy using hs y hy

/-- **Change of variables.** The weak equation is invariant under biholomorphic maps. -/
theorem isWeakDbarSol_comp {φ : OpenPartialHomeomorph ℂ ℂ}
    (hφ : DifferentiableOn ℂ φ φ.source) (hψ : DifferentiableOn ℂ φ.symm φ.target)
    {v g : ℂ → ℂ} (hv : ContinuousOn v φ.target) (h : IsWeakDbarSol φ.target v g)
    (hg : LocallyIntegrableOn (fun z ↦ g (φ z) * conj (deriv φ z)) φ.source) :
    IsWeakDbarSol φ.source (v ∘ φ) (fun z ↦ g (φ z) * conj (deriv φ z)) := by
  refine ⟨(hv.comp φ.continuousOn φ.mapsTo).locallyIntegrableOn φ.open_source.measurableSet, hg,
    fun α hα hc hs ↦ ?_⟩
  have hψ' : DifferentiableOn ℂ (deriv φ.symm) φ.target := hψ.deriv φ.open_target
  set a : ℂ → ℂ := fun w ↦ α (φ.symm w) * deriv φ.symm w with ha
  have has : ContDiffOn ℝ (⊤ : ℕ∞) a φ.target :=
    (hα.comp_contDiffOn ((hψ.contDiffOn φ.open_target).restrict_scalars ℝ)).mul
      ((hψ'.contDiffOn φ.open_target).restrict_scalars ℝ)
  have hL : IsCompact (φ '' tsupport α) := hc.image_of_continuousOn (φ.continuousOn.mono hs)
  have hLt : φ '' tsupport α ⊆ φ.target := (image_mono hs).trans φ.mapsTo.image_subset
  obtain ⟨hβ, hβs⟩ := contDiff_indicator_of_eq_zero φ.open_target has hL hLt fun w hw hwL ↦ by
    have : φ.symm w ∉ tsupport α := fun h ↦ hwL ⟨_, h, φ.right_inv hw⟩
    simp [ha, image_eq_zero_of_notMem_tsupport this]
  set β := φ.target.indicator a with hβdef
  have key := h.2.2 β hβ (hL.of_isClosed_subset (isClosed_tsupport β) hβs) (hβs.trans hLt)
  -- the two integrals over the target, moved to the source
  have hcv (G : ℂ → ℂ) (hG : ∀ w ∉ φ.target, G w = 0) :
      ∫ w, G w = ∫ z in φ.source, ‖deriv φ z‖ ^ 2 • G (φ z) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hG, ← φ.image_source_eq_target,
      integral_image_eq_integral_abs_det_fderiv_smul volume φ.open_source.measurableSet
        (f' := fun z ↦ (ContinuousLinearMap.toSpanSingleton ℂ (deriv φ z)).restrictScalars ℝ)
        (fun z hz ↦ ((hφ.differentiableAt (φ.open_source.mem_nhds hz)).hasDerivAt.hasFDerivAt
          |>.restrictScalars ℝ).hasFDerivWithinAt) φ.injOn]
    simp only [abs_det_restrictScalars]
  -- the derivative of the inverse
  have hinv : ∀ z ∈ φ.source, deriv φ.symm (φ z) * deriv φ z = 1 := fun z hz ↦ by
    have h1 := (hψ.differentiableAt (φ.open_target.mem_nhds (φ.map_source hz))).hasDerivAt.comp z
      (hφ.differentiableAt (φ.open_source.mem_nhds hz)).hasDerivAt
    refine h1.unique ((hasDerivAt_id z).congr_of_eventuallyEq ?_)
    filter_upwards [φ.open_source.mem_nhds hz] with y hy using φ.left_inv hy
  have hdβ : ∀ z ∈ φ.source,
      dbar β (φ z) = dbar α z * conj (deriv φ.symm (φ z)) * deriv φ.symm (φ z) := by
    intro z hz
    have hw := φ.map_source hz
    have hd1 := hψ.differentiableAt (φ.open_target.mem_nhds hw)
    have hd2 := hψ'.differentiableAt (φ.open_target.mem_nhds hw)
    have hα1 : DifferentiableAt ℝ α (φ.symm (φ z)) := (hα.differentiable (by simp)) _
    have hαψ : DifferentiableAt ℝ (fun w ↦ α (φ.symm w)) (φ z) :=
      hα1.comp (φ z) (hd1.restrictScalars ℝ)
    have he : β =ᶠ[𝓝 (φ z)] a := by
      filter_upwards [φ.open_target.mem_nhds hw] with y hy using indicator_of_mem hy _
    rw [dbar_congr he, ha, dbar_mul hαψ (hd2.restrictScalars ℝ),
      dbar_eq_zero_of_differentiableAt hd2, dbar_comp_of_differentiableAt hα1 hd1, φ.left_inv hz]
    ring
  have h1 : ∫ w, v w * dbar β w = ∫ z in φ.source, (v ∘ φ) z * dbar α z := by
    rw [hcv _ fun w hw ↦ by
      rw [dbar_eq_zero_of_notMem_tsupport fun h ↦ hw (hLt (hβs h)), mul_zero]]
    refine setIntegral_congr_fun φ.open_source.measurableSet fun z hz ↦ ?_
    have hn : (‖deriv φ z‖ ^ 2 : ℂ) * conj (deriv φ.symm (φ z)) * deriv φ.symm (φ z) = 1 := by
      have h' := congrArg conj (hinv z hz)
      rw [map_mul, map_one] at h'
      rw [← Complex.mul_conj']
      linear_combination (deriv φ z * deriv φ.symm (φ z)) * h' + hinv z hz
    simp only [hdβ z hz, Complex.real_smul, Complex.ofReal_pow, comp_apply]
    linear_combination (v (φ z) * dbar α z) * hn
  have h2 : ∫ w, g w * β w = ∫ z in φ.source, g (φ z) * conj (deriv φ z) * α z := by
    rw [hcv _ fun w hw ↦ by rw [hβdef, indicator_of_notMem hw, mul_zero]]
    refine setIntegral_congr_fun φ.open_source.measurableSet fun z hz ↦ ?_
    have hn : (‖deriv φ z‖ ^ 2 : ℂ) * deriv φ.symm (φ z) = conj (deriv φ z) := by
      rw [← Complex.mul_conj']
      linear_combination conj (deriv φ z) * hinv z hz
    simp only [hβdef, indicator_of_mem (φ.map_source hz), ha, φ.left_inv hz, Complex.real_smul,
      Complex.ofReal_pow]
    linear_combination (g (φ z) * α z) * hn
  rw [h1, h2] at key
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at key
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h), mul_zero]
  · intro z hz
    rw [dbar_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h), mul_zero]

end FRS
