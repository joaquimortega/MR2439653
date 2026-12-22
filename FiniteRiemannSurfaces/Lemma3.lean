/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Forms
public import FiniteRiemannSurfaces.Lemma3.Closure
public import FiniteRiemannSurfaces.Lemma3.Pole
public import FiniteRiemannSurfaces.Lemma3.Local
public import FiniteRiemannSurfaces.Lemma3.Weak

/-!
# Lemma 3: bounded solutions of `∂̄u = ω` for data with compact support (blueprint M02)

Fix a point `p` outside the closure of `S`. For each `w` in the compact set `K` there is a
meromorphic function with a simple pole at `w` and no pole on `closure S` except `w`. Its inverse
`h` is a coordinate near `w`, and the planar Cauchy transform composed with `h` solves the equation
on `S`. A partition of unity on `K` adds up these local solutions.
-/

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti TauCeti.RiemannSurface
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Lemma3
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The transition of two charts is holomorphic. -/
private theorem differentiableAt_chart_comp {e τ : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X)
    (hτ : τ ∈ charts X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ τ.source) :
    DifferentiableAt ℂ (fun z ↦ τ (e.symm z)) (e x) := by
  have h1 := ((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn
    one_ne_zero).mdifferentiableAt (e.open_target.mem_nhds (e.map_source hx))
  have h2 := ((contMDiffOn_of_mem_maximalAtlas hτ).mdifferentiableOn
    one_ne_zero).mdifferentiableAt (τ.open_source.mem_nhds hx')
  rw [← e.left_inv hx] at h2
  exact (h2.comp (e x) h1).differentiableAt

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A chart disc is a competitor for the Poincaré length: `ζ ↦ τ⁻¹(τ x + ρ ζ)`. -/
private theorem isDisc_chart {S : Set X} {τ : OpenPartialHomeomorph X ℂ} (hτ : τ ∈ charts X)
    (hS : τ.source ⊆ S) {x : X} (hx : x ∈ τ.source) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ball (τ x) ρ ⊆ τ.target) :
    IsDisc S (fun ζ ↦ τ.symm (τ x + ρ * ζ)) ∧ τ.symm (τ x + ρ * 0) = x ∧
      deriv (τ ∘ fun ζ ↦ τ.symm (τ x + ρ * ζ)) 0 = ρ := by
  have hm : MapsTo (fun ζ : ℂ ↦ τ x + ρ * ζ) (ball 0 1) τ.target := fun ζ hζ ↦ hb (by
    have h1 : ‖ζ‖ < 1 := by simpa using hζ
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    nlinarith)
  refine ⟨⟨?_, fun ζ hζ ↦ hS (τ.map_target (hm hζ))⟩, by simp [τ.left_inv hx], ?_⟩
  · refine ((contMDiffOn_symm_of_mem_maximalAtlas hτ).mdifferentiableOn one_ne_zero).comp ?_ hm
    exact (by fun_prop : Differentiable ℂ fun ζ : ℂ ↦
      τ x + ρ * ζ).mdifferentiable.mdifferentiableOn
  · have h : (τ ∘ fun ζ : ℂ ↦ τ.symm (τ x + ρ * ζ)) =ᶠ[𝓝 0] fun ζ ↦ τ x + ρ * ζ := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ using τ.right_inv (hm hζ)
    rw [h.deriv_eq]
    simp

omit [T2Space X] in
/-- The coefficient of a form in a chart, bounded by its Poincaré length through a chart disc. -/
private theorem enorm_coeff_le_length {S : Set X} {τ : OpenPartialHomeomorph X ℂ}
    (hτ : τ ∈ charts X) (hS : τ.source ⊆ S) {x : X} (hx : x ∈ τ.source) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ball (τ x) ρ ⊆ τ.target) (ω : Form01 X) :
    ENNReal.ofReal ‖ω.coeff τ x‖ ≤ ω.length S x * (2 / ENNReal.ofReal ρ) := by
  obtain ⟨h1, h2, h3⟩ := isDisc_chart hτ hS hx hρ hb
  have hd : hypDensity S τ x ≤ 2 / ENNReal.ofReal ρ := by
    refine iInf_le_of_le _ (iInf_le_of_le h1 (iInf_le_of_le h2 (le_of_eq ?_)))
    rw [h3, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have h0 : 2 / ENNReal.ofReal ρ ≠ 0 := ENNReal.div_ne_zero.2 ⟨two_ne_zero, ENNReal.ofReal_ne_top⟩
  have ht : 2 / ENNReal.ofReal ρ ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.ofNat_ne_top (by simpa using hρ)
  rw [← ENNReal.div_le_iff h0 ht, Form01.length_eq hτ hx]
  exact ENNReal.div_le_div_left hd _

/-- `∂̄` of a finite sum of real differentiable functions. -/
private theorem dbar_finsetSum {ι : Type} (s : Finset ι) (F : ι → ℂ → ℂ) {z : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    DifferentiableAt ℝ (fun w ↦ ∑ i ∈ s, F i w) z ∧
      AnalysisToolkit.dbar (fun w ↦ ∑ i ∈ s, F i w) z = ∑ i ∈ s, AnalysisToolkit.dbar (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dbar_const]
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self _ _)
    obtain ⟨h2, h3⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact ⟨h1.add h2, by rw [← h3]; exact dbar_add h1 h2⟩

/-- A finite sum of weak solutions is a weak solution. -/
private theorem isWeakDbarSol_finsetSum {ι : Type} (s : Finset ι) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (u g : ι → ℂ → ℂ) (h : ∀ i ∈ s, IsWeakDbarSol Ω (u i) (g i)) :
    IsWeakDbarSol Ω (fun w ↦ ∑ i ∈ s, u i w) (fun w ↦ ∑ i ∈ s, g i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (differentiableOn_const (0 : ℂ)).isWeakDbarSol_zero hΩ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The coefficient of an admissible form, cut off by `χ` and read in the chart `τ`. -/
private noncomputable def chartData (τ : OpenPartialHomeomorph X ℂ) (χ : X → ℝ) (ω : Form01 X) :
    ℂ → ℂ :=
  τ.target.indicator fun ζ ↦ (χ (τ.symm ζ) : ℂ) * ω.coeff τ (τ.symm ζ)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The data in the chart are linear in the form: addition. -/
private theorem chartData_add (τ : OpenPartialHomeomorph X ℂ) (χ : X → ℝ) (ω η : Form01 X) :
    chartData τ χ (ω + η) = chartData τ χ ω + chartData τ χ η := by
  have h : (ω + η).coeff = ω.coeff + η.coeff := rfl
  funext ζ
  by_cases hζ : ζ ∈ τ.target <;> simp [chartData, hζ, h, mul_add]

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The data in the chart are linear in the form: scalars. -/
private theorem chartData_smul (τ : OpenPartialHomeomorph X ℂ) (χ : X → ℝ) (c : ℂ)
    (ω : Form01 X) : chartData τ χ (c • ω) = c • chartData τ χ ω := by
  have h : (c • ω).coeff = c • ω.coeff := rfl
  funext ζ
  by_cases hζ : ζ ∈ τ.target <;> simp [chartData, hζ, h, mul_left_comm]

variable [CompactSpace X] [ConnectedSpace X]

/-- Everything that one patch of the partition of unity needs: the coordinate `h = τ` with its
radius and the cut-off function. -/
private structure Patch (S K : Set X) where
  h : MeromorphicFunction X
  τ : OpenPartialHomeomorph X ℂ
  mem_charts : τ ∈ charts X
  r : ℝ
  r_pos : 0 < r
  subset : τ.source ⊆ S
  val : ∀ y ∈ τ.source, h y = (τ y : OnePoint ℂ)
  ball_subset : closedBall 0 (2 * r) ⊆ τ.target
  far : ∀ x ∈ S, ∀ z : ℂ, ‖z‖ ≤ r → h x = z → x ∈ τ.source
  χ : X → ℝ
  χ_smooth : IsSmoothOn univ fun x ↦ (χ x : ℂ)
  χ_nonneg : ∀ x, 0 ≤ χ x
  χ_le_one : ∀ x, χ x ≤ 1
  χ_supp : tsupport χ ⊆ τ.source ∩ τ ⁻¹' ball 0 r

namespace Patch

variable {S K : Set X} (P : Patch S K) {ω : Form01 X}

/-- The local solution of one patch. -/
private noncomputable def sol (ω : Form01 X) : X → ℂ := localSol P.h (chartData P.τ P.χ ω)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] in
/-- The cut-off function is continuous. -/
private theorem continuous_χ : Continuous P.χ :=
  Complex.continuous_re.comp
    (continuousOn_univ.1 (ContMDiffOn.continuousOn P.χ_smooth))

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] in
/-- The data vanish outside the disc, and come from points of `K`. -/
private theorem mem_of_chartData_ne_zero (hω : ω.IsAdm K) {ζ : ℂ}
    (hζ : chartData P.τ P.χ ω ζ ≠ 0) :
    ζ ∈ P.τ.target ∧ P.τ.symm ζ ∈ K ∧ ‖ζ‖ < P.r := by
  have ht : ζ ∈ P.τ.target := mem_of_indicator_ne_zero hζ
  rw [chartData, indicator_of_mem ht] at hζ
  have hχ : P.χ (P.τ.symm ζ) ≠ 0 := by
    intro h
    exact hζ (by rw [h, Complex.ofReal_zero, zero_mul])
  refine ⟨ht, by_contra fun hK ↦ hζ ?_, ?_⟩
  · rw [hω.eq_zero _ P.mem_charts _ (P.τ.map_target ht) hK, mul_zero]
  · have := (P.χ_supp (subset_tsupport _ hχ)).2
    rwa [mem_preimage, P.τ.right_inv ht, mem_ball_zero_iff] at this

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] in
/-- The data are supported in the disc of the patch. -/
private theorem support_chartData (hω : ω.IsAdm K) :
    Function.support (chartData P.τ P.χ ω) ⊆ closedBall 0 P.r := fun _ hζ ↦
  mem_closedBall_zero_iff.2 (P.mem_of_chartData_ne_zero hω hζ).2.2.le

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] in
/-- The data of an admissible form are measurable. -/
private theorem measurable_chartData (hω : ω.IsAdm K) : Measurable (chartData P.τ P.χ ω) := by
  classical
  have h1 : Measurable (P.τ.target.indicator fun ζ ↦ (P.χ (P.τ.symm ζ) : ℂ)) := by
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (Complex.continuous_ofReal.comp_continuousOn
      (P.continuous_χ.comp_continuousOn P.τ.continuousOn_symm)) continuousOn_const
      P.τ.open_target.measurableSet
  have h2 : chartData P.τ P.χ ω = fun ζ ↦
      P.τ.target.indicator (fun ζ ↦ (P.χ (P.τ.symm ζ) : ℂ)) ζ *
        P.τ.target.indicator (ω.coeff P.τ ∘ P.τ.symm) ζ := by
    funext ζ
    by_cases h : ζ ∈ P.τ.target <;> simp [chartData, h]
  rw [h2]
  exact h1.mul (hω.meas _ P.mem_charts)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [ConnectedSpace X] in
/-- The data of an admissible form are bounded. -/
private theorem bounded_chartData (hω : ω.IsAdm K) : ∃ M, ∀ ζ, ‖chartData P.τ P.χ ω ζ‖ ≤ M := by
  obtain ⟨M, hM⟩ := hω.bdd _ P.mem_charts (tsupport P.χ)
    (P.χ_supp.trans inter_subset_left) (isClosed_tsupport _).isCompact
  refine ⟨max M 0, fun ζ ↦ ?_⟩
  by_cases hζ : chartData P.τ P.χ ω ζ = 0
  · simp [hζ]
  have ht := (P.mem_of_chartData_ne_zero hω hζ).1
  rw [chartData, indicator_of_mem ht] at hζ ⊢
  have hχ : P.χ (P.τ.symm ζ) ≠ 0 := by
    intro h
    exact hζ (by rw [h, Complex.ofReal_zero, zero_mul])
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.χ_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (P.χ_le_one _)).trans
    ((hM _ (subset_tsupport _ hχ)).trans (le_max_left _ _))

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [ConnectedSpace X] in
/-- The data of an admissible form are integrable. -/
private theorem integrable_chartData (hω : ω.IsAdm K) : Integrable (chartData P.τ P.χ ω) := by
  obtain ⟨M, hM⟩ := P.bounded_chartData hω
  exact integrable_of_norm_le_of_support (P.measurable_chartData hω) (P.support_chartData hω) hM

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [ConnectedSpace X] in
/-- The Cauchy transform of the data is continuous. -/
private theorem continuous_cauchy (hω : ω.IsAdm K) :
    Continuous (cauchyTransform (chartData P.τ P.χ ω)) := by
  obtain ⟨M, hM⟩ := P.bounded_chartData hω
  exact continuous_cauchyTransform_of_norm_le
    (P.measurable_chartData hω).aestronglyMeasurable (P.support_chartData hω) (.of_forall hM)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [ConnectedSpace X] in
/-- The local solution is additive in the form. -/
private theorem sol_add {η : Form01 X} (hω : ω.IsAdm K) (hη : η.IsAdm K) :
    P.sol (ω + η) = P.sol ω + P.sol η := by
  have hC : cauchyTransform (chartData P.τ P.χ (ω + η)) =
      cauchyTransform (chartData P.τ P.χ ω) + cauchyTransform (chartData P.τ P.χ η) := by
    have hk {θ : Form01 X} (hθ : θ.IsAdm K) (w : ℂ) :
        Integrable fun z ↦ (w - z)⁻¹ • chartData P.τ P.χ θ z := by
      obtain ⟨M, hM⟩ := P.bounded_chartData hθ
      exact integrable_sub_inv_smul_of_memLp (p := ∞) (q := 1) (by norm_num)
        (memLp_top_of_bound (P.measurable_chartData hθ).aestronglyMeasurable M (.of_forall hM))
        (P.support_chartData hθ) w
    funext w
    simp only [chartData_add, cauchyTransform_apply, Pi.add_apply, smul_add]
    rw [integral_add (hk hω w) (hk hη w), smul_add]
  funext x
  simp only [sol, localSol, Pi.add_apply, hC]
  induction P.h x using OnePoint.rec <;> simp

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] in
/-- The local solution commutes with scalars. -/
private theorem sol_smul (c : ℂ) (ω : Form01 X) : P.sol (c • ω) = c • P.sol ω := by
  funext x
  simp only [sol, localSol, Pi.smul_apply, chartData_smul, cauchyTransform_smul]
  induction P.h x using OnePoint.rec <;> simp

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [ConnectedSpace X] in
/-- The points of `S` where `h` is away from the disc of the data form an open set. -/
private theorem isOpen_far (hS : IsOpen S) :
    IsOpen (S ∩ P.h ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 P.r)ᶜ) :=
  hS.inter <| ((isCompact_closedBall _ _).image
    OnePoint.continuous_coe).isClosed.isOpen_compl.preimage P.h.continuous

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [ConnectedSpace X] in
/-- Every point of `S` is in the chart or away from the disc of the data. -/
private theorem mem_or_far {x : X} (hx : x ∈ S) :
    x ∈ P.τ.source ∨ x ∈ S ∩ P.h ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 P.r)ᶜ := by
  by_cases h : P.h x ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall 0 P.r
  · obtain ⟨z, hz, hzx⟩ := h
    exact .inl (P.far x hx z (mem_closedBall_zero_iff.1 hz) hzx.symm)
  · exact .inr ⟨hx, h⟩

omit [T2Space X] in
/-- Away from the disc the local solution is holomorphic. -/
private theorem holo_far (hω : ω.IsAdm K) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (P.sol ω)
      (S ∩ P.h ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 P.r)ᶜ) := fun _ hx ↦
  (mdifferentiableAt_localSol P.r_pos (P.integrable_chartData hω) (P.support_chartData hω)
    fun z hz h ↦ hx.2 ⟨z, mem_closedBall_zero_iff.2 hz, h.symm⟩).mdifferentiableWithinAt

omit [T2Space X] in
/-- Away from the disc the local solution is complex differentiable in every chart. -/
private theorem differentiableOn_far_chart (hω : ω.IsAdm K) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) :
    DifferentiableOn ℂ (P.sol ω ∘ e.symm) (e.target ∩ e.symm ⁻¹'
      (S ∩ P.h ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 P.r)ᶜ)) :=
  (mdifferentiableOn_iff_differentiableOn.1 <| (P.holo_far hω).comp
    (((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero).mono
      inter_subset_left) fun _ h ↦ h.2)

omit [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] in
/-- Away from the disc the cut-off function vanishes. -/
private theorem χ_eq_zero_of_far {x : X}
    (hx : x ∈ S ∩ P.h ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 P.r)ᶜ) : P.χ x = 0 := by
  by_contra h
  have h' := P.χ_supp (subset_tsupport _ h)
  exact hx.2 ⟨P.τ x, ball_subset_closedBall h'.2, (P.val x h'.1).symm⟩

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [ConnectedSpace X] in
/-- In the chart the local solution is the Cauchy transform. -/
private theorem sol_eq {x : X} (hx : x ∈ P.τ.source) (ω : Form01 X) :
    P.sol ω x = cauchyTransform (chartData P.τ P.χ ω) (P.τ x) :=
  localSol_of_coe (P.val x hx)

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [ConnectedSpace X] in
/-- The value of the data at a point of the chart. -/
private theorem chartData_apply {x : X} (hx : x ∈ P.τ.source) (ω : Form01 X) :
    chartData P.τ P.χ ω (P.τ x) = P.χ x * ω.coeff P.τ x := by
  rw [chartData, indicator_of_mem (P.τ.map_source hx), P.τ.left_inv hx]

omit [T2Space X] in
/-- The local solution is continuous on `S`. -/
private theorem continuousOn_sol (hS : IsOpen S) (hω : ω.IsAdm K) : ContinuousOn (P.sol ω) S := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases P.mem_or_far hx with h | h
  · refine ((P.continuous_cauchy hω).continuousAt.comp (P.τ.continuousAt h)).congr ?_
    filter_upwards [P.τ.open_source.mem_nhds h] with y hy using (P.sol_eq hy ω).symm
  · exact (P.holo_far hω).continuousOn.continuousAt ((P.isOpen_far hS).mem_nhds h)

omit [T2Space X] [ConnectedSpace X] in
/-- Smooth data stay smooth when cut off and read in the chart. -/
private theorem contDiff_chartData (hsm : ω.IsSmoothOn univ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartData P.τ P.χ ω) := by
  have hL : IsCompact (P.τ '' tsupport P.χ) :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      (P.τ.continuousOn.mono (P.χ_supp.trans inter_subset_left))
  refine (contDiff_indicator_of_eq_zero P.τ.open_target ?_ hL
    ((image_mono (P.χ_supp.trans inter_subset_left)).trans P.τ.mapsTo.image_subset)
    fun z hz hzL ↦ ?_).1
  · have h1 := (isSmoothOn_iff isOpen_univ).1 P.χ_smooth _ P.mem_charts
    have h2 := hsm _ P.mem_charts
    simp only [preimage_univ, inter_univ] at h1 h2
    exact h1.mul h2
  · have : P.χ (P.τ.symm z) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hzL ⟨_, h, P.τ.right_inv hz⟩
    rw [this, Complex.ofReal_zero, zero_mul]

omit [T2Space X] in
/-- The local solution of smooth data is smooth on `S`. -/
private theorem contMDiffAt_sol (hS : IsOpen S) (hω : ω.IsAdm K) (hsm : ω.IsSmoothOn univ)
    {x : X} (hx : x ∈ S) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) (P.sol ω) x := by
  rcases P.mem_or_far hx with h | h
  swap
  · exact ((P.holo_far hω).isSmoothOn (P.isOpen_far hS)).contMDiffAt
      ((P.isOpen_far hS).mem_nhds h)
  have hf := P.contDiff_chartData hsm
  have hc : HasCompactSupport (chartData P.τ P.χ ω) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (P.support_chartData hω)
  have hτ : IsSmoothOn P.τ.source P.τ :=
    ((contMDiffOn_of_mem_maximalAtlas P.mem_charts).mdifferentiableOn
      one_ne_zero).isSmoothOn P.τ.open_source
  refine ((hc.contDiff_cauchyTransform hf).contMDiff.contMDiffAt.comp x
    (hτ.contMDiffAt (P.τ.open_source.mem_nhds h))).congr_of_eventuallyEq ?_
  filter_upwards [P.τ.open_source.mem_nhds h] with y hy using P.sol_eq hy ω

omit [T2Space X] in
/-- The local solution of smooth data solves the equation with datum `χ ω`. -/
private theorem dbar_sol (hS : IsOpen S) (hω : ω.IsAdm K) (hsm : ω.IsSmoothOn univ)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {x : X} (hx : x ∈ e.source)
    (hxS : x ∈ S) :
    DifferentiableAt ℝ (P.sol ω ∘ e.symm) (e x) ∧
      AnalysisToolkit.dbar (P.sol ω ∘ e.symm) (e x) = P.χ x * ω.coeff e x := by
  have hes : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hx)
  rcases P.mem_or_far hxS with h | h
  · have hd := differentiableAt_chart_comp he P.mem_charts hx h
    have hx2 : P.τ (e.symm (e x)) = P.τ x := by rw [e.left_inv hx]
    have heq : P.sol ω ∘ e.symm =ᶠ[𝓝 (e x)]
        fun z ↦ cauchyTransform (chartData P.τ P.χ ω) (P.τ (e.symm z)) := by
      filter_upwards [hes.preimage_mem_nhds
        (P.τ.open_source.mem_nhds (by rwa [e.left_inv hx]))] with z hz
      exact P.sol_eq hz ω
    have hc : HasCompactSupport (chartData P.τ P.χ ω) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        (P.support_chartData hω)
    have hC : DifferentiableAt ℝ (cauchyTransform (chartData P.τ P.χ ω)) (P.τ (e.symm (e x))) := by
      exact (hc.contDiff_cauchyTransform (P.contDiff_chartData hsm)).differentiable (by simp) _
    refine ⟨(hC.comp (e x) (hd.restrictScalars ℝ)).congr_of_eventuallyEq heq, ?_⟩
    have hf : ContDiff ℝ 1 (chartData P.τ P.χ ω) :=
      (P.contDiff_chartData hsm).of_le (by exact_mod_cast le_top)
    rw [dbar_congr heq, dbar_comp_of_differentiableAt hC hd, hx2, dbar_cauchyTransform hf hc,
      P.chartData_apply h, mul_assoc]
    exact congrArg _ (ω.change e he _ P.mem_charts x hx h).symm
  · have ho : IsOpen (e.target ∩ e.symm ⁻¹'
        (S ∩ P.h ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 P.r)ᶜ)) :=
      e.isOpen_inter_preimage_symm (P.isOpen_far hS)
    have hm : e x ∈ e.target ∩ e.symm ⁻¹'
        (S ∩ P.h ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 P.r)ᶜ) :=
      ⟨e.map_source hx, by rwa [mem_preimage, e.left_inv hx]⟩
    have hd : DifferentiableAt ℂ (P.sol ω ∘ e.symm) (e x) :=
      (P.differentiableOn_far_chart hω he).differentiableAt (ho.mem_nhds hm)
    exact ⟨hd.restrictScalars ℝ, by
      rw [dbar_eq_zero_of_differentiableAt hd, P.χ_eq_zero_of_far h, Complex.ofReal_zero,
        zero_mul]⟩

omit [IsManifold 𝓘(ℂ, ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- The cut-off coefficient of an admissible form, read in a chart, is locally integrable. -/
private theorem locallyIntegrableOn_cutoff (hω : ω.IsAdm K) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) :
    LocallyIntegrableOn (fun z ↦ (P.χ (e.symm z) : ℂ) * ω.coeff e (e.symm z)) e.target := by
  classical
  refine (locallyIntegrableOn_iff e.open_target.isLocallyClosed).2 fun L hL hLc ↦ ?_
  obtain ⟨M, hM⟩ := hω.bdd e he (e.symm '' L) ((image_mono hL).trans e.symm.mapsTo.image_subset)
    (hLc.image_of_continuousOn (e.continuousOn_symm.mono hL))
  have h1 : Measurable (e.target.indicator fun z ↦ (P.χ (e.symm z) : ℂ)) := by
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (Complex.continuous_ofReal.comp_continuousOn
      (P.continuous_χ.comp_continuousOn e.continuousOn_symm)) continuousOn_const
      e.open_target.measurableSet
  have heq : EqOn (fun z ↦ e.target.indicator (fun z ↦ (P.χ (e.symm z) : ℂ)) z *
        e.target.indicator (ω.coeff e ∘ e.symm) z)
      (fun z ↦ (P.χ (e.symm z) : ℂ) * ω.coeff e (e.symm z)) L := fun z hz ↦ by
    simp [hL hz]
  refine IntegrableOn.congr_fun ?_ heq hLc.measurableSet
  refine .of_bound hLc.measure_lt_top (h1.mul (hω.meas e he)).aestronglyMeasurable (max M 0)
    ((ae_restrict_iff' hLc.measurableSet).2 (.of_forall fun z hz ↦ ?_))
  have h2 := heq hz
  dsimp only at h2
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.χ_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (P.χ_le_one _)).trans
    ((hM _ (mem_image_of_mem _ hz)).trans (le_max_left _ _))

omit [T2Space X] in
/-- The local solution solves the weak equation with datum `χ ω`, in every chart. -/
private theorem weak_sol (hS : IsOpen S) (hω : ω.IsAdm K) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ charts X) :
    IsWeakDbarSol (e.target ∩ e.symm ⁻¹' S) (P.sol ω ∘ e.symm)
      (fun z ↦ (P.χ (e.symm z) : ℂ) * ω.coeff e (e.symm z)) := by
  set g : ℂ → ℂ := fun z ↦ (P.χ (e.symm z) : ℂ) * ω.coeff e (e.symm z) with hg
  set F := S ∩ P.h ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 P.r)ᶜ
  set Ω₁ := e.target ∩ e.symm ⁻¹' P.τ.source with hΩ₁
  set Ω₂ := e.target ∩ e.symm ⁻¹' F with hΩ₂
  have h₁o : IsOpen Ω₁ := e.isOpen_inter_preimage_symm P.τ.open_source
  have h₂o : IsOpen Ω₂ := e.isOpen_inter_preimage_symm (P.isOpen_far hS)
  have hΩ : e.target ∩ e.symm ⁻¹' S = Ω₁ ∪ Ω₂ := by
    rw [hΩ₁, hΩ₂, ← inter_union_distrib_left, ← preimage_union]
    congr 2
    exact Subset.antisymm (fun x hx ↦ P.mem_or_far hx)
      (union_subset P.subset inter_subset_left)
  have hu : LocallyIntegrableOn (P.sol ω ∘ e.symm) (e.target ∩ e.symm ⁻¹' S) :=
    ((P.continuousOn_sol hS hω).comp (e.continuousOn_symm.mono inter_subset_left)
      fun _ h ↦ h.2).locallyIntegrableOn
        (e.isOpen_inter_preimage_symm hS).measurableSet
  have hgi : LocallyIntegrableOn g e.target := P.locallyIntegrableOn_cutoff hω he
  have h₁ : IsWeakDbarSol Ω₁ (P.sol ω ∘ e.symm) g := by
    set φ : OpenPartialHomeomorph ℂ ℂ := e.symm.trans P.τ
    have hsrc : φ.source = Ω₁ := rfl
    have hd : DifferentiableOn ℂ φ φ.source := fun z hz ↦ by
      have h := differentiableAt_chart_comp he P.mem_charts (e.map_target hz.1) hz.2
      rw [e.right_inv hz.1] at h
      exact h.differentiableWithinAt
    have hd' : DifferentiableOn ℂ φ.symm φ.target := fun w hw ↦ by
      have h := differentiableAt_chart_comp P.mem_charts he (P.τ.map_target hw.1) hw.2
      rw [P.τ.right_inv hw.1] at h
      exact h.differentiableWithinAt
    have heq : EqOn g
        (fun z ↦ chartData P.τ P.χ ω (φ z) * conj (deriv φ z)) φ.source := fun z hz ↦ by
      have hx := e.map_target hz.1
      have h := ω.change e he _ P.mem_charts (e.symm z) hx hz.2
      rw [e.right_inv hz.1] at h
      change (P.χ (e.symm z) : ℂ) * ω.coeff e (e.symm z) =
        chartData P.τ P.χ ω (P.τ (e.symm z)) * conj (deriv (P.τ ∘ e.symm) z)
      rw [P.chartData_apply (x := e.symm z) hz.2, h, mul_assoc]
    have hli : LocallyIntegrableOn
        (fun z ↦ chartData P.τ P.χ ω (φ z) * conj (deriv φ z)) φ.source := by
      refine (locallyIntegrableOn_iff φ.open_source.isLocallyClosed).2 fun L hL hLc ↦ ?_
      exact (hgi.integrableOn_compact_subset (hL.trans inter_subset_left) hLc).congr_fun
        (heq.mono hL) hLc.measurableSet
    have h := isWeakDbarSol_comp hd hd' (P.continuous_cauchy hω).continuousOn
      (isWeakDbarSol_cauchyTransform (P.integrable_chartData hω) _) hli
    rw [hsrc] at h heq
    refine h.congr h₁o.measurableSet (fun z hz ↦ ?_) heq.symm
    exact (P.sol_eq hz.2 ω).symm
  have h₂ : IsWeakDbarSol Ω₂ (P.sol ω ∘ e.symm) g := by
    refine ((P.differentiableOn_far_chart hω he).isWeakDbarSol_zero h₂o).congr
      h₂o.measurableSet (eqOn_refl _ _) fun z hz ↦ ?_
    simp [hg, P.χ_eq_zero_of_far hz.2]
  rw [hΩ] at hu ⊢
  exact isWeakDbarSol_union h₁o h₂o hu (hgi.mono_set (union_subset inter_subset_left
    inter_subset_left)) h₁ h₂

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- The bound of one local solution by the length of the form on `K`. -/
private theorem norm_sol_le (hω : ω.IsAdm K) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y ∈ K, ω.length S y ≤ ENNReal.ofReal B) (x : X) : ‖P.sol ω x‖ ≤ 12 * B := by
  have hr := P.r_pos
  have hf : ∀ ζ, ‖chartData P.τ P.χ ω ζ‖ ≤ B * (2 / P.r) := by
    intro ζ
    by_cases hζ : chartData P.τ P.χ ω ζ = 0
    · rw [hζ, norm_zero]; positivity
    obtain ⟨ht, hK, hn⟩ := P.mem_of_chartData_ne_zero hω hζ
    have hτ : P.τ (P.τ.symm ζ) = ζ := P.τ.right_inv ht
    have hb : ball (P.τ (P.τ.symm ζ)) P.r ⊆ P.τ.target := by
      rw [hτ]
      refine Subset.trans (fun z hz ↦ ?_) P.ball_subset
      have h1 : ‖z - ζ‖ < P.r := by simpa [dist_eq_norm] using hz
      have h2 := norm_le_norm_add_norm_sub' z ζ
      exact mem_closedBall_zero_iff.2 (by linarith)
    have hc := (enorm_coeff_le_length P.mem_charts P.subset (P.τ.map_target ht) hr hb ω).trans
      (mul_le_mul_left (h _ hK) _)
    have h2 : (2 : ℝ≥0∞) / ENNReal.ofReal P.r = ENNReal.ofReal (2 / P.r) := by
      rw [ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul hB, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hc
    rw [chartData, indicator_of_mem ht, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (P.χ_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (P.χ_le_one _)).trans hc
  refine (norm_localSol_le hr (P.measurable_chartData hω) (P.support_chartData hω) hf x).trans
    (le_of_eq ?_)
  field_simp
  ring

end Patch

/-- A compact set in an open set `S` with `closure S ≠ univ` is covered by finitely many
patches, whose cut-off functions add up to `1` on it. -/
private theorem exists_patches {S K : Set X} (hS : IsOpen S) (hne : closure S ≠ univ)
    (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Patch S K), ∀ x ∈ K, ∑ j, (P j).χ x = 1 := by
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 hne
  have hco : ∀ w : K, ∃ (h : MeromorphicFunction X) (τ : OpenPartialHomeomorph X ℂ)
      (_ : τ ∈ charts X) (r : ℝ), 0 < r ∧ (w : X) ∈ τ.source ∧ τ w = 0 ∧ τ.source ⊆ S ∧
      (∀ y ∈ τ.source, h y = (τ y : OnePoint ℂ)) ∧ closedBall 0 (2 * r) ⊆ τ.target ∧
      ∀ x ∈ S, ∀ z : ℂ, ‖z‖ ≤ r → h x = z → x ∈ τ.source := by
    intro w
    have hwp : (w : X) ≠ p := fun h ↦ hp (h ▸ subset_closure (hKS w.property))
    obtain ⟨q, hq, hpole⟩ := exists_simple_pole hwp
    obtain ⟨h, τ, hτ, r, hr, h1⟩ := exists_coordinate hS (hKS w.property) hq
      fun x hx hxw ↦ hpole x (fun hxp ↦ hp (hxp ▸ hx)) hxw
    exact ⟨h, τ, hτ, r, hr, h1⟩
  choose h τ hτ r hr hw h0 hsub hval hball hfar using hco
  set V : K → Set X := fun w ↦ (τ w).source ∩ τ w ⁻¹' ball 0 (r w)
  have hVo (w : K) : IsOpen (V w) := (τ w).isOpen_inter_preimage isOpen_ball
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVo fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, hw _, by simp [h0, hr]⟩
  obtain ⟨χ, hχs, hχ0, hχ1, hχt, O, -, hKO, hsum⟩ := exists_partition_of_isCompact hK
    (U := fun j : t ↦ V j) (fun j ↦ hVo _) fun x hx ↦ by
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨w, hw⟩, hxw⟩
  refine ⟨t, inferInstance, fun j ↦
    { h := h j, τ := τ j, mem_charts := hτ _, r := r j, r_pos := hr _, subset := hsub _,
      val := hval _, ball_subset := hball _, far := hfar _, χ := χ j, χ_smooth := hχs j,
      χ_nonneg := hχ0 j, χ_le_one := fun x ↦ ?_, χ_supp := hχt j }, fun x hx ↦ hsum x (hKO hx)⟩
  exact (Finset.single_le_sum (fun i _ ↦ hχ0 i x) (Finset.mem_univ j)).trans (hχ1 x)

omit [IsManifold 𝓘(ℂ, ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- The sum of the cut-off coefficients is the coefficient. -/
private theorem sum_cutoff {S K : Set X} {ι : Type} [Fintype ι] {P : ι → Patch S K}
    (hsum : ∀ x ∈ K, ∑ j, (P j).χ x = 1) {ω : Form01 X} (hω : ω.IsAdm K)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {x : X} (hx : x ∈ e.source) :
    ∑ j, ((P j).χ x : ℂ) * ω.coeff e x = ω.coeff e x := by
  by_cases hK : x ∈ K
  · rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum x hK, Complex.ofReal_one, one_mul]
  · simp [hω.eq_zero e he x hx hK]

end Lemma3

@[expose] public section

section Lemma3
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

section Compact
variable [CompactSpace X] [ConnectedSpace X]

/-- If `closure S` is not all of `X`, some holomorphic function near `closure S` is bounded on it
and nowhere locally constant. -/
theorem hasFunction_of_closure_ne_univ {S : Set X} (h : closure S ≠ univ) :
    HasFunction (closure S) := by
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 h
  have hU : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨w, hwS, hwp⟩ : ∃ w ∈ (closure S)ᶜ, w ≠ p := by
    by_contra! hc
    set e := chartAt ℂ p
    have himg : IsOpen (e '' ((closure S)ᶜ ∩ e.source)) :=
      e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right
    have heq : (closure S)ᶜ ∩ e.source = {p} :=
      Subset.antisymm (fun y hy ↦ hc y hy.1)
        (singleton_subset_iff.2 ⟨hp, mem_chart_source ℂ p⟩)
    rw [heq, image_singleton] at himg
    exact not_isOpen_singleton _ himg
  obtain ⟨q, hq, hpole⟩ := exists_simple_pole hwp
  have hqw : q w = OnePoint.infty := MeromorphicFunction.order_neg_iff.1 (by
    rw [hq]; exact_mod_cast (by norm_num))
  set W : Set X := {x | q x ≠ OnePoint.infty}
  have hWo : IsOpen W := isOpen_ne.preimage q.continuous
  have hAW : closure S ⊆ W := fun x hx ↦
    hpole x (fun h ↦ hp (h ▸ hx)) fun h ↦ hwS (h ▸ hx)
  have hH : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q.finitePart W := fun x hx ↦
    (MeromorphicFunction.mdifferentiableAt_finitePart hx).mdifferentiableWithinAt
  obtain ⟨M, hM⟩ := isClosed_closure.isCompact.exists_bound_of_continuousOn
    (hH.continuousOn.mono hAW)
  refine ⟨q.finitePart, W, M, hWo, hAW, hH, hM, fun x hx c ↦ ?_⟩
  -- `q` is not constant near any point
  have hnc : ¬EventuallyConst q (𝓝 x) := by
    have hne : q w ≠ q x := by rw [hqw]; exact Ne.symm hx
    exact not_eventuallyConst_of_ne q.mdifferentiable hne x
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have hem : e ∈ charts X := IsManifold.chart_mem_maximalAtlas x
  have han : AnalyticAt ℂ (q.finitePart ∘ e.symm) (e x) := by
    refine DifferentiableOn.analyticAt (s := e.target ∩ e.symm ⁻¹' W) ?_
      ((e.isOpen_inter_preimage_symm hWo).mem_nhds
        ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩)
    exact mdifferentiableOn_iff_differentiableOn.1 <| hH.comp
      (((contMDiffOn_symm_of_mem_maximalAtlas hem).mdifferentiableOn one_ne_zero).mono
        inter_subset_left) fun _ h ↦ h.2
  rcases han.eventually_eq_or_eventually_ne (analyticAt_const (v := c)) with hc | hc
  · refine absurd ?_ hnc
    refine eventuallyConst_iff_exists_eventuallyEq.2 ⟨(c : OnePoint ℂ), ?_⟩
    filter_upwards [(e.continuousAt hxe).eventually hc, e.open_source.mem_nhds hxe,
      hWo.mem_nhds hx] with y hy hys hyW
    rw [Function.comp_apply, e.left_inv hys] at hy
    rw [← hy, MeromorphicFunction.coe_finitePart hyW]
  · have ht : Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(e.continuousAt hxe).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (e.open_source.mem_nhds hxe)]
        with y hy hys
      exact fun h ↦ hy (e.injOn hys hxe h)
    filter_upwards [ht.eventually hc, nhdsWithin_le_nhds (e.open_source.mem_nhds hxe)]
      with y hy hys
    rwa [Function.comp_apply, e.left_inv hys] at hy

/-- **Lemma 3** for data with compact support: a linear solution operator of `∂̄u = ω`, with
values bounded by the Poincaré length of `ω`. -/
theorem exists_dbar_operator {S K : Set X} (hS : IsOpen S) (hne : closure S ≠ univ)
    (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ (m : ℕ) (T : Form01 X → X → ℂ),
      (∀ ω η, ω.IsAdm K → η.IsAdm K → T (ω + η) = T ω + T η) ∧
      (∀ (c : ℂ) ω, ω.IsAdm K → T (c • ω) = c • T ω) ∧
      ∀ ω, ω.IsAdm K → ContinuousOn (T ω) S ∧ IsWeakSol S (T ω) ω ∧
        (ω.IsSmoothOn univ → IsSmoothOn S (T ω) ∧ IsDbarSol S (T ω) ω) ∧
        ∀ x, ENNReal.ofReal ‖T ω x‖ ≤ 12 * m * ⨆ y ∈ K, ω.length S y := by
  obtain ⟨ι, _, P, hsum⟩ := exists_patches hS hne hK hKS
  refine ⟨Fintype.card ι, fun ω x ↦ ∑ j, (P j).sol ω x, fun ω η hω hη ↦ ?_,
    fun c ω _ ↦ ?_, fun ω hω ↦ ⟨?_, fun e he ↦ ?_, fun hsm ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩⟩
  · funext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ congrFun ((P j).sol_add hω hη) x
  · funext x
    simp only [Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ congrFun ((P j).sol_smul c ω) x
  · exact continuousOn_finsetSum _ fun j _ ↦ (P j).continuousOn_sol hS hω
  · have h := isWeakDbarSol_finsetSum Finset.univ (e.isOpen_inter_preimage_symm hS)
      _ _ fun j _ ↦ (P j).weak_sol hS hω he
    refine h.congr (e.isOpen_inter_preimage_symm hS).measurableSet (eqOn_refl _ _) fun z hz ↦ ?_
    exact sum_cutoff hsum hω he (e.map_target hz.1)
  · exact contMDiffOn_finsetSum fun j _ x hx ↦
      ((P j).contMDiffAt_sol hS hω hsm hx).contMDiffWithinAt
  · rintro e he x ⟨hx, hxS⟩
    have h (j : ι) := (P j).dbar_sol hS hω hsm he hx hxS
    obtain ⟨h1, h2⟩ := dbar_finsetSum Finset.univ (fun j ↦ (P j).sol ω ∘ e.symm)
      (z := e x) fun j _ ↦ (h j).1
    refine ⟨h1, h2.trans ?_⟩
    rw [Finset.sum_congr rfl fun j _ ↦ (h j).2]
    exact sum_cutoff hsum hω he hx
  · set N := ⨆ y ∈ K, ω.length S y
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    rcases eq_or_ne N ∞ with htop | htop
    · rw [htop, ENNReal.mul_top (by simp)]
      exact le_top
    have hb : ∀ y ∈ K, ω.length S y ≤ ENNReal.ofReal N.toReal := fun y hy ↦ by
      rw [ENNReal.ofReal_toReal htop]
      exact le_iSup₂ (f := fun y (_ : y ∈ K) ↦ ω.length S y) y hy
    have h : ‖∑ j, (P j).sol ω x‖ ≤ 12 * Fintype.card ι * N.toReal := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
        (P j).norm_sol_le hω ENNReal.toReal_nonneg hb x).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htop,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

/-- **Lemma 3**: bounded solutions for smooth data with compact support in `S`. -/
theorem hasCompactDbar {S : Set X} (hS : IsOpen S) (hne : closure S ≠ univ) :
    HasCompactDbar S := by
  classical
  intro K hKS hK
  obtain ⟨m, T, -, -, hT⟩ := exists_dbar_operator hS hne hK hKS
  refine ⟨12 * m, by positivity, fun η hη h0 B hB hlen ↦ ?_⟩
  set a : X → ℂ := S.indicator fun _ ↦ 1 with ha
  set η' := η.mulFun a
  have haS : ∀ x ∈ S, a x = 1 := fun x hx ↦ indicator_of_mem hx _
  have hco : ∀ e x, x ∈ S → η'.coeff e x = η.coeff e x := fun e x hx ↦ by
    change a x * η.coeff e x = _
    rw [haS x hx, one_mul]
  have hz : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∉ K → η'.coeff e x = 0 := fun e he x hx hxK ↦ by
    by_cases hxS : x ∈ S
    · rw [hco e x hxS, h0 e he x ⟨hx, hxS⟩ hxK]
    · change a x * η.coeff e x = 0
      rw [ha, indicator_of_notMem hxS, zero_mul]
  have hsm : η'.IsSmoothOn univ := by
    refine Form01.isSmoothOn_mulFun_of_locally isOpen_univ fun x _ ↦ ?_
    by_cases hxS : x ∈ S
    · exact ⟨S, hS, hxS, .inl ⟨contMDiffOn_const.congr haS, hη⟩⟩
    refine ⟨Kᶜ, hK.isClosed.isOpen_compl, fun h ↦ hxS (hKS h), .inr fun y hy e he hye ↦ ?_⟩
    exact hz e he y hye hy
  have hcont : ∀ e ∈ charts X, ContinuousOn (η'.coeff e ∘ e.symm) e.target := fun e he ↦ by
    have h := (hsm e he).continuousOn
    rwa [preimage_univ, inter_univ] at h
  have hadm : η'.IsAdm K := by
    refine ⟨hz, fun e he ↦ ?_, fun e he L hL hLc ↦ ?_⟩
    · rw [← piecewise_eq_indicator]
      exact (hcont e he).measurable_piecewise continuousOn_const e.open_target.measurableSet
    · obtain ⟨M, hM⟩ := (hLc.image_of_continuousOn (e.continuousOn.mono hL)
        ).exists_bound_of_continuousOn
          ((hcont e he).mono ((image_mono hL).trans e.mapsTo.image_subset))
      refine ⟨M, fun x hx ↦ ?_⟩
      have h := hM (e x) (mem_image_of_mem _ hx)
      rwa [Function.comp_apply, e.left_inv (hL hx)] at h
  obtain ⟨-, -, hcl, hbd⟩ := hT η' hadm
  obtain ⟨hu, hsol⟩ := hcl hsm
  refine ⟨T η', hu, fun e he x hx ↦ ?_, fun x _ ↦ ?_⟩
  · rw [← hco e x hx.2]
    exact hsol e he x hx
  have hN : ⨆ y ∈ K, η'.length S y ≤ ENNReal.ofReal B := iSup₂_le fun y hy ↦ by
    have h : η'.length S y = η.length S y := by
      unfold Form01.length
      rw [hco _ y (hKS hy)]
    exact h ▸ hlen y (hKS hy)
  have h := (hbd x).trans (mul_le_mul_right hN _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

end Compact

end Lemma3

end

end FRS
