/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Metric

/-!
# The first Cousin problem with bounds (blueprint M02)

A bounded holomorphic cocycle on a finite open cover of the closure of `S`, whose members do not
meet on the boundary of `S`, is the coboundary of holomorphic functions with a uniform bound.
A partition of unity gives a smooth solution, which is corrected with the bounded solutions of
`∂̄u = ω` for data with compact support.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

omit [T2Space X] in
/-- A real smooth function on `X` is real differentiable in every chart. -/
private theorem differentiableAt_of_isSmoothOn_univ {f : X → ℂ} (hf : IsSmoothOn univ f)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {x : X} (hx : x ∈ e.source) :
    DifferentiableAt ℝ (f ∘ e.symm) (e x) :=
  (((isSmoothOn_iff isOpen_univ).1 hf e he).contDiffAt
    ((e.isOpen_inter_preimage_symm isOpen_univ).mem_nhds
      ⟨e.map_source hx, mem_univ _⟩)).differentiableAt (by simp)

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A function that is constant near `x` has `∂̄ = 0` at `x` in every chart. -/
private theorem dbar_comp_symm_eq_zero {f : X → ℂ} {c : ℂ} {x : X} (h : f =ᶠ[𝓝 x] fun _ ↦ c)
    {e : OpenPartialHomeomorph X ℂ} (hx : x ∈ e.source) :
    AnalysisToolkit.dbar (f ∘ e.symm) (e x) = 0 := by
  have h' : f ∘ e.symm =ᶠ[𝓝 (e x)] fun _ ↦ c := by
    have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hx)
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by simpa only [e.left_inv hx] using hc.tendsto
    exact ht.eventually h
  rw [AnalysisToolkit.dbar_congr h', AnalysisToolkit.dbar_const]

omit [T2Space X] in
/-- The `∂̄` of the smooth solution `∑ χ_b c_ab` of a holomorphic Cousin problem is a form that
does not depend on `a`; here `χ` is a partition of unity near `S`. -/
private theorem isDbarSol_sum_mul {S O : Set X} (hS : IsOpen S) {ι : Type} [Fintype ι]
    {U : ι → Set X} (hU : ∀ a, IsOpen (U a)) (hO : IsOpen O) (hSO : S ⊆ O) {χ : ι → X → ℝ}
    (hχs : ∀ a, IsSmoothOn univ fun x ↦ (χ a x : ℂ)) (hχU : ∀ a, tsupport (χ a) ⊆ U a)
    (hχO : ∀ x ∈ O, ∑ a, χ a x = 1) {c : ι → ι → X → ℂ}
    (hhol : ∀ a b, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c a b) (U a ∩ U b ∩ S))
    (hcc : ∀ a b d x, x ∈ U a → x ∈ U b → x ∈ U d → x ∈ S → c a b x + c b d x = c a d x)
    {ω : Form01 X}
    (hω : ∀ (e : OpenPartialHomeomorph X ℂ) x, ω.coeff e x = ∑ a, ∑ b,
      (χ a x : ℂ) * c a b x * AnalysisToolkit.dbar ((fun y ↦ (χ b y : ℂ)) ∘ e.symm) (e x))
    (a : ι) : IsDbarSol (U a ∩ S) (fun x ↦ ∑ b, (χ b x : ℂ) * c a b x) ω := by
  intro e he x hx
  obtain ⟨hxe, hxa, hxS⟩ := hx
  set ψ : ι → X → ℂ := fun a x ↦ (χ a x : ℂ)
  have ψ_zero : ∀ b, x ∉ tsupport (χ b) → ψ b =ᶠ[𝓝 x] fun _ ↦ 0 := fun b hb ↦ by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hb] with y hy
    simp [ψ, hy]
  have hopen : ∀ a b, IsOpen (U a ∩ U b ∩ S) := fun a b ↦ ((hU a).inter (hU b)).inter hS
  set D : ι → ℂ := fun b ↦ AnalysisToolkit.dbar (ψ b ∘ e.symm) (e x)
  have D_zero : ∀ b, x ∉ tsupport (χ b) → D b = 0 := fun b hb ↦
    dbar_comp_symm_eq_zero (ψ_zero b hb) hxe
  have hterm : ∀ b, DifferentiableAt ℝ (fun z ↦ ψ b (e.symm z) * c a b (e.symm z)) (e x) ∧
      AnalysisToolkit.dbar (fun z ↦ ψ b (e.symm z) * c a b (e.symm z)) (e x) =
        c a b x * D b := by
    intro b
    have h1 := differentiableAt_of_isSmoothOn_univ (hχs b) he hxe
    by_cases hb : x ∈ tsupport (χ b)
    · have h2 : DifferentiableAt ℂ (c a b ∘ e.symm) (e x) :=
        differentiableAt_comp_symm he (hopen a b) (hhol a b) (e.map_source hxe)
          (by rw [e.left_inv hxe]; exact ⟨⟨hxa, hχU b hb⟩, hxS⟩)
      refine ⟨h1.mul (h2.restrictScalars ℝ), ?_⟩
      change AnalysisToolkit.dbar (fun z ↦ (ψ b ∘ e.symm) z * (c a b ∘ e.symm) z) (e x) = _
      rw [AnalysisToolkit.dbar_mul h1 (h2.restrictScalars ℝ),
        AnalysisToolkit.dbar_eq_zero_of_differentiableAt h2, mul_zero, add_zero,
        Function.comp_apply, e.left_inv hxe, mul_comm]
    · have h0 : (fun y ↦ ψ b y * c a b y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [ψ_zero b hb] with y hy
        rw [hy, zero_mul]
      have h0' : (fun z ↦ ψ b (e.symm z) * c a b (e.symm z)) =ᶠ[𝓝 (e x)] fun _ ↦ 0 := by
        have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
          simpa only [e.left_inv hxe] using (e.continuousAt_symm (e.map_source hxe)).tendsto
        exact ht.eventually h0
      refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq h0', ?_⟩
      rw [AnalysisToolkit.dbar_congr h0', AnalysisToolkit.dbar_const, D_zero b hb, mul_zero]
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ)
    fun b (_ : b ∈ Finset.univ) ↦ (hterm b).1.hasFDerivAt
  refine ⟨hsum.differentiableAt, ?_⟩
  have hds : AnalysisToolkit.dbar ((fun x ↦ ∑ b, ψ b x * c a b x) ∘ e.symm) (e x)
      = ∑ b, c a b x * D b := by
    rw [Finset.sum_congr rfl fun b _ ↦ (hterm b).2.symm]
    change AnalysisToolkit.dbar (fun z ↦ ∑ b, ψ b (e.symm z) * c a b (e.symm z)) (e x) = _
    simp only [AnalysisToolkit.dbar, hsum.fderiv, _root_.sum_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  have hD0 : ∑ b, D b = 0 := by
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun b (_ : b ∈ Finset.univ) ↦
      (differentiableAt_of_isSmoothOn_univ (hχs b) he hxe).hasFDerivAt
    have h2 : (fun y ↦ ∑ b, ψ b y) =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [hO.mem_nhds (hSO hxS)] with y hy
      simp only [ψ, ← Complex.ofReal_sum, hχO y hy, Complex.ofReal_one]
    have h3 : AnalysisToolkit.dbar ((fun y ↦ ∑ b, ψ b y) ∘ e.symm) (e x) = 0 :=
      dbar_comp_symm_eq_zero h2 hxe
    rw [← h3]
    change _ = AnalysisToolkit.dbar (fun z ↦ ∑ b, (ψ b ∘ e.symm) z) (e x)
    simp only [D, AnalysisToolkit.dbar]
    rw [h1.fderiv]
    simp only [_root_.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  have hinner : ∀ a', ∑ b, ψ a' x * c a' b x * D b = ψ a' x * ∑ b, c a b x * D b := by
    intro a'
    by_cases ha' : χ a' x = 0
    · simp [ψ, ha']
    have hxa' : x ∈ U a' := hχU a' (subset_closure ha')
    have h1 : ∀ b, c a' b x * D b = c a' a x * D b + c a b x * D b := by
      intro b
      by_cases hb : x ∈ tsupport (χ b)
      swap
      · simp [D_zero b hb]
      rw [← add_mul, hcc a' a b x hxa' hxa (hχU b hb) hxS]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun b _ ↦ h1 b, Finset.sum_add_distrib, ← Finset.mul_sum, hD0,
      mul_zero, zero_add]
  have h1 : ∑ a', ψ a' x = 1 := by
    simp only [ψ, ← Complex.ofReal_sum, hχO x (hSO hxS), Complex.ofReal_one]
  rw [hds, hω, Finset.sum_congr rfl fun a' _ ↦ hinner a', ← Finset.sum_mul, h1, one_mul]

omit [T2Space X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The length of `∑ χ_a c_ab ∂̄χ_b` is at most the sum of the lengths of the forms `∂̄χ_b`. -/
private theorem length_le_sum_length_dbar (V : Set X) {ι : Type}
    [Fintype ι] {χ : ι → X → ℝ} (hχ0 : ∀ a x, 0 ≤ χ a x) (hχ1 : ∀ x, ∑ a, χ a x ≤ 1)
    {c : ι → ι → X → ℂ} (hc : ∀ a b x, ‖c a b x‖ ≤ 1) {ω : Form01 X}
    (hω : ∀ (e : OpenPartialHomeomorph X ℂ) x, ω.coeff e x = ∑ a, ∑ b,
      (χ a x : ℂ) * c a b x * AnalysisToolkit.dbar ((fun y ↦ (χ b y : ℂ)) ∘ e.symm) (e x))
    (x : X) : ω.length V x ≤ ∑ b, (Form01.dbar fun y ↦ (χ b y : ℂ)).length V x := by
  set D : ι → ℂ := fun b ↦
    AnalysisToolkit.dbar ((fun y ↦ (χ b y : ℂ)) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
  have hnorm : ‖ω.coeff (chartAt ℂ x) x‖ ≤ ∑ b, ‖D b‖ := by
    rw [hω]
    calc ‖∑ a, ∑ b, (χ a x : ℂ) * c a b x * D b‖ ≤ ∑ a, χ a x * ∑ b, ‖D b‖ := by
          refine norm_sum_le_of_le _ fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine norm_sum_le_of_le _ fun b _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hχ0 a x)]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hχ0 a x) (hc a b x))
            (norm_nonneg _)
      _ ≤ ∑ b, ‖D b‖ := by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hχ1 x)
  calc ω.length V x
      ≤ ENNReal.ofReal (∑ b, ‖D b‖) / hypDensity V (chartAt ℂ x) x :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hnorm) _
    _ = ∑ b, (Form01.dbar fun y ↦ (χ b y : ℂ)).length V x := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _, div_eq_mul_inv,
          Finset.sum_mul]
        rfl

omit [T2Space X] in
/-- The form `∑ χ_a c_ab ∂̄χ_b` of a holomorphic Cousin datum is smooth on `S`. -/
private theorem isSmoothOn_cousin_form {S : Set X} (hS : IsOpen S) {ι : Type} [Fintype ι]
    {U : ι → Set X} (hU : ∀ a, IsOpen (U a)) {χ : ι → X → ℝ}
    (hχs : ∀ a, IsSmoothOn univ fun x ↦ (χ a x : ℂ)) (hχU : ∀ a, tsupport (χ a) ⊆ U a)
    {c : ι → ι → X → ℂ} (hself : ∀ a x, c a a x = 0)
    (hhol : ∀ a b, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c a b) (U a ∩ U b ∩ S)) :
    (∑ a, ∑ b, Form01.mulFun (fun x ↦ (χ a x : ℂ) * c a b x)
      (Form01.dbar fun x ↦ (χ b x : ℂ))).IsSmoothOn S := by
  set ψ : ι → X → ℂ := fun a x ↦ (χ a x : ℂ)
  have ψ_zero : ∀ a x, x ∉ tsupport (χ a) → ψ a =ᶠ[𝓝 x] fun _ ↦ 0 := fun a x hx ↦ by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp [ψ, hy]
  have hopen : ∀ a b, IsOpen (U a ∩ U b ∩ S) := fun a b ↦ ((hU a).inter (hU b)).inter hS
  refine Form01.IsSmoothOn.sum fun a _ ↦ Form01.IsSmoothOn.sum fun b _ ↦ ?_
  refine Form01.isSmoothOn_mulFun_of_locally hS fun x hx ↦ ?_
  by_cases hab : a = b
  · subst hab
    exact ⟨univ, isOpen_univ, mem_univ _, Or.inr fun y _ e _ _ ↦ by simp [hself]⟩
  by_cases ha : x ∈ tsupport (χ a)
  swap
  · refine ⟨(tsupport (χ a))ᶜ, (isClosed_tsupport _).isOpen_compl, ha, Or.inr fun y hy e _ _ ↦ ?_⟩
    simp [image_eq_zero_of_notMem_tsupport hy]
  by_cases hb : x ∈ tsupport (χ b)
  swap
  · refine ⟨(tsupport (χ b))ᶜ, (isClosed_tsupport _).isOpen_compl, hb,
      Or.inr fun y hy e _ hye ↦ ?_⟩
    change _ * AnalysisToolkit.dbar (ψ b ∘ e.symm) (e y) = 0
    rw [dbar_comp_symm_eq_zero (ψ_zero b y hy) hye, mul_zero]
  refine ⟨U a ∩ U b ∩ S, hopen a b, ⟨⟨hχU a ha, hχU b hb⟩, hx⟩, Or.inl ⟨?_, ?_⟩⟩
  · exact (isSmoothOn_iff (hopen a b)).2 fun e he ↦
      ((isSmoothOn_iff (hopen a b)).1 ((hχs a).mono (subset_univ _)) e he).mul
        ((isSmoothOn_iff (hopen a b)).1 ((hhol a b).isSmoothOn (hopen a b)) e he)
  · exact (Form01.isSmoothOn_dbar isOpen_univ (hχs b)).mono (subset_univ _)

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The form of a Cousin datum vanishes where no two different members of the partition of unity
are supported. -/
private theorem sum_sum_dbar_eq_zero {ι : Type} [Fintype ι] {χ : ι → X → ℝ}
    {c : ι → ι → X → ℂ} (hself : ∀ a x, c a a x = 0) {e : OpenPartialHomeomorph X ℂ} {x : X}
    (hx : x ∈ e.source)
    (h : ∀ a b, a ≠ b → x ∈ tsupport (χ a) → x ∈ tsupport (χ b) → False) :
    ∑ a, ∑ b, (χ a x : ℂ) * c a b x *
      AnalysisToolkit.dbar ((fun y ↦ (χ b y : ℂ)) ∘ e.symm) (e x) = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hab : a = b
  · subst hab
    simp [hself]
  by_cases ha : x ∈ tsupport (χ a)
  swap
  · simp [image_eq_zero_of_notMem_tsupport ha]
  have hb : (fun y ↦ (χ b y : ℂ)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (h a b hab ha)] with y hy
    simp [hy]
  rw [dbar_comp_symm_eq_zero hb hx, mul_zero]

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [TopologicalSpace X] in
/-- A combination of numbers of norm at most `1` with nonnegative coefficients of sum at most `1`
has norm at most `1`. -/
private theorem norm_sum_mul_le_one {ι : Type} [Fintype ι] {t : ι → ℝ} (ht : ∀ d, 0 ≤ t d)
    (hsum : ∑ d, t d ≤ 1) {c : ι → ℂ} (hc : ∀ d, ‖c d‖ ≤ 1) : ‖∑ d, (t d : ℂ) * c d‖ ≤ 1 := by
  refine (norm_sum_le_of_le _ fun d _ ↦ ?_).trans hsum
  rw [norm_mul, Complex.norm_of_nonneg (ht d)]
  exact mul_le_of_le_one_right (ht d) (hc d)

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [TopologicalSpace X] in
/-- The differences of the smooth solutions `∑ χ_d c_ad` are the cocycle. -/
private theorem sum_mul_sub_sum_mul_eq {ι : Type} [Fintype ι] {χ : ι → X → ℝ}
    {c : ι → ι → X → ℂ} {a b : ι} {x : X} (hχ : ∑ d, χ d x = 1)
    (h : ∀ d, χ d x ≠ 0 → c a d x - c b d x = c a b x) :
    ∑ d, (χ d x : ℂ) * c a d x - ∑ d, (χ d x : ℂ) * c b d x = c a b x := by
  have h1 : ∀ d, (χ d x : ℂ) * c a d x - (χ d x : ℂ) * c b d x = (χ d x : ℂ) * c a b x := by
    intro d
    by_cases hd : χ d x = 0
    · simp [hd]
    rw [← mul_sub, h d hd]
  have h2 : ∑ d, (χ d x : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hχ, Complex.ofReal_one]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun d _ ↦ h1 d, ← Finset.sum_mul, h2,
    one_mul]

/-- **The first Cousin problem with bounds.** On a finite open cover of the closure of `S` whose
members do not meet on the boundary of `S`, a holomorphic cocycle bounded by `1` is the coboundary
of holomorphic functions bounded by a constant that does not depend on the cocycle. -/
theorem exists_bounded_cousin {S : Set X} (hS : IsOpen S) (hc : IsCompact (closure S))
    (hH : HasFunction (closure S)) (hd : HasCompactDbar S) {ι : Type}
    [Finite ι] {U : ι → Set X} (hU : ∀ a, IsOpen (U a)) (hcov : closure S ⊆ ⋃ a, U a)
    (hfr : ∀ a b, a ≠ b → U a ∩ U b ∩ frontier S = ∅) :
    ∃ C : ℝ, ∀ c : ι → ι → X → ℂ,
      (∀ a b, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c a b) (U a ∩ U b ∩ S)) →
      (∀ a b, ∀ x ∈ U a ∩ U b ∩ S, ‖c a b x‖ ≤ 1) →
      (∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d ∩ S, c a b x + c b d x = c a d x) →
      ∃ G : ι → X → ℂ, (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G a) (U a ∩ S)) ∧
        (∀ a, ∀ x ∈ U a ∩ S, ‖G a x‖ ≤ C) ∧
        ∀ a b, ∀ x ∈ U a ∩ U b ∩ S, G a x - G b x = c a b x := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨χ, hχs, hχ0, hχ1, hχU, O, hO, hLO, hχO⟩ := exists_partition_of_isCompact hc hU hcov
  set ψ : ι → X → ℂ := fun a x ↦ (χ a x : ℂ)
  set K : Set X := closure S ∩ ⋃ p : {p : ι × ι // p.1 ≠ p.2},
    tsupport (χ p.val.1) ∩ tsupport (χ p.val.2)
  have hKc : IsCompact K := hc.inter_right (isClosed_iUnion_of_finite fun _ ↦
    (isClosed_tsupport _).inter (isClosed_tsupport _))
  have hKS : K ⊆ S := by
    rintro x ⟨hx, hxp⟩
    obtain ⟨⟨⟨a, b⟩, hab⟩, ha, hb⟩ := mem_iUnion.1 hxp
    by_contra hxS
    have : x ∈ U a ∩ U b ∩ frontier S :=
      ⟨⟨hχU a ha, hχU b hb⟩, hS.frontier_eq ▸ ⟨hx, hxS⟩⟩
    rwa [hfr a b hab] at this
  have hM : ∀ b, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, (Form01.dbar (ψ b)).length S x ≤ ENNReal.ofReal M :=
    fun b ↦ Form01.IsSmoothOn.exists_length_le hS hH
      ((Form01.isSmoothOn_dbar isOpen_univ (hχs b)).mono (subset_univ _)) hKc hKS
  choose M hM0 hM using hM
  obtain ⟨CK, -, hCK⟩ := hd K hKS hKc
  refine ⟨1 + CK * ∑ b, M b, fun c hch hcb hcc ↦ ?_⟩
  set c0 : ι → ι → X → ℂ := fun a b ↦ (U a ∩ U b ∩ S).indicator (c a b)
  have c0_of : ∀ a b x, x ∈ U a → x ∈ U b → x ∈ S → c0 a b x = c a b x := fun a b x ha hb hx ↦
    indicator_of_mem (show x ∈ U a ∩ U b ∩ S from ⟨⟨ha, hb⟩, hx⟩) _
  have c0_self : ∀ a x, c0 a a x = 0 := fun a x ↦ by
    by_cases h : x ∈ U a ∩ U a ∩ S
    · rw [c0_of a a x h.1.1 h.1.1 h.2]
      have h3 := hcc a a a x ⟨⟨h.1, h.1.1⟩, h.2⟩
      exact add_eq_left.1 h3
    · exact indicator_of_notMem h _
  have c0_le : ∀ a b x, ‖c0 a b x‖ ≤ 1 := fun a b x ↦ by
    by_cases h : x ∈ U a ∩ U b ∩ S
    · rw [c0_of a b x h.1.1 h.1.2 h.2]
      exact hcb a b x h
    · simp [c0, indicator_of_notMem h]
  have c0_hol : ∀ a b, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c0 a b) (U a ∩ U b ∩ S) := fun a b ↦
    (hch a b).congr fun x hx ↦ indicator_of_mem hx _
  -- the form
  set s : ι → X → ℂ := fun a x ↦ ∑ b, ψ b x * c0 a b x
  set ω : Form01 X :=
    ∑ a, ∑ b, Form01.mulFun (fun x ↦ ψ a x * c0 a b x) (Form01.dbar (ψ b)) with hω
  have ω_coeff : ∀ (e : OpenPartialHomeomorph X ℂ) x, ω.coeff e x = ∑ a, ∑ b,
      ψ a x * c0 a b x * AnalysisToolkit.dbar (ψ b ∘ e.symm) (e x) := fun e x ↦ by
    simp only [hω, Form01.coeff_sum]
    rfl
  have hsmooth : ω.IsSmoothOn S := isSmoothOn_cousin_form hS hU hχs hχU c0_self c0_hol
  have hzero : ∀ e ∈ charts X, ∀ x ∈ e.source ∩ S, x ∉ K → ω.coeff e x = 0 := by
    intro e _ x hx hxK
    rw [ω_coeff]
    exact sum_sum_dbar_eq_zero c0_self hx.1 fun a b hab ha hb ↦
      hxK ⟨subset_closure hx.2, mem_iUnion.2 ⟨⟨(a, b), hab⟩, ha, hb⟩⟩
  -- the length of the form
  have hB0 : 0 ≤ ∑ b, M b := Finset.sum_nonneg fun b _ ↦ hM0 b
  have hlen : ∀ x ∈ S, ω.length S x ≤ ENNReal.ofReal (∑ b, M b) := by
    intro x hx
    have hxs := mem_chart_source ℂ x
    have he : chartAt ℂ x ∈ charts X := IsManifold.chart_mem_maximalAtlas x
    by_cases hxK : x ∈ K
    swap
    · rw [Form01.length, hzero _ he x ⟨hxs, hx⟩ hxK]
      simp
    calc ω.length S x ≤ ∑ b, (Form01.dbar (ψ b)).length S x :=
          length_le_sum_length_dbar S hχ0 hχ1 c0_le ω_coeff x
      _ ≤ ∑ b, ENNReal.ofReal (M b) := Finset.sum_le_sum fun b _ ↦ hM b x hxK
      _ = ENNReal.ofReal (∑ b, M b) := (ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hM0 b).symm
  obtain ⟨u, -, hu, huC⟩ := hCK ω hsmooth hzero _ hB0 hlen
  -- the smooth solution `s` of the Cousin problem solves the same equation
  have hsol : ∀ a, IsDbarSol (U a ∩ S) (s a) ω := isDbarSol_sum_mul hS hU hO
    (subset_closure.trans hLO) hχs hχU hχO c0_hol
    (fun a b d x ha hb hd hx ↦ by
      rw [c0_of a b x ha hb hx, c0_of b d x hb hd hx, c0_of a d x ha hd hx]
      exact hcc a b d x ⟨⟨⟨ha, hb⟩, hd⟩, hx⟩) ω_coeff
  refine ⟨fun a ↦ s a - u, fun a ↦ ?_, fun a x hx ↦ ?_, fun a b x hx ↦ ?_⟩
  · have hu' : IsDbarSol (U a ∩ S) u ω := fun e he x hx ↦ hu e he x ⟨hx.1, hx.2.2⟩
    have h := (hsol a).sub hu'
    rw [sub_self] at h
    exact (isDbarSol_zero_iff ((hU a).inter hS)).1 h
  · exact (norm_sub_le _ _).trans (add_le_add
      (norm_sum_mul_le_one (fun d ↦ hχ0 d x) (hχ1 x) fun d ↦ c0_le a d x) (huC x hx.2))
  · obtain ⟨⟨hxa, hxb⟩, hxS⟩ := hx
    change s a x - u x - (s b x - u x) = c a b x
    rw [sub_sub_sub_cancel_right, ← c0_of a b x hxa hxb hxS]
    refine sum_mul_sub_sum_mul_eq (c := c0) (hχO x (hLO (subset_closure hxS))) fun d hd ↦ ?_
    have hxd : x ∈ U d := hχU d (subset_closure hd)
    rw [c0_of a d x hxa hxd hxS, c0_of b d x hxb hxd hxS, c0_of a b x hxa hxb hxS,
      ← hcc a b d x ⟨⟨⟨hxa, hxb⟩, hxd⟩, hxS⟩, add_sub_cancel_right]

end FRS
