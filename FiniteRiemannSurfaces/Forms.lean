/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Defs

/-!
# (0,1)-forms, the equation `∂̄u = ω`, smooth functions (blueprint M01)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

variable (X) in
/-- The charts used everywhere: the maximal atlas. -/
noncomputable abbrev charts : Set (OpenPartialHomeomorph X ℂ) := IsManifold.maximalAtlas 𝓘(ℂ) 1 X

/-- Real smooth functions on `U`. -/
def IsSmoothOn (U : Set X) (u : X → ℂ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) u U

variable (X) in
@[ext] structure Form01 where
  coeff : OpenPartialHomeomorph X ℂ → X → ℂ
  change : ∀ e ∈ charts X, ∀ e' ∈ charts X, ∀ x ∈ e.source, x ∈ e'.source →
    coeff e x = coeff e' x * conj (deriv (e' ∘ e.symm) (e x))

namespace Form01

/-- Multiplication by a function (constants included). -/
noncomputable def mulFun (a : X → ℂ) (ω : Form01 X) : Form01 X :=
  ⟨fun e x ↦ a x * ω.coeff e x, fun e he e' he' x hx hx' ↦ by
    rw [ω.change e he e' he' x hx hx', mul_assoc]⟩

noncomputable instance : Zero (Form01 X) := ⟨⟨fun _ _ ↦ 0, by simp⟩⟩
noncomputable instance : Add (Form01 X) :=
  ⟨fun ω η ↦ ⟨fun e x ↦ ω.coeff e x + η.coeff e x, fun e he e' he' x hx hx' ↦ by
    rw [ω.change e he e' he' x hx hx', η.change e he e' he' x hx hx', add_mul]⟩⟩
noncomputable instance : Neg (Form01 X) :=
  ⟨fun ω ↦ ⟨fun e x ↦ -ω.coeff e x, fun e he e' he' x hx hx' ↦ by
    rw [ω.change e he e' he' x hx hx', neg_mul]⟩⟩
noncomputable instance : Sub (Form01 X) :=
  ⟨fun ω η ↦ ⟨fun e x ↦ ω.coeff e x - η.coeff e x, fun e he e' he' x hx hx' ↦ by
    rw [ω.change e he e' he' x hx hx', η.change e he e' he' x hx hx', sub_mul]⟩⟩
noncomputable instance : SMul ℂ (Form01 X) := ⟨fun c ω ↦ ω.mulFun fun _ ↦ c⟩
noncomputable instance : SMul ℕ (Form01 X) := ⟨fun n ω ↦ ω.mulFun fun _ ↦ n⟩
noncomputable instance : SMul ℤ (Form01 X) := ⟨fun n ω ↦ ω.mulFun fun _ ↦ n⟩

theorem coeff_injective : Function.Injective (coeff : Form01 X → _) := fun _ _ h ↦ Form01.ext h

noncomputable instance : AddCommGroup (Form01 X) :=
  coeff_injective.addCommGroup coeff rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by ext; exact (nsmul_eq_mul _ _).symm)
    (fun _ _ ↦ by ext; exact (zsmul_eq_mul _ _).symm)

/-- The coefficients, as an additive map. -/
noncomputable def coeffHom : Form01 X →+ (OpenPartialHomeomorph X ℂ → X → ℂ) where
  toFun := coeff
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable instance : Module ℂ (Form01 X) :=
  coeff_injective.module ℂ coeffHom fun _ _ ↦ rfl

theorem coeff_sum {ι : Type} (s : Finset ι) (ω : ι → Form01 X) (e : OpenPartialHomeomorph X ℂ)
    (x : X) : (∑ i ∈ s, ω i).coeff e x = ∑ i ∈ s, (ω i).coeff e x := by
  have h := congrFun₂ (map_sum coeffHom ω s) e x
  rw [Finset.sum_apply, Finset.sum_apply] at h
  exact h

/-- The form `∂̄u`; the coefficient is `0` where `u` is not real differentiable. -/
noncomputable def dbar [IsManifold 𝓘(ℂ) 1 X] (u : X → ℂ) : Form01 X :=
  ⟨fun e x ↦ AnalysisToolkit.dbar (u ∘ e.symm) (e x), sorry⟩

/-- The length for the metric of `V`. -/
noncomputable def length (V : Set X) (ω : Form01 X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal ‖ω.coeff (chartAt ℂ x) x‖ / hypDensity V (chartAt ℂ x) x

def IsSmoothOn (ω : Form01 X) (U : Set X) : Prop :=
  ∀ e ∈ charts X, ContDiffOn ℝ (⊤ : ℕ∞) (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' U)

/-- Data with support in `K`, measurable and locally bounded. -/
structure IsAdm (K : Set X) (ω : Form01 X) : Prop where
  eq_zero : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∉ K → ω.coeff e x = 0
  meas : ∀ e ∈ charts X, Measurable (e.target.indicator (ω.coeff e ∘ e.symm))
  bdd : ∀ e ∈ charts X, ∀ L ⊆ e.source, IsCompact L → ∃ M : ℝ, ∀ x ∈ L, ‖ω.coeff e x‖ ≤ M

end Form01

/-- `∂̄u = ω` on `S`, for functions that are real differentiable. -/
def IsDbarSol (S : Set X) (u : X → ℂ) (ω : Form01 X) : Prop :=
  ∀ e ∈ charts X, ∀ x ∈ e.source ∩ S, DifferentiableAt ℝ (u ∘ e.symm) (e x) ∧
    AnalysisToolkit.dbar (u ∘ e.symm) (e x) = ω.coeff e x

/-- `∂̄u = ω` on `S` in the sense of distributions, in every chart. -/
def IsWeakSol (S : Set X) (u : X → ℂ) (ω : Form01 X) : Prop :=
  ∀ e ∈ charts X, IsWeakDbarSol (e.target ∩ e.symm ⁻¹' S) (u ∘ e.symm) (ω.coeff e ∘ e.symm)

/-- A holomorphic function on a neighbourhood of `A`, bounded on `A`, nowhere locally constant. -/
def HasFunction (A : Set X) : Prop :=
  ∃ (H : X → ℂ) (W : Set X) (M : ℝ), IsOpen W ∧ A ⊆ W ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H W ∧
    (∀ x ∈ A, ‖H x‖ ≤ M) ∧ ∀ x ∈ W, ∀ c : ℂ, ∀ᶠ y in 𝓝[≠] x, H y ≠ c

def IsHarmonicOn (u : X → ℝ) (U : Set X) : Prop :=
  ∀ e ∈ charts X, InnerProductSpace.HarmonicOnNhd (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' U)

/-- Conclusion of Lemma 3: bounded solutions for smooth data with compact support. -/
def HasCompactDbar (V : Set X) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : Form01 X, ω.IsSmoothOn V →
    (∀ e ∈ charts X, ∀ x ∈ e.source ∩ V, x ∉ K → ω.coeff e x = 0) →
    ∀ B : ℝ, 0 ≤ B → (∀ x ∈ V, ω.length V x ≤ ENNReal.ofReal B) →
    ∃ u : X → ℂ, IsSmoothOn V u ∧ IsDbarSol V u ω ∧ ∀ x ∈ V, ‖u x‖ ≤ C * B

theorem HasFunction.mono {A B : Set X} (h : HasFunction B) (hAB : A ⊆ B) : HasFunction A := by
  obtain ⟨H, W, M, h1, h2, h3, h4, h5⟩ := h
  exact ⟨H, W, M, h1, hAB.trans h2, h3, fun x hx ↦ h4 x (hAB hx), h5⟩
theorem hasFunction_closedBall : HasFunction (closedBall (0 : ℂ) 1) := sorry

section Smooth
variable [IsManifold 𝓘(ℂ) 1 X] {U V : Set X} {u v a : X → ℂ} {ω η : Form01 X}

theorem isSmoothOn_iff (hU : IsOpen U) : IsSmoothOn U u ↔ ∀ e ∈ charts X,
    ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := sorry
theorem _root_.MDifferentiableOn.isSmoothOn (hU : IsOpen U)
    (h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u U) : IsSmoothOn U u := sorry

namespace Form01
theorem isSmoothOn_of_chart (hU : IsOpen U) (h : ∀ x ∈ U, ∃ e ∈ charts X, x ∈ e.source ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (ω.coeff e ∘ e.symm) (e x)) : ω.IsSmoothOn U := sorry
theorem isSmoothOn_of_locally (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ ω.IsSmoothOn O) : ω.IsSmoothOn U := sorry
theorem IsSmoothOn.mono (h : ω.IsSmoothOn V) (hUV : U ⊆ V) : ω.IsSmoothOn U := sorry
theorem isSmoothOn_dbar (hU : IsOpen U) (h : FRS.IsSmoothOn U u) : (dbar u).IsSmoothOn U := sorry
theorem IsSmoothOn.add (h : ω.IsSmoothOn U) (h' : η.IsSmoothOn U) : (ω + η).IsSmoothOn U := sorry
theorem IsSmoothOn.sub (h : ω.IsSmoothOn U) (h' : η.IsSmoothOn U) : (ω - η).IsSmoothOn U := sorry
theorem IsSmoothOn.sum {ι : Type} {s : Finset ι} {ω : ι → Form01 X}
    (h : ∀ i ∈ s, (ω i).IsSmoothOn U) : (∑ i ∈ s, ω i).IsSmoothOn U := sorry
theorem IsSmoothOn.mulFun (hU : IsOpen U) (ha : FRS.IsSmoothOn U a) (h : ω.IsSmoothOn U) :
    (ω.mulFun a).IsSmoothOn U := sorry
/-- Near each point the factors are smooth, or the product is zero. -/
theorem isSmoothOn_mulFun_of_locally (hU : IsOpen U) (h : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧
    ((FRS.IsSmoothOn O a ∧ ω.IsSmoothOn O) ∨
      ∀ y ∈ O, ∀ e ∈ charts X, y ∈ e.source → a y * ω.coeff e y = 0)) :
    (ω.mulFun a).IsSmoothOn U := sorry
theorem length_eq {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {x : X} (hx : x ∈ e.source) :
    ω.length V x = ENNReal.ofReal ‖ω.coeff e x‖ / hypDensity V e x := sorry
end Form01

theorem IsSmoothOn.isDbarSol (hU : IsOpen U) (h : IsSmoothOn U u) :
    IsDbarSol U u (Form01.dbar u) := sorry
theorem IsDbarSol.add (h : IsDbarSol U u ω) (h' : IsDbarSol U v η) :
    IsDbarSol U (u + v) (ω + η) := sorry
theorem IsDbarSol.sub (h : IsDbarSol U u ω) (h' : IsDbarSol U v η) :
    IsDbarSol U (u - v) (ω - η) := sorry
theorem IsDbarSol.holo_mul (hU : IsOpen U) (ha : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a U)
    (h : IsDbarSol U u ω) : IsDbarSol U (a * u) (ω.mulFun a) := sorry
theorem isDbarSol_zero_iff (hU : IsOpen U) :
    IsDbarSol U u 0 ↔ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u U := sorry

/-- A partition of unity near a compact set; `X` need not be `σ`-compact. -/
theorem exists_partition_of_isCompact [T2Space X] {L : Set X} (hL : IsCompact L) {ι : Type}
    [Fintype ι] {U : ι → Set X} (hU : ∀ a, IsOpen (U a)) (hLU : L ⊆ ⋃ a, U a) :
    ∃ χ : ι → X → ℝ, (∀ a, IsSmoothOn univ fun x ↦ (χ a x : ℂ)) ∧ (∀ a x, 0 ≤ χ a x) ∧
      (∀ x, ∑ a, χ a x ≤ 1) ∧ (∀ a, tsupport (χ a) ⊆ U a) ∧
      ∃ O, IsOpen O ∧ L ⊆ O ∧ ∀ x ∈ O, ∑ a, χ a x = 1 := sorry
end Smooth

end FRS
