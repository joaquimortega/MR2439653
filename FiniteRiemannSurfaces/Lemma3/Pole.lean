/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Lemma3.Finiteness
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A meromorphic function with a simple pole at one point (Lemma 3, Steps 1-3)

For two points `w ≠ p` of a compact Riemann surface there is a meromorphic function with a
simple pole at `w` and no other pole except perhaps at `p`.

The finiteness of `H¹` and Riemann-Roch are those of `FiniteRiemannSurfaces.Lemma3.Finiteness`.
-/

@[expose] public section

open CategoryTheory Opposite TauCeti.Topology
open scoped Manifold

namespace FRS

open TauCeti.RiemannSurface TauCeti.AlgebraicGeometry

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- Step 1. Multiplication by `g ≠ 0` is surjective on `H¹`. -/
private theorem mul_surjective {E E₁ : WeilDivisor X} {g : MeromorphicFunction X} (hg0 : g ≠ 0)
    (hg : ∀ x, ((E x - E₁ x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g) :
    Function.Surjective (divisorCechCohomologyMeromorphicMul g hg 1) := by
  intro y
  let E₂ := E₁ + (MeromorphicFunction.orderSystem X).principalDivisor
    (Additive.ofMul (Units.mk0 g hg0))
  have hEE₂ : E ≤ E₂ := fun x ↦ by
    have := MeromorphicFunction.order_eq_principalDivisor_mk0 hg0 x ▸ hg x
    simp only [E₂, Finsupp.add_apply]
    norm_cast at this
    omega
  have hginv (x : X) : ((E₁ x - E₂ x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g⁻¹ := by
    rw [(MeromorphicFunction.order x).map_inv,
      MeromorphicFunction.order_eq_principalDivisor_mk0 hg0]
    simp [E₂, sub_add_cancel_left]
  have hg2 (x : X) : ((E₂ x - E₁ x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g := by
    rw [MeromorphicFunction.order_eq_principalDivisor_mk0 hg0]
    simp [E₂]
  obtain ⟨x, hx⟩ := divisorCechCohomologyMapOfLE_one_surjective hEE₂
    (divisorCechCohomologyMeromorphicMul g⁻¹ hginv 1 y)
  refine ⟨x, ?_⟩
  rw [← divisorCechCohomologyMeromorphicMul_divisorCechCohomologyMapOfLE_apply hEE₂ g hg2, hx,
    divisorCechCohomologyMeromorphicMul_comp_apply]
  simp only [inv_mul_cancel₀ hg0, divisorCechCohomologyMeromorphicMul_one (le_refl E₁),
    divisorCechCohomologyMapOfLE_refl, LinearMap.id_apply]

/-- Step 2. `H¹(X, 𝒪_{n[p]}) = 0` for some `n`: the pole can be put at any point `p`. -/
private theorem exists_subsingleton_nsmul (p : X) :
    ∃ n : ℕ, Subsingleton (divisorCechCohomology (n • WeilDivisor.ofPoint p) 1) := by
  let a (k : ℕ) : ℕ := Module.finrank ℂ (divisorCechCohomology (k • WeilDivisor.ofPoint p) 1)
  let N := Function.argmin a
  refine ⟨N, ?_⟩
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  -- a nonconstant function with poles at `p` only
  let D : WeilDivisor X := (analyticGenus X + 1) • WeilDivisor.ofPoint p
  have hdeg : WeilDivisor.degree D = analyticGenus X + 1 := by
    simp [D, map_nsmul, WeilDivisor.degree_ofPoint]
  have h : WeilDivisor.degree D + 1 - analyticGenus X ≤
      (Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) : ℤ) := by
    have := finrank_divisorSheaf_euler_characteristic D
    omega
  rw [(divisorSheafSectionsEquiv _ ⊤).finrank_eq] at h
  obtain ⟨s, hs⟩ := divisorSections.exists_toMeromorphic_notMem_range_algebraMap D (by omega)
  set f := divisorSections.toMeromorphic D s
  set E : WeilDivisor X := N • WeilDivisor.ofPoint p
  let E₁ : WeilDivisor X := (N + (analyticGenus X + 1)) • WeilDivisor.ofPoint p
  have hE₁ : E₁ = E + D := add_nsmul _ _ _
  have hle : E ≤ E₁ := by
    rw [hE₁]; exact le_add_of_nonneg_right (nsmul_nonneg (WeilDivisor.ofPoint_nonneg p) _)
  have hfo (x : X) : ((E x - E₁ x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x f := by
    have := divisorSections.neg_le_order_toMeromorphic s x
    have h2 : E x - E₁ x = -D x := by rw [hE₁, Finsupp.add_apply]; ring
    rw [h2]; exact this
  have hsurj := divisorCechCohomologyMapOfLE_one_surjective hle
  have hinj : Function.Injective (divisorCechCohomologyMapOfLE hle 1) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Function.argmin_le a _).antisymm (finrank_divisorCechCohomology_one_le_of_le hle))).2 hsurj
  let e := LinearEquiv.ofBijective (divisorCechCohomologyMapOfLE hle 1) ⟨hinj, hsurj⟩
  let T := e.symm.toLinearMap ∘ₗ divisorCechCohomologyMeromorphicMul f hfo 1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hcb := sub_le_order_algebraMap hle c
  have hg0 : f - algebraMap ℂ _ c ≠ 0 := sub_ne_zero.2 fun h ↦ hs ⟨c, h.symm⟩
  have hM := mul_surjective hg0
    (fun x ↦ (le_min (hfo x) (hcb x)).trans ((MeromorphicFunction.order x).map_sub _ _))
  rw [divisorCechCohomologyMeromorphicMul_sub f _ hfo hcb,
    divisorCechCohomologyMeromorphicMul_algebraMap hle] at hM
  have hTc : Function.Surjective (T - c • (LinearMap.id : _ →ₗ[ℂ] divisorCechCohomology E 1)) := by
    intro y
    obtain ⟨x, hx⟩ := hM (e y)
    refine ⟨x, e.injective ?_⟩
    rw [← hx]
    simp [T, e]; rfl
  have hTi : Function.Injective (T - c • (LinearMap.id : _ →ₗ[ℂ] divisorCechCohomology E 1)) :=
    LinearMap.injective_iff_surjective.2 hTc
  refine hv.2 (hTi ?_)
  rw [map_zero, LinearMap.sub_apply, hv.apply_eq_smul]
  simp

/-- Step 3. For `w ≠ p` there is a meromorphic function with a simple pole at `w` and no other
pole except perhaps at `p`. -/
theorem exists_simple_pole {p w : X} (hw : w ≠ p) :
    ∃ q : MeromorphicFunction X, MeromorphicFunction.order w q = ((-1 : ℤ) : WithTop ℤ) ∧
      ∀ x, x ≠ p → x ≠ w → q x ≠ OnePoint.infty := by
  classical
  obtain ⟨n, hn⟩ := exists_subsingleton_nsmul p
  set D : WeilDivisor X := n • WeilDivisor.ofPoint p
  have h0 : Module.finrank ℂ (divisorCechCohomology D 1) = 0 := Module.finrank_zero_of_subsingleton
  have h1 := finrank_divisorSheaf_euler_characteristic D
  have h2 := finrank_divisorSheaf_euler_characteristic (D + WeilDivisor.ofPoint w)
  have h3 := finrank_divisorCechCohomology_one_le_of_le (WeilDivisor.le_add_ofPoint D w)
  rw [map_add, WeilDivisor.degree_ofPoint] at h2
  rw [(divisorSheafSectionsEquiv _ ⊤).finrank_eq] at h1 h2
  obtain ⟨q, hqw, hq⟩ := MeromorphicFunction.exists_order_eq_neg_of_finrank_lt
    (D := D) (x := w) (by omega)
  have hpw (x : X) (hx : x ≠ p) : D x = 0 := by
    have : WeilDivisor.ofPoint p x = 0 := WeilDivisor.coeff_ofPoint_of_ne hx
    simp [D, this]
  refine ⟨q, by simpa [hpw w hw] using hqw, fun x hxp hxw ↦ ?_⟩
  have hx : WeilDivisor.ofPoint w x = 0 := WeilDivisor.coeff_ofPoint_of_ne hxw
  have := hq x
  rw [Finsupp.add_apply, hpw x hxp, hx] at this
  exact MeromorphicFunction.order_nonneg_iff.1 (by simpa using this)

end FRS
