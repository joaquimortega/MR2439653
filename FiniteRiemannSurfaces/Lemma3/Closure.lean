/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Defs

/-!
# A point outside the closure of a finite surface (Lemma 3, Step 0)

The closure of an open finite Riemann surface is not the whole compact surface.
-/

@[expose] public section

open Set

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The closure of a finite surface misses some point, taken in the outer half of a collar. -/
theorem FiniteSurface.exists_notMem_closure (S : FiniteSurface X) : ∃ p, p ∉ closure S.carrier := by
  let i : Fin S.numEnds := ⟨0, S.numEnds_pos⟩
  obtain ⟨h0, h1⟩ := S.inner_mem i
  have h2 : 1 < (S.inner i)⁻¹ := (one_lt_inv₀ h0).2 h1
  let t : ℝ := (1 + (S.inner i)⁻¹) / 2
  have ht1 : 1 < t := by simp only [t]; linarith
  have ht2 : t < (S.inner i)⁻¹ := by simp only [t]; linarith
  have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have ht : (t : ℂ) ∈ (S.collar i).target := by
    rw [S.collar_target, mem_ofPred_eq, hn]; exact ⟨by linarith, ht2⟩
  have hs := (S.collar i).map_target ht
  have hv : ‖S.collar i ((S.collar i).symm t)‖ = t := by rw [(S.collar i).right_inv ht, hn]
  refine ⟨(S.collar i).symm t, ?_⟩
  rw [closure_eq_self_union_frontier, S.frontier_eq]
  rintro (h | h)
  · rw [S.mem_carrier_iff i _ hs, hv] at h; linarith
  · obtain ⟨j, hj, hj1⟩ := mem_iUnion.1 h
    rcases eq_or_ne j i with rfl | hne
    · rw [hv] at hj1; linarith
    · exact disjoint_left.1 (S.disjoint_collar hne) hj hs
end FRS
