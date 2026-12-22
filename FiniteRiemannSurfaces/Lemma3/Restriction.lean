/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.Bergman.Cochains
public import TauCeti.Analysis.Normed.Operator.Compact.Pi

/-!
# A compact restriction of square-integrable holomorphic cocycles (Lemma 3)

Restriction of Bergman classes to a relatively compact open set, and of square-integrable Čech
one-cocycles of the structure sheaf, as compact operators.

Adapted from Tau Ceti (Apache 2.0), files
`TauCeti/Analysis/Complex/HolomorphicFunctions/Bergman/Restriction.lean` and
`TauCeti/Analysis/Complex/RiemannSurface/Cohomology/Bergman/Cochains.lean`, because the Lean
kernel needs more than 8 GB to check `TauCeti.BergmanSpace.restrict` (a cast along an equality of
measures) when all bodies are visible.  Here the restriction is defined as the composite through
bounded holomorphic functions, without a cast.
-/

@[expose] public section

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.RiemannSurface
  TauCeti.RiemannSurface.ChartBergman
open OpenPartialHomeomorph (closure_imageOpens_subset isCompact_closure_imageOpens
  map_mem_imageOpens)

namespace FRS

section Plane

variable {U V : Opens ℂ}

/-- Restriction of a Bergman class to a relatively compact open subset, defined as the class of
the bounded holomorphic function obtained by restriction. -/
noncomputable def restrictBergman (hV : IsCompact (closure (V : Set ℂ)))
    (hVU : closure (V : Set ℂ) ⊆ U) : bergmanSpace ℂ U →L[ℂ] bergmanSpace ℂ V :=
  have : IsFiniteMeasure (volume.restrict (V : Set ℂ)) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne
  BergmanSpace.ofBounded.comp (BergmanSpace.restrictBounded hV hVU)

/-- The holomorphic representative is unchanged by restriction. -/
theorem representative_restrictBergman (hV : IsCompact (closure (V : Set ℂ)))
    (hVU : closure (V : Set ℂ) ⊆ U) (u : bergmanSpace ℂ U) {x : ℂ} (hx : x ∈ V) :
    WeightedBergmanSpace.representative (restrictBergman hV hVU u) x =
      WeightedBergmanSpace.representative u x := by
  have : IsFiniteMeasure (volume.restrict (V : Set ℂ)) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne
  refine (BergmanSpace.representative_ofBounded
    (BergmanSpace.restrictBounded hV hVU u) hx).trans ?_
  exact (BoundedHolomorphicFunctions.extend_apply _ ⟨x, hx⟩).trans
    (BergmanSpace.restrictBounded_apply hV hVU u ⟨x, hx⟩)

/-- Restriction to a relatively compact open set is a compact operator. -/
theorem isCompactOperator_restrictBergman (hV : IsCompact (closure (V : Set ℂ)))
    (hVU : closure (V : Set ℂ) ⊆ U) : IsCompactOperator (restrictBergman hV hVU) := by
  have : IsFiniteMeasure (volume.restrict (V : Set ℂ)) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne
  exact (BergmanSpace.isCompactOperator_restrictBounded (F := ℂ) hV hVU).clm_comp
    BergmanSpace.ofBounded

end Plane

section Cochains

variable {X : Type} [TopologicalSpace X] {ι : Type} [Finite ι]
  {e : ι → OpenPartialHomeomorph X ℂ} {W W' : ι → Opens X}
  (hW : ∀ i, (W i : Set X) ⊆ (e i).source) (hK : ∀ i, IsCompact (closure (W' i : Set X)))
  (hKW : ∀ i, closure (W' i : Set X) ⊆ W i)

include hW hK hKW

omit [Finite ι] in
/-- The chart images of the smaller overlaps are relatively compact in those of the larger. -/
theorem isCompact_and_subset (i j : ι) :
    IsCompact (closure ((e i).imageOpens (W' i ⊓ W' j) : Set ℂ)) ∧
      closure ((e i).imageOpens (W' i ⊓ W' j) : Set ℂ) ⊆ (e i).imageOpens (W i ⊓ W j) := by
  have h₁ : IsCompact (closure ((W' i ⊓ W' j : Opens X) : Set X)) :=
    (hK i).of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have h₂ : closure ((W' i ⊓ W' j : Opens X) : Set X) ⊆ (W i ⊓ W j : Opens X) :=
    fun x hx ↦ ⟨hKW i (closure_mono inter_subset_left hx),
      hKW j (closure_mono inter_subset_right hx)⟩
  have h₃ : closure ((W' i ⊓ W' j : Opens X) : Set X) ⊆ (e i).source :=
    h₂.trans (inf_subset_source hW i j)
  exact ⟨isCompact_closure_imageOpens h₁ h₃, closure_imageOpens_subset h₁ h₃ h₂⟩

/-- Componentwise restriction of one-cochains to a relatively compact family. -/
noncomputable def restrictCochains :
    ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) →L[ℂ]
      ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W' i ⊓ W' j))) :=
  ContinuousLinearMap.piMap fun i ↦ ContinuousLinearMap.piMap fun j ↦
    restrictBergman (isCompact_and_subset hW hK hKW i j).1 (isCompact_and_subset hW hK hKW i j).2

/-- Componentwise restriction of one-cochains is compact. -/
theorem isCompactOperator_restrictCochains :
    IsCompactOperator (restrictCochains hW hK hKW) := by
  refine IsCompactOperator.pi fun i ↦ IsCompactOperator.comp_clm
    (f := ContinuousLinearMap.piMap fun j ↦ restrictBergman
      (isCompact_and_subset hW hK hKW i j).1 (isCompact_and_subset hW hK hKW i j).2) ?_
    (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun i ↦ (j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) i)
  exact IsCompactOperator.pi fun j ↦
    (isCompactOperator_restrictBergman (isCompact_and_subset hW hK hKW i j).1
      (isCompact_and_subset hW hK hKW i j).2).comp_clm
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun j ↦ bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) j)

variable (hW' : ∀ i, (W' i : Set X) ⊆ (e i).source)

omit [Finite ι] in
/-- A restricted cocycle of the structure sheaf is a cocycle. -/
theorem restrictCochains_mem {ξ} (hξ : ξ ∈ cocycles₁ 1 hW) :
    restrictCochains hW hK hKW ξ ∈ cocycles₁ 1 hW' := by
  rw [mem_cocycles₁_iff] at hξ ⊢
  intro i j k x hx
  have hjk := map_mem_imageOpens (hW' j hx.1.2) (V := W' j ⊓ W' k) ⟨hx.1.2, hx.2⟩
  have hik := map_mem_imageOpens (hW' i hx.1.1) (V := W' i ⊓ W' k) ⟨hx.1.1, hx.2⟩
  have hij := map_mem_imageOpens (hW' i hx.1.1) (V := W' i ⊓ W' j) hx.1
  have h (a b : ι) {z : ℂ} (hz : z ∈ (e a).imageOpens (W' a ⊓ W' b)) :
      WeightedBergmanSpace.representative (restrictCochains hW hK hKW ξ a b) z =
        WeightedBergmanSpace.representative (ξ a b) z :=
    representative_restrictBergman _ _ _ hz
  rw [h j k hjk, h i k hik, h i j hij]
  have hsub (a : ι) : W' a ≤ W a := subset_closure.trans (hKW a)
  exact hξ i j k x ⟨⟨hsub i hx.1.1, hsub j hx.1.2⟩, hsub k hx.2⟩

/-- Restriction between the spaces of square-integrable cocycles. -/
noncomputable def restrictCocycles : cocycles₁ 1 hW →L[ℂ] cocycles₁ 1 hW' :=
  ((restrictCochains hW hK hKW).comp (cocycles₁ 1 hW).subtypeL).codRestrict _ fun ξ ↦
    restrictCochains_mem hW hK hKW hW' ξ.property

/-- Restriction of square-integrable cocycles is compact. -/
theorem isCompactOperator_restrictCocycles :
    IsCompactOperator (restrictCocycles hW hK hKW hW') :=
  ((isCompactOperator_restrictCochains hW hK hKW).comp_clm
      (cocycles₁ 1 hW).subtypeL).codRestrict
    (fun ξ ↦ restrictCochains_mem hW hK hKW hW' ξ.property) (isClosed_cocycles₁ 1 hW')

omit [Finite ι] in
/-- Restriction of cocycles does not change the representatives. -/
theorem representative_restrictCocycles (ξ : cocycles₁ 1 hW) (i j : ι) {z : ℂ}
    (hz : z ∈ (e i).imageOpens (W' i ⊓ W' j)) :
    WeightedBergmanSpace.representative ((restrictCocycles hW hK hKW hW' ξ).val i j) z =
      WeightedBergmanSpace.representative (ξ.val i j) z :=
  representative_restrictBergman _ _ _ hz

end Cochains

end FRS
