/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Dbar

/-!
# Temporary copy of the statements on the thick cut-off (blueprint M10, D3)

Declarations of `FiniteRiemannSurfaces/CutOff.lean`, which is written in another branch: the
definition is the same, the two theorems have the same statements and names and are left with
`sorry`. At the merge, delete this file and import that one instead.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-! ### The thick cut-off (temporary copy of the statements of M10, D3) -/

/-- **Temporary.** The thick cut-off of the end `i`, of thickness `T`, which starts at distance `s`
of the centre of the disc. Same definition and name as in `FiniteRiemannSurfaces/CutOff.lean`: at
the merge, delete this file and import that one. -/
noncomputable def FiniteSurface.cutOff (S : FiniteSurface X) (i : Fin S.numEnds) (s T : ℝ) :
    X → ℝ :=
  (S.funnel i (S.inner i)).indicator fun x ↦
    Real.smoothTransition ((2 * TauCeti.hyperbolicDist 0 (S.collar i x) - s) / T)

/-- **Temporary, `sorry`**: to be replaced by the theorem of the same name of
`FiniteRiemannSurfaces/CutOff.lean`. The cut-off times a function holomorphic in the end is smooth
on `S`. -/
theorem FiniteSurface.isSmoothOn_cutOff_mul
    {S : FiniteSurface X} {i : Fin S.numEnds} {s t T : ℝ} (ht : t ∈ Ioo (S.inner i) 1)
    (hs : 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s) (hT : 0 ≤ T) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (S.funnel i t)) :
    IsSmoothOn S.carrier fun y ↦ (S.cutOff i s T y : ℂ) * f y := sorry

/-- **Temporary, `sorry`**: to be replaced by the theorem of the same name of
`FiniteRiemannSurfaces/CutOff.lean`. The length of `∂̄(χ f)` is at most a constant times
`|f| / T`, and it vanishes off the part of the end where the distance to the centre is at least
`s`. -/
theorem FiniteSurface.exists_length_dbar_cutOff_mul_le
    {S : FiniteSurface X} (hc : IsCompact (closure S.carrier))
    (hH : HasFunction (closure S.carrier)) (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ s T : ℝ, 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s → 0 < T →
      ∀ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (S.funnel i t) → ∀ x ∈ S.carrier,
        (Form01.dbar fun y ↦ (S.cutOff i s T y : ℂ) * f y).length S.carrier x
          ≤ {y ∈ S.funnel i t | s ≤ 2 * TauCeti.hyperbolicDist 0 (S.collar i y)}.indicator
            (fun y ↦ ENNReal.ofReal (c / T * ‖f y‖)) x := sorry

end FRS
