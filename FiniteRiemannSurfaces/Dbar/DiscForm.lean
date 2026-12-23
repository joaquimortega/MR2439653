/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Metric

/-!
# Forms and functions on the unit disc (blueprint M10)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

/-! ### Forms and functions on the unit disc -/

/-- The form `w dζ̄` on the plane. -/
noncomputable def discForm (w : ℂ → ℂ) : Form01 ℂ where
  coeff e x := w x * conj (deriv (OpenPartialHomeomorph.refl ℂ ∘ e.symm) (e x))
  change e he e' he' x hx hx' := by
    have h := deriv_transition_comp (e'' := OpenPartialHomeomorph.refl ℂ) he he'
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x) hx hx' (mem_univ x)
    rw [h, map_mul, mul_assoc]

/-- The coefficient of `w dζ̄` in the standard chart is `w`. -/
theorem discForm_coeff_refl (w : ℂ → ℂ) (x : ℂ) :
    (discForm w).coeff (OpenPartialHomeomorph.refl ℂ) x = w x := by
  simp [discForm]

/-- The standard chart of the plane belongs to the atlas. -/
theorem refl_mem_charts : OpenPartialHomeomorph.refl ℂ ∈ charts ℂ := by
  have h := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (0 : ℂ)
  rwa [chartAt_self_eq] at h

/-- `w dζ̄` is smooth on the disc if `w` is. -/
theorem isSmoothOn_discForm {w : ℂ → ℂ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 1)) :
    (discForm w).IsSmoothOn (ball 0 1) := by
  refine Form01.isSmoothOn_of_chart isOpen_ball fun x hx ↦
    ⟨_, refl_mem_charts, mem_univ x, ?_⟩
  have e : (discForm w).coeff (OpenPartialHomeomorph.refl ℂ)
      ∘ (OpenPartialHomeomorph.refl ℂ).symm = w :=
    funext fun z ↦ discForm_coeff_refl w z
  rw [e]
  exact hw.contDiffAt (isOpen_ball.mem_nhds hx)

/-- The coefficient of a smooth form on the disc is smooth. -/
theorem contDiffOn_coeff_refl {η : Form01 ℂ} (h : η.IsSmoothOn (ball 0 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (η.coeff (OpenPartialHomeomorph.refl ℂ)) (ball 0 1) :=
  (h _ refl_mem_charts).mono fun _ hx ↦ ⟨mem_univ _, hx⟩

/-- On the disc it is enough to solve `∂̄u = η` in the standard chart. -/
theorem isDbarSol_ball {η : Form01 ℂ} {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1))
    (h : ∀ ζ ∈ ball (0 : ℂ) 1, dbar u ζ = η.coeff (OpenPartialHomeomorph.refl ℂ) ζ) :
    IsDbarSol (ball 0 1) u η := by
  intro e he x ⟨hx, hx1⟩
  have hex : e.symm (e x) = x := e.left_inv hx
  have hsymm : DifferentiableAt ℂ e.symm (e x) :=
    differentiableAt_transition he refl_mem_charts hx (mem_univ x)
  have hud : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (isOpen_ball.mem_nhds hx1)).differentiableAt (by simp)
  refine ⟨DifferentiableAt.comp (e x) (by rwa [hex]) (hsymm.restrictScalars ℝ), ?_⟩
  rw [dbar_change u he refl_mem_charts hx (mem_univ x),
    η.change e he _ refl_mem_charts x hx (mem_univ x)]
  congr 1
  exact h x hx1

/-- The length of a form on the disc. -/
theorem length_ball (η : Form01 ℂ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    η.length (ball 0 1) ζ = ENNReal.ofReal
      (‖η.coeff (OpenPartialHomeomorph.refl ℂ) ζ‖ * (1 - ‖ζ‖ ^ 2) / 2) := by
  have h : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  rw [Form01.length, chartAt_self_eq, hypDensity_ball_zero_one hζ,
    ← ENNReal.ofReal_div_of_pos (div_pos two_pos h), div_div_eq_mul_div]

end FRS
