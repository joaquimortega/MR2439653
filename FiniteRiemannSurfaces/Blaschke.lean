/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Green
public import FiniteRiemannSurfaces.Lemma3
public import FiniteRiemannSurfaces.Cousin
public import FiniteRiemannSurfaces.Blaschke.Periods
public import FiniteRiemannSurfaces.Blaschke.OneZero

/-!
# Proposition 4: functions with one zero (blueprint M06)

For every `z` in an open finite Riemann surface `S` there is a bounded holomorphic function on `S`
whose only zero is at `z`, with `|log ‖h‖ + g(z, ·)|` bounded independently of `z`.

* `Blaschke.Tools`, `Blaschke.Cover`, `Blaschke.Periods`: holomorphic functions without zeros with
  prescribed logarithm;
* `Blaschke.OneZero`: a function with one simple zero.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

section Blaschke
variable [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (S : FiniteSurface X)

/-- Every harmonic function on `S` is `log ‖f‖` up to a bounded error, with `f` holomorphic
without zeros; the bound does not depend on the harmonic function. -/
theorem FiniteSurface.exists_bounded_log_norm :
    ∃ C : ℝ, ∀ u : X → ℝ, IsHarmonicOn u S.carrier → ∃ f : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier ∧ (∀ x ∈ S.carrier, f x ≠ 0) ∧
        ∀ x ∈ S.carrier, |Real.log ‖f x‖ - u x| ≤ C :=
  S.exists_bounded_log_norm_aux

/-- For each `z` in `S` there is a holomorphic function on `S` whose only zero is at `z`, and the
zero is simple. -/
theorem FiniteSurface.exists_one_zero {z : X} (hz : z ∈ S.carrier) :
    ∃ k : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k S.carrier ∧ k z = 0 ∧
      deriv (k ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧
      ∀ w ∈ S.carrier, w ≠ z → k w ≠ 0 :=
  S.exists_one_zero_aux hz

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] in
/-- The closure of a finite surface is not all of a compact surface, so it carries a bounded
holomorphic function that is nowhere locally constant. -/
private theorem closure_carrier_ne_univ : closure S.carrier ≠ univ := by
  obtain ⟨p, hp⟩ := S.exists_notMem_closure
  exact fun h ↦ hp (h ▸ mem_univ p)

/-- **Proposition 4**: `|log ‖h_z‖ + g(z, ·)|` is bounded independently of `z`. -/
theorem FiniteSurface.exists_blaschke :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∃ h : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h S.carrier ∧ h z = 0 ∧
      deriv (h ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧
      ∀ w ∈ S.carrier, w ≠ z → h w ≠ 0 ∧ |Real.log ‖h w‖ + green S.carrier z w| ≤ C := by
  obtain ⟨C, hC⟩ := S.exists_bounded_log_norm
  refine ⟨C, fun z hz ↦ ?_⟩
  have hne := closure_carrier_ne_univ S
  obtain ⟨k, hk, hkz, hk', hk0⟩ := S.exists_one_zero hz
  obtain ⟨u, hu, hug⟩ := exists_harmonic_green_add_log S.isOpen_carrier
    (fun h ↦ hne (by rw [h, closure_univ])) ((hasFunction_of_closure_ne_univ hne).mono
      subset_closure) hz hk hkz hk' hk0
  obtain ⟨f, hf, hf0, hfC⟩ := hC (-u) fun e he x hx ↦ (hu e he x hx).neg
  refine ⟨f * k, fun x hx ↦ ?_, by rw [Pi.mul_apply, hkz, mul_zero], ?_, fun w hw hwz ↦ ?_⟩
  · have ho := S.isOpen_carrier.mem_nhds hx
    exact ((hf.mdifferentiableAt ho).mul (hk.mdifferentiableAt ho)).mdifferentiableWithinAt
  · set e := chartAt ℂ z
    have he : e ∈ charts X := IsManifold.chart_mem_maximalAtlas z
    have hzs : z ∈ e.source := mem_chart_source ℂ z
    have hzS : e.symm (e z) ∈ S.carrier := by rwa [e.left_inv hzs]
    have h1 := differentiableAt_comp_symm he S.isOpen_carrier hf (e.map_source hzs) hzS
    have h2 := differentiableAt_comp_symm he S.isOpen_carrier hk (e.map_source hzs) hzS
    change deriv ((f ∘ e.symm) * (k ∘ e.symm)) (e z) ≠ 0
    rw [deriv_mul h1 h2, Function.comp_apply (f := k), e.left_inv hzs, hkz, mul_zero, zero_add,
      Function.comp_apply, e.left_inv hzs]
    exact mul_ne_zero (hf0 z hz) hk'
  · refine ⟨mul_ne_zero (hf0 w hw) (hk0 w hw hwz), ?_⟩
    have h1 : Real.log ‖(f * k) w‖ + green S.carrier z w = Real.log ‖f w‖ - (-u) w := by
      rw [Pi.mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hf0 w hw))
        (norm_ne_zero_iff.2 (hk0 w hw hwz)), Pi.neg_apply, sub_neg_eq_add, hug w hw hwz]
      ring
    rw [h1]
    exact hfC w hw

/-- Proposition 4: one `C` and one function `c` for all `z`, and `h` does not depend on `ε`. -/
theorem FiniteSurface.exists_blaschke_bounds :
    ∃ (C : ℝ) (c : ℝ → ℝ), (∀ ε > 0, 0 < c ε) ∧ ∀ z ∈ S.carrier, ∃ h : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h S.carrier ∧ h z = 0 ∧
      deriv (h ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧
      (∀ w ∈ S.carrier, w ≠ z → h w ≠ 0 ∧ |Real.log ‖h w‖ + green S.carrier z w| ≤ C) ∧
      (∀ w ∈ S.carrier, ‖h w‖ ≤ Real.exp C) ∧
      ∀ ε > 0, ∀ w ∈ S.carrier, ENNReal.ofReal ε ≤ hypEDist S.carrier z w → c ε ≤ ‖h w‖ := by
  obtain ⟨C, hC⟩ := S.exists_blaschke
  have hne := closure_carrier_ne_univ S
  have hne' : S.carrier ≠ univ := fun h ↦ hne (by rw [h, closure_univ])
  have hH := hasFunction_of_closure_ne_univ hne
  have hg : ∀ ε : ℝ, ∃ Cg : ℝ, 0 < ε → ∀ z ∈ S.carrier, ∀ w,
      ENNReal.ofReal ε ≤ hypEDist S.carrier z w → green S.carrier z w ≤ Cg := by
    intro ε
    by_cases hε : 0 < ε
    swap
    · exact ⟨0, fun h ↦ (hε h).elim⟩
    obtain ⟨Cg, hCg⟩ := S.exists_green_le isClosed_closure.isCompact hH hε
    exact ⟨Cg, fun _ ↦ hCg _ Subset.rfl S.isOpen_carrier⟩
  choose Cg hCg using hg
  refine ⟨C, fun ε ↦ Real.exp (-C - Cg ε), fun _ _ ↦ Real.exp_pos _, fun z hz ↦ ?_⟩
  obtain ⟨h, hh, hhz, hh', hh0⟩ := hC z hz
  refine ⟨h, hh, hhz, hh', hh0, fun w hw ↦ ?_, fun ε hε w hw hd ↦ ?_⟩
  · rcases eq_or_ne w z with rfl | hwz
    · rw [hhz, norm_zero]
      exact (Real.exp_pos C).le
    obtain ⟨h0, h1⟩ := hh0 w hw hwz
    have h2 := green_nonneg S.isOpen_carrier hne' (hH.mono subset_closure) hz w
    rw [← Real.exp_log (norm_pos_iff.2 h0)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h1).2])
  · have hwz : w ≠ z := by
      rintro rfl
      rw [hypEDist_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hd
      exact absurd hε (not_lt.2 hd)
    obtain ⟨h0, h1⟩ := hh0 w hw hwz
    have h2 := hCg ε hε z hz w hd
    rw [← Real.exp_log (norm_pos_iff.2 h0)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h1).1])

/-- Proposition 4, the part that is used. -/
def HasBlaschke (V : Set X) : Prop :=
  ∀ z ∈ V, ∃ h : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h V ∧ h z = 0 ∧ (∃ C : ℝ, ∀ x ∈ V, ‖h x‖ ≤ C) ∧
    ∀ ε > 0, ∃ c > 0, ∀ w ∈ V, ENNReal.ofReal ε ≤ hypEDist V z w → c ≤ ‖h w‖

/-- A finite surface has the bounded functions with one zero of Proposition 4. -/
theorem FiniteSurface.hasBlaschke : HasBlaschke S.carrier := by
  obtain ⟨C, c, hc, h⟩ := S.exists_blaschke_bounds
  intro z hz
  obtain ⟨f, h1, h2, -, -, h3, h4⟩ := h z hz
  exact ⟨f, h1, h2, ⟨_, h3⟩, fun ε hε ↦ ⟨c ε, hc ε hε, h4 ε hε⟩⟩
end Blaschke

end FRS
