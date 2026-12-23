/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.Complex.Annulus.Basic
public import TauCeti.Analysis.Complex.BranchLogRoot
public import FiniteRiemannSurfaces.Metric

/-!
# Logarithms and zero-free annuli (blueprint M09, G1 and G2)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

/-- A function of period `c` on a set stable under the translations by multiples of `c` is
invariant under all of them. -/
private theorem apply_add_int_mul_eq_of_eqOn_period {N : ℂ → ℂ} {U : Set ℂ} {c : ℂ}
    (hshift : ∀ n : ℤ, ∀ w ∈ U, w + n * c ∈ U) (hN : ∀ w ∈ U, N (w + c) = N w) (n : ℤ) :
    ∀ w ∈ U, N (w + n * c) = N w := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro w hw
    have e : w + ((n + 1 : ℤ) : ℂ) * c = w + (n : ℤ) * c + c := by
      push_cast; ring
    rw [e, hN _ (hshift _ _ hw), ih w hw]
  | pred n ih =>
    intro w hw
    have e : w + (-(n : ℤ) : ℂ) * c = w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * c + c := by
      push_cast; ring
    have h := ih w hw
    push_cast at h e ⊢
    rw [e, hN] at h
    · exact h
    · simpa using hshift (-(n : ℤ) - 1) w hw

/-- A zero-free holomorphic function on an annulus is a power of `ζ` times an exponential. -/
theorem exists_zpow_mul_exp {a b : ℝ} (ha : 0 < a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < b})
    (h0 : ∀ ζ : ℂ, a < ‖ζ‖ → ‖ζ‖ < b → f ζ ≠ 0) :
    ∃ (k : ℤ) (L : ℂ → ℂ), DifferentiableOn ℂ L {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < b} ∧
      ∀ ζ : ℂ, a < ‖ζ‖ → ‖ζ‖ < b → f ζ = ζ ^ k * Complex.exp (L ζ) := by
  rcases le_or_gt b a with hab | hab
  · exact ⟨0, 0, differentiableOn_const 0, fun ζ h1 h2 ↦ absurd (h1.trans h2) hab.not_gt⟩
  have hb : 0 < b := ha.trans hab
  set U : Set ℂ := {w | Real.log a < w.re ∧ w.re < Real.log b}
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hexp : ∀ w ∈ U, a < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < b := fun w hw ↦ by
    rw [Complex.norm_exp]
    exact ⟨(Real.log_lt_iff_lt_exp ha).1 hw.1, (Real.lt_log_iff_exp_lt hb).1 hw.2⟩
  have hA : IsOpen {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hg : DifferentiableOn ℂ (f ∘ Complex.exp) U :=
    hf.comp Complex.differentiable_exp.differentiableOn hexp
  obtain ⟨l, hlc, hld, hle⟩ := hUc.exists_continuousOn_differentiableOn_eqOn_exp_comp
    hg.continuousOn (hg.mono interior_subset) (by
      rintro ⟨w, hw, h⟩
      exact h0 _ (hexp w hw).1 (hexp w hw).2 h)
  rw [hUo.interior_eq] at hld
  replace hle : ∀ w ∈ U, Complex.exp (l w) = f (Complex.exp w) := fun w hw ↦ hle hw
  have hshift : ∀ (n : ℤ), ∀ w ∈ U, w + n * (2 * Real.pi * Complex.I) ∈ U := fun n w hw ↦ by
    have : (w + n * (2 * Real.pi * Complex.I)).re = w.re := by simp
    simpa only [U, mem_ofPred_eq, this] using hw
  have hshift1 : ∀ w ∈ U, w + 2 * Real.pi * Complex.I ∈ U := fun w hw ↦ by
    simpa using hshift 1 w hw
  set w₀ : ℂ := (((Real.log a + Real.log b) / 2 : ℝ) : ℂ)
  have hlog : Real.log a < Real.log b := Real.log_lt_log ha hab
  have hw₀ : w₀ ∈ U := by
    simp only [U, mem_ofPred_eq, w₀, Complex.ofReal_re]
    constructor <;> linarith
  have h1 : Complex.exp (l (w₀ + 2 * Real.pi * Complex.I) - l w₀) = 1 := by
    rw [Complex.exp_sub, hle _ (hshift1 _ hw₀), hle _ hw₀, Complex.exp_periodic w₀,
      div_self]
    exact h0 _ (hexp _ hw₀).1 (hexp _ hw₀).2
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  have hper : EqOn (fun w ↦ l (w + 2 * Real.pi * Complex.I))
      (fun w ↦ l w + k * (2 * Real.pi * Complex.I)) U := by
    refine ContinuousOn.eqOn_of_eqOn_exp_comp (hlc.comp (by fun_prop) hshift1)
      (hlc.add continuousOn_const) hUc.isPreconnected (fun w hw ↦ ?_) hw₀ (by rw [← hk]; ring)
    simp only [Function.comp_apply]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hle _ (hshift1 _ hw),
      hle _ hw, Complex.exp_periodic w]
  set N : ℂ → ℂ := fun w ↦ l w - k * w with hN
  have hN1 : ∀ w ∈ U, N (w + 2 * Real.pi * Complex.I) = N w := fun w hw ↦ by
    have h := hper hw
    simp only at h
    simp only [hN, h]
    ring
  have hNn := apply_add_int_mul_eq_of_eqOn_period (c := 2 * Real.pi * Complex.I) hshift hN1
  have hlogU : ∀ ζ : ℂ, a < ‖ζ‖ → ‖ζ‖ < b → Complex.log ζ ∈ U := fun ζ h1 h2 ↦ by
    have h0' : 0 < ‖ζ‖ := ha.trans h1
    simp only [U, mem_ofPred_eq, Complex.log_re]
    exact ⟨Real.log_lt_log ha h1, Real.log_lt_log h0' h2⟩
  refine ⟨k, fun ζ ↦ N (Complex.log ζ), fun ζ₀ hζ₀ ↦ ?_, fun ζ h1 h2 ↦ ?_⟩
  · have h00 : ζ₀ ≠ 0 := norm_pos_iff.1 (ha.trans hζ₀.1)
    set lam : ℂ → ℂ := fun ζ ↦ Complex.log ζ₀ + Complex.log (ζ / ζ₀)
    have hlamd : DifferentiableAt ℂ lam ζ₀ := by
      refine (differentiableAt_const _).add ((differentiableAt_id.div_const _).clog ?_)
      simp [h00]
    have hlam0 : lam ζ₀ = Complex.log ζ₀ := by simp [lam, h00]
    have hNd : DifferentiableAt ℂ N (lam ζ₀) := by
      rw [hlam0]
      exact ((hld.differentiableAt (hUo.mem_nhds (hlogU _ hζ₀.1 hζ₀.2))).sub
        (differentiableAt_id.const_mul _))
    have heq : (fun ζ ↦ N (Complex.log ζ)) =ᶠ[𝓝 ζ₀] N ∘ lam := by
      filter_upwards [hA.mem_nhds hζ₀] with ζ hζ
      have hz : ζ ≠ 0 := norm_pos_iff.1 (ha.trans hζ.1)
      have he : Complex.exp (lam ζ) = ζ := by
        simp only [lam, Complex.exp_add, Complex.exp_log h00,
          Complex.exp_log (div_ne_zero hz h00)]
        rw [mul_div_cancel₀ _ h00]
      have hlamU : lam ζ ∈ U := by
        have : (lam ζ).re = Real.log ‖ζ‖ := by
          rw [← Real.log_exp (lam ζ).re, ← Complex.norm_exp, he]
        simp only [U, mem_ofPred_eq, this]
        exact ⟨Real.log_lt_log ha hζ.1, Real.log_lt_log (ha.trans hζ.1) hζ.2⟩
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
        ((Complex.exp_log hz).trans he.symm)
      rw [Function.comp_apply, hn, hNn n _ hlamU]
    exact ((hNd.comp ζ₀ hlamd).congr_of_eventuallyEq heq).differentiableWithinAt
  · have hz : ζ ≠ 0 := norm_pos_iff.1 (ha.trans h1)
    have he := hle _ (hlogU _ h1 h2)
    rw [Complex.exp_log hz] at he
    simp only [hN]
    rw [Complex.exp_sub, he, Complex.exp_intCast_mul, Complex.exp_log hz,
      mul_div_cancel₀ _ (zpow_ne_zero _ hz)]

/-- A holomorphic function on an annulus that does not vanish identically has a thinner annulus
without zeros inside any given range of radii. -/
theorem exists_zeroFree_annulus {a s s' : ℝ} (ha : 0 ≤ a) (has : a < s) (hss : s < s')
    (hs' : s' < 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (hne : ∃ ζ : ℂ, a < ‖ζ‖ ∧ ‖ζ‖ < 1 ∧ f ζ ≠ 0) :
    ∃ α β : ℝ, s ≤ α ∧ α < β ∧ β ≤ s' ∧ ∀ ζ : ℂ, α < ‖ζ‖ → ‖ζ‖ < β → f ζ ≠ 0 := by
  classical
  set A : Set ℂ := {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hAc : IsPreconnected A := by
    have : A = ball (0 : ℂ) 1 \ closedBall 0 a := by
      ext z
      simp [A, and_comm]
    rw [this]
    exact TauCeti.Complex.isPreconnected_ball_diff_closedBall ha 1
  have han : AnalyticOnNhd ℂ f A := hf.analyticOnNhd hA
  set K : Set ℂ := {ζ | s ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s'}
  have hKA : K ⊆ A := fun z hz ↦ ⟨has.trans_le hz.1, hz.2.trans_lt hs'⟩
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) s').of_isClosed_subset ?_ fun z hz ↦ by
      simpa using hz.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hfin : {z ∈ K | f z = 0}.Finite := by
    by_contra hinf
    obtain ⟨z, hzK, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK
      (sep_subset _ _)
    have hfr : ∃ᶠ w in 𝓝[≠] z, f w = 0 :=
      (accPt_iff_frequently_nhdsNE.1 hz).mono fun w hw ↦ hw.2
    obtain ⟨ζ, h1, h2, h3⟩ := hne
    exact h3 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero hAc (hKA hzK) hfr ⟨h1, h2⟩)
  set T : Finset ℝ := insert s' ((hfin.toFinset.image (‖·‖)).filter (s < ·))
  have hT : T.Nonempty := ⟨s', Finset.mem_insert_self _ _⟩
  have hsT : s < T.min' hT := by
    refine (Finset.lt_min'_iff _ _).2 fun t ht ↦ ?_
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hss
    · exact (Finset.mem_filter.1 ht).2
  have hTs : T.min' hT ≤ s' := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨s, T.min' hT, le_rfl, hsT, hTs, fun ζ h1 h2 h3 ↦ h2.not_ge (Finset.min'_le _ _ ?_)⟩
  refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨ζ, ?_, rfl⟩, h1⟩)
  exact hfin.mem_toFinset.2 ⟨⟨h1.le, h2.le.trans hTs⟩, h3⟩

end FRS
