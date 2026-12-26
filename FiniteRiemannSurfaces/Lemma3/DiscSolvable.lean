/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Forms
public import FiniteRiemannSurfaces.Lemma3.Local
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# `∂̄u = w` in the unit disc, without growth conditions (Lemma 3, first sentence)

For every locally integrable `w` on the unit disc there is a weak solution of `∂̄v = w`: the Cauchy
transforms of the truncations of `w`, corrected by polynomials, converge (Mittag-Leffler). If `w`
is bounded on the smaller closed discs, the solution is continuous. Also the product rule for weak
solutions.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit TauCeti
open scoped ENNReal NNReal

namespace FRS

/-- **Product rule**: a weak solution of `∂̄u = g` times a smooth function `a` is a weak
solution of `∂̄(a u) = a g + u ∂̄a`. -/
theorem isWeakDbarSol_mul_of_contDiffOn {Ω : Set ℂ} {u g a : ℂ → ℂ} (hΩ : IsOpen Ω)
    (h : IsWeakDbarSol Ω u g) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω) :
    IsWeakDbarSol Ω (fun z ↦ a z * u z) (fun z ↦ a z * g z + u z * dbar a z) := by
  have hda : ContinuousOn (dbar a) Ω :=
    continuousOn_dbar hΩ (ha.of_le (by exact_mod_cast le_top))
  have h1 : LocallyIntegrableOn (fun z ↦ a z * g z) Ω :=
    h.2.1.continuousOn_mul ha.continuousOn hΩ.isLocallyClosed
  have h2 : LocallyIntegrableOn (fun z ↦ u z * dbar a z) Ω :=
    h.1.mul_continuousOn hda hΩ.isLocallyClosed
  refine ⟨h.1.continuousOn_mul ha.continuousOn hΩ.isLocallyClosed, h1.add h2,
    fun α hα hc hs ↦ ?_⟩
  set β := Ω.indicator fun z ↦ a z * α z with hβdef
  obtain ⟨hβ, hβs⟩ := contDiff_indicator_of_compact hΩ (ha.mul hα.contDiffOn) hc.isCompact hs
    fun z _ hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  rw [← hβdef] at hβ hβs
  have hβc : HasCompactSupport β := hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hβs
  have key := h.2.2 β hβ hβc (hβs.trans hs)
  have hdβ : ∀ z, dbar β z = a z * dbar α z + α z * dbar a z := fun z ↦ by
    by_cases hz : z ∈ tsupport α
    · have hzΩ := hs hz
      have e : β =ᶠ[𝓝 z] fun w ↦ a w * α w := by
        filter_upwards [hΩ.mem_nhds hzΩ] with w hw using indicator_of_mem hw _
      rw [dbar_congr e, dbar_mul ((ha.contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by simp))
        ((hα.differentiable (by simp)) z)]
      ring
    · rw [dbar_eq_zero_of_notMem_tsupport fun h' ↦ hz (hβs h'),
        dbar_eq_zero_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport hz, mul_zero,
        zero_mul, add_zero]
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by exact_mod_cast le_top)
  have i1 : Integrable fun z ↦ u z * dbar β z :=
    integrable_mul_of_locallyIntegrableOn h.1
      (continuous_dbar (hβ.of_le (by exact_mod_cast le_top))) (hasCompactSupport_dbar hβc)
      ((tsupport_dbar_subset _).trans (hβs.trans hs))
  have i2 : Integrable fun z ↦ u z * dbar a z * α z :=
    integrable_mul_of_locallyIntegrableOn h2 hα1.continuous hc hs
  have i3 : Integrable fun z ↦ a z * g z * α z :=
    integrable_mul_of_locallyIntegrableOn h1 hα1.continuous hc hs
  have e1 : ∫ z, a z * u z * dbar α z = (∫ z, u z * dbar β z) - ∫ z, u z * dbar a z * α z := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hdβ]
    ring
  have e2 : ∫ z, g z * β z = ∫ z, a z * g z * α z := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Ω
    · simp only [hβdef, indicator_of_mem hz]
      ring
    · simp only [hβdef, indicator_of_notMem hz,
        image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hs h'), mul_zero]
  simp only [add_mul]
  rw [integral_add i3 i2, e1, key, e2]
  ring

/-- A holomorphic function on a disc is approximated by holomorphic polynomials on smaller
discs. -/
private theorem exists_approx_ball {f : ℂ → ℂ} {ρ r ε : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hε : 0 < ε) :
    ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ ∀ z ∈ ball (0 : ℂ) ρ, ‖f z - p z‖ ≤ ε := by
  obtain ⟨R, hρR, hRr⟩ := exists_between hρr
  obtain ⟨r', hρr', hr'R⟩ := exists_between hρR
  lift R to ℝ≥0 using hρ.trans hρR.le
  lift r' to ℝ≥0 using hρ.trans hρr'.le
  have hR : 0 < R := by exact_mod_cast (hρ.trans_lt hρR)
  have h := DifferentiableOn.hasFPowerSeriesOnBall
    (hf.mono (closedBall_subset_ball hRr)) hR
  have hu := h.tendstoUniformlyOn' (r' := r') (by exact_mod_cast hr'R)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu ε hε).exists
  refine ⟨fun z ↦ (cauchyPowerSeries f 0 R).partialSum n z, ?_, fun z hz ↦ ?_⟩
  · simp only [FormalMultilinearSeries.partialSum,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    fun_prop
  · have := hn z (ball_subset_ball hρr'.le hz)
    rw [sub_zero, dist_eq_norm] at this
    exact this.le

/-- The radii of the exhaustion of the unit disc. -/
private noncomputable def rad (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)

private theorem rad_nonneg (n : ℕ) : 0 ≤ rad n := by
  have h : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  exact sub_nonneg.2 h

private theorem rad_lt_one (n : ℕ) : rad n < 1 := sub_lt_self 1 (by positivity)

private theorem rad_strictMono : StrictMono rad := fun m n h ↦ by
  have : (m : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.add_lt_add_right h 1
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) this) 1

private theorem exists_lt_rad {t : ℝ} (ht : t < 1) : ∃ n, t < rad n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
  exact ⟨n, by unfold rad; linarith⟩

/-- The Cauchy transform of a truncation of the data solves the equation on the smaller disc, and
is continuous if the data are bounded there. -/
private theorem exists_truncated_solution {w : ℂ → ℂ} (hw : LocallyIntegrableOn w (ball 0 1))
    (n : ℕ) : ∃ v : ℂ → ℂ, IsWeakDbarSol (ball 0 (rad (n + 1))) v w ∧
      ((∀ r < 1, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) r, ‖w z‖ ≤ M) → Continuous v) := by
  set r := rad (n + 1)
  have hr : r < 1 := rad_lt_one _
  set wn := (ball (0 : ℂ) r).indicator w
  have hsupp : Function.support wn ⊆ closedBall 0 r :=
    support_indicator_subset.trans ball_subset_closedBall
  have hwi : Integrable wn := by
    refine (integrable_indicator_iff measurableSet_ball).2 ?_
    exact (hw.integrableOn_compact_subset (closedBall_subset_ball hr)
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  refine ⟨cauchyTransform wn, (isWeakDbarSol_cauchyTransform hwi _).congr
    measurableSet_ball (eqOn_refl _ _) fun z hz ↦ indicator_of_mem hz _, fun hb ↦ ?_⟩
  obtain ⟨M, hM⟩ := hb r hr
  have hbd : ∀ z, ‖wn z‖ ≤ max M 0 := fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) r
    · rw [show wn z = w z from indicator_of_mem hz _]
      exact (hM z (ball_subset_closedBall hz)).trans (le_max_left _ _)
    · rw [show wn z = 0 from indicator_of_notMem hz _, norm_zero]
      exact le_max_right _ _
  exact continuous_cauchyTransform_of_norm_le hwi.aestronglyMeasurable hsupp (.of_forall hbd)

/-- **The equation `∂̄v = w` in the unit disc**: for locally integrable data there is a weak
solution, which is continuous if the data are bounded on the smaller closed discs. -/
theorem exists_isWeakDbarSol_ball {w : ℂ → ℂ} (hw : LocallyIntegrableOn w (ball 0 1)) :
    ∃ v : ℂ → ℂ, IsWeakDbarSol (ball 0 1) v w ∧
      ((∀ r < 1, ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) r, ‖w z‖ ≤ M) →
        ContinuousOn v (ball 0 1)) := by
  choose v hv hvc using exists_truncated_solution hw
  -- the differences of two consecutive solutions are holomorphic, up to a null set
  have hdiff : ∀ n, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 (rad (n + 1))) ∧
      (v (n + 1) - v n) =ᵐ[volume.restrict (ball 0 (rad (n + 1)))] H ∧
      ((∀ m, Continuous (v m)) → EqOn (v (n + 1) - v n) H (ball 0 (rad (n + 1)))) := fun n ↦ by
    have h := ((hv (n + 1)).mono
      (ball_subset_ball (rad_strictMono (Nat.lt_succ_self _)).le)).sub (hv n)
    rw [sub_self] at h
    obtain ⟨H, hH, hae⟩ := h.exists_differentiableOn_ae_eq isOpen_ball
    exact ⟨H, hH, hae, fun hc ↦ Measure.eqOn_open_of_ae_eq hae isOpen_ball
      ((hc _).sub (hc _)).continuousOn hH.continuousOn⟩
  choose G hG hGae hGeq using hdiff
  have happ : ∀ n, ∃ p : ℂ → ℂ, Differentiable ℂ p ∧
      ∀ z ∈ ball (0 : ℂ) (rad n), ‖G n z - p z‖ ≤ (1 / 2) ^ n := fun n ↦
    exists_approx_ball (rad_nonneg n) (rad_strictMono (Nat.lt_succ_self n)) (hG n)
      (by positivity)
  choose p hp hap using happ
  set V : ℂ → ℂ := fun z ↦ v 0 z + ∑' n, (v (n + 1) z - v n z - p n z) with hV
  -- on the disc of radius `rad k` the tail of the series is holomorphic
  set H : ℕ → ℂ → ℂ := fun k z ↦
    (∑' n, (G (n + k) z - p (n + k) z)) - ∑ n ∈ Finset.range k, p n z with hH
  have hbound : ∀ k n, ∀ z ∈ ball (0 : ℂ) (rad k),
      ‖G (n + k) z - p (n + k) z‖ ≤ (1 / 2) ^ (n + k) := fun k n z hz ↦
    hap (n + k) z (ball_subset_ball (rad_strictMono.monotone (Nat.le_add_left k n)) hz)
  have hsum : ∀ k : ℕ, Summable fun n ↦ (1 / 2 : ℝ) ^ (n + k) := fun k ↦
    (summable_nat_add_iff k).2 summable_geometric_two
  have hsub : ∀ k n : ℕ, ball (0 : ℂ) (rad k) ⊆ ball 0 (rad (n + k + 1)) := fun k n ↦
    ball_subset_ball (rad_strictMono.monotone (by lia))
  have hHd : ∀ k, DifferentiableOn ℂ (H k) (ball 0 (rad k)) := fun k ↦ by
    refine DifferentiableOn.sub ?_ (DifferentiableOn.fun_sum fun n _ ↦ (hp n).differentiableOn)
    exact Complex.differentiableOn_tsum_of_summable_norm (hsum k)
      (fun n ↦ ((hG (n + k)).mono (hsub k n)).sub (hp (n + k)).differentiableOn) isOpen_ball
      (hbound k)
  have hkey : ∀ k, ∀ z ∈ ball (0 : ℂ) (rad k),
      (∀ n, v (n + k + 1) z - v (n + k) z = G (n + k) z) → v k z + H k z = V z := by
    intro k z hz heq
    have hs : Summable fun n ↦ v (n + 1) z - v n z - p n z := by
      refine (summable_nat_add_iff k).1 (Summable.of_norm_bounded (hsum k) fun n ↦ ?_)
      rw [heq n]
      exact hbound k n z hz
    have h1 : ∑ n ∈ Finset.range k, (v (n + 1) z - v n z - p n z)
        = v k z - v 0 z - ∑ n ∈ Finset.range k, p n z := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun n ↦ v n z)]
    simp only [hH, hV]
    have h2 : ∀ n, v (n + k + 1) z - v (n + k) z - p (n + k) z = G (n + k) z - p (n + k) z :=
      fun n ↦ by rw [heq n]
    rw [← hs.sum_add_tsum_nat_add k, h1, tsum_congr h2]
    ring
  have hsol : ∀ k, IsWeakDbarSol (ball 0 (rad k)) V w := fun k ↦ by
    have hk : IsWeakDbarSol (ball 0 (rad k)) (v k) w :=
      (hv k).mono (ball_subset_ball (rad_strictMono (Nat.lt_succ_self k)).le)
    have h := hk.add ((hHd k).isWeakDbarSol_zero isOpen_ball)
    rw [add_zero] at h
    refine h.congr_ae ?_ Filter.EventuallyEq.rfl
    have hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) (rad k)),
        ∀ n, v (n + k + 1) z - v (n + k) z = G (n + k) z :=
      ae_all_iff.2 fun n ↦ ae_restrict_of_ae_restrict_of_subset (hsub k n) (hGae (n + k))
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with z h1 h2
    exact hkey k z h2 h1
  have hU : ⋃ k, ball (0 : ℂ) (rad k) = ball 0 1 := by
    refine Subset.antisymm (iUnion_subset fun k ↦ ball_subset_ball (rad_lt_one k).le)
      fun z hz ↦ ?_
    obtain ⟨k, hk⟩ := exists_lt_rad (mem_ball_zero_iff.1 hz)
    exact mem_iUnion.2 ⟨k, mem_ball_zero_iff.2 hk⟩
  refine ⟨V, hU ▸ isWeakDbarSol_iUnion (fun _ ↦ isOpen_ball) hsol, fun hb ↦ ?_⟩
  have hc : ∀ m, Continuous (v m) := fun m ↦ hvc m hb
  refine continuousOn_of_forall_continuousAt fun z hz ↦ ?_
  rw [← hU] at hz
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  have heq : EqOn (v k + H k) V (ball 0 (rad k)) := fun y hy ↦
    hkey k y hy fun n ↦ hGeq (n + k) (fun m ↦ hc m) (hsub k n hy)
  exact (((hc k).continuousOn.add (hHd k).continuousOn).congr heq.symm).continuousAt
    (isOpen_ball.mem_nhds hk)

end FRS
