/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.PointSets
public import FiniteRiemannSurfaces.WeakLimits.Zoom

/-!
# Theorem 13: the zooms with bounded measures (blueprint M12, D)

Pointwise forms of the weighted supremum norm, and the two facts on zooms which both directions of
Theorem 13 use: the discs can be shrunk so that the measures have bounded density, and then the
weight differs from the potential of its measure by the real part of a holomorphic function.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit InnerProductSpace
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-! ### Elementary facts -/

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] in
/-- A bound of the weighted supremum norm gives a pointwise bound. -/
theorem norm_le_of_weighted_supNorm_le {V : Set X} {φ : X → ℝ} {f : X → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : supNorm V φ f ≤ ENNReal.ofReal K) {x : X} (hx : x ∈ V) :
    ‖f x‖ ≤ K * Real.exp (φ x) := by
  have h1 : ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) ≤ ENNReal.ofReal K :=
    (le_iSup₂ (f := fun z (_ : z ∈ V) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx).trans h
  rwa [ENNReal.ofReal_le_ofReal_iff hK, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at h1

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] in
/-- A pointwise bound gives a bound of the weighted supremum norm. -/
theorem weighted_supNorm_le_of_norm_le {V : Set X} {φ : X → ℝ} {f : X → ℂ} {K : ℝ}
    (h : ∀ x ∈ V, ‖f x‖ ≤ K * Real.exp (φ x)) : supNorm V φ f ≤ ENNReal.ofReal K := by
  refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h x hx

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] in
/-- A function which is bounded by a multiple of `e^φ` has finite norm. -/
theorem weighted_supNorm_lt_top_of_norm_le {V : Set X} {φ : X → ℝ} {f : X → ℂ} {K : ℝ}
    (h : ∀ x ∈ V, ‖f x‖ ≤ K * Real.exp (φ x)) : supNorm V φ f < ∞ :=
  (weighted_supNorm_le_of_norm_le h).trans_lt ENNReal.ofReal_lt_top

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-! ### The zooms with bounded measures -/

/-- After dropping finitely many terms and shrinking the discs, the measures of a zoom have
uniformly bounded hyperbolic density and its point sets are finite; the vague limits do not
change. -/
theorem exists_shrunk_zoom (h : IsGoodPair S φ μ)
    (hs : IsUniformlySeparated S.carrier Λ) {z : ℕ → X} {r : ℕ → ℝ}
    {e : ℕ → OpenPartialHomeomorph X ℂ} (hz : Escapes S.carrier z)
    (he : IsZoom S.carrier z r e) :
    ∃ (b : ℝ≥0) (N : ℕ) (ρ : ℕ → ℝ) (e' : ℕ → OpenPartialHomeomorph X ℂ),
      IsZoom S.carrier (fun n ↦ z (n + N)) ρ e' ∧
      (∀ n, (μ.restrict (e' n).source).map (e' n) ≤ b • hyperbolicArea) ∧
      (∀ n, (e' n '' (Λ ∩ (e' n).source)).Finite) ∧
      (∀ ν, VagueDisc (fun n ↦ (μ.restrict (e n).source).map (e n)) ν →
        VagueDisc (fun n ↦ (μ.restrict (e' n).source).map (e' n)) ν) ∧
      (∀ ν, VagueDisc (fun n ↦ Measure.count.restrict (e n '' (Λ ∩ (e n).source))) ν →
        VagueDisc (fun n ↦ Measure.count.restrict (e' n '' (Λ ∩ (e' n).source))) ν) := by
  obtain ⟨b, -, hb⟩ := exists_chart_measure_le h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he.tendsto_radius.eventually_const_lt
    (show (3 / 4 : ℝ) < 1 by norm_num))
  have hshift : Tendsto (fun n : ℕ ↦ n + N) atTop atTop := tendsto_add_atTop_nat N
  set c : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2) with hc
  have hc1 : ∀ n, c n ∈ Ico (1 / 2 : ℝ) 1 := by
    intro n
    have h1 : (1 : ℝ) / (n + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
    have h2 : (0 : ℝ) < 1 / (n + 2) := by positivity
    simp only [hc, mem_Ico]
    constructor <;> linarith
  have hct : Tendsto c atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2)) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).2
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine this.congr fun n ↦ ?_
      push_cast
      ring
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rwa [sub_zero] at h2
  set ρ : ℕ → ℝ := fun n ↦ (2 * r (n + N) - 1) * c n
  have hr : ∀ n, 3 / 4 < r (n + N) ∧ r (n + N) ≤ 1 := fun n ↦
    ⟨hN _ (Nat.le_add_left _ _), (he.mem_Ioc _).2⟩
  have hρ0 : ∀ n, 0 < ρ n := fun n ↦
    mul_pos (by linarith [(hr n).1]) (by linarith [(hc1 n).1])
  have hρ2 : ∀ n, ρ n ≤ 2 * r (n + N) - 1 := fun n ↦
    mul_le_of_le_one_right (by linarith [(hr n).1]) (hc1 n).2.le
  have hρr : ∀ n, ρ n < r (n + N) := fun n ↦ by
    have h1 : ρ n < r (n + N) * 1 := by
      refine mul_lt_mul' (by linarith [(hr n).2]) (hc1 n).2 (by linarith [(hc1 n).1])
        (by linarith [(hr n).1])
    rwa [mul_one] at h1
  have hρ1 : Tendsto ρ atTop (𝓝 1) := by
    have h1 := (((he.tendsto_radius.comp hshift).const_mul 2).sub_const 1).mul hct
    rw [show (2 * 1 - 1) * 1 = (1 : ℝ) by norm_num] at h1
    exact h1
  have he' := (he.comp hshift).restrict h.isCompact_closure h.hasFunction (hz.comp hshift)
    (fun n ↦ ⟨hρ0 n, (hρr n).le⟩) hρ1
  refine ⟨b.toNNReal, N, ρ, fun n ↦ zoomRestr (e (n + N)) (ρ n), he', fun n ↦ ?_, fun n ↦ ?_,
    fun ν hν ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [map_zoomRestr]
    refine le_trans (Measure.restrict_mono (ball_subset_ball (hρ2 n)) le_rfl) ?_
    exact hb (e (n + N)) (he.mem_maximalAtlas _) (he.source_subset _) (r (n + N))
      ⟨by linarith [(hr n).1], (hr n).2⟩ (he.target_eq _)
  · rw [image_zoomRestr]
    exact (finite_image_chart h.hasFunction hs (he.source_subset _) (he.target_eq _)
      (hρr n)).subset (inter_subset_inter_right _ ball_subset_closedBall)
  · simp_rw [map_zoomRestr]
    exact (vagueDisc_restrict_ball_iff hρ1).2 (hν.comp hshift)
  · simp_rw [count_zoomRestr]
    exact (vagueDisc_restrict_ball_iff hρ1).2 (hν.comp hshift)

omit [T2Space X] in
/-- In a zoom the weight differs from the potential of its measure by the real part of a
holomorphic function. -/
theorem exists_re_eq_sub_discPotential (h : IsGoodPair S φ μ) {z : ℕ → X} {r : ℕ → ℝ}
    {e : ℕ → OpenPartialHomeomorph X ℂ} (he : IsZoom S.carrier z r e) {b : ℝ≥0}
    (hb : ∀ n, (μ.restrict (e n).source).map (e n) ≤ b • hyperbolicArea) (n : ℕ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 (r n)) ∧
      EqOn (fun w ↦ (g w).re)
        (fun w ↦ φ ((e n).symm w) - discPotential ((μ.restrict (e n).source).map (e n)) w)
        (ball 0 (r n)) := by
  set ν := (μ.restrict (e n).source).map (e n)
  have h1 := isSubharmonicWeight_chart h (he.mem_maximalAtlas n) (he.source_subset n)
    (he.target_eq n)
  have h2 := (isSubharmonicWeight_discPotential (hb n)).mono isOpen_ball
    (ball_subset_ball (he.mem_Ioc n).2)
  have h3 : ν.restrict (ball 0 (r n)) = ν := by
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ?_)
    change ν (ball 0 (r n))ᶜ = 0
    exact h1.measure_compl
  rw [h3] at h2
  obtain ⟨g, hg, hge⟩ :=
    HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (h1.harmonicOnNhd_sub isOpen_ball h2)
  exact ⟨g, hg.differentiableOn, hge⟩

end FRS
