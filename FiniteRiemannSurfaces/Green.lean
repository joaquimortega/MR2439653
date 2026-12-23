/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Collar
public import FiniteRiemannSurfaces.Green.Weak

/-!
# The Green function of an open set (blueprint M05)

The general theory is in the files `Green/Subharmonic`, `Green/Perron`, `Green/Pole` and
`Green/Weak`; here are the estimates on a finite surface: the upper bounds (section 8 of the
blueprint), the discs near the boundary (9), the lower bound on compact sets (10) and the
integrals (13).
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology InnerProductSpace AnalysisToolkit TauCeti
open scoped Manifold ENNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The logarithm of `2r / δ` is at most the positive part of `log d⁻¹` plus a constant, if either
`0 < d ≤ A δ` or `δ` is bounded below. -/
private theorem log_two_mul_div_le {r A ρ d δ : ℝ} (hr : 0 < r) (hA : 0 < A) (hρ : 0 < ρ)
    (hδ : 0 < δ) (h : 0 < d ∧ d ≤ A * δ ∨ ρ / 2 ≤ δ) :
    Real.log (2 * r / δ) ≤ max 0 (Real.log d⁻¹)
      + (|Real.log (2 * r * A)| + |Real.log (4 * r / ρ)|) := by
  rcases h with ⟨hd, hdA⟩ | h
  · have h3 : Real.log (2 * r / δ) ≤ Real.log (2 * r * A) + Real.log d⁻¹ := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [← div_eq_mul_inv, div_le_div_iff₀ hδ hd, mul_assoc (2 * r)]
      exact mul_le_mul_of_nonneg_left hdA (by positivity)
    linarith [le_max_right 0 (Real.log d⁻¹), le_abs_self (Real.log (2 * r * A)),
      abs_nonneg (Real.log (4 * r / ρ))]
  · have h3 : Real.log (2 * r / δ) ≤ Real.log (4 * r / ρ) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hδ hρ]
      have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4 * r by positivity)
      linarith
    linarith [le_max_left 0 (Real.log d⁻¹), abs_nonneg (Real.log (2 * r * A)),
      le_abs_self (Real.log (4 * r / ρ))]

/-- The denominator of the Möbius map of the unit disc is bounded below on the closed disc. -/
private theorem one_sub_norm_le_norm_one_sub_conj_mul {b ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    1 - ‖b‖ ≤ ‖1 - conj b * ζ‖ := by
  have h1 : ‖conj b * ζ‖ ≤ ‖b‖ := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) hζ
  have h2 := norm_sub_norm_le (1 : ℂ) (conj b * ζ)
  rw [norm_one] at h2
  linarith

/-- The Green function of the unit disc as a difference of two logarithms. -/
private theorem neg_log_pseudoHyperbolicExpr_eq {b ζ : ℂ} (hb : ‖b‖ < 1) (hζ : ‖ζ‖ ≤ 1)
    (h : ζ ≠ b) : -Real.log (pseudoHyperbolicExpr ζ b)
      = Real.log ‖1 - conj b * ζ‖ - Real.log ‖ζ - b‖ := by
  have h1 := one_sub_norm_le_norm_one_sub_conj_mul (b := b) hζ
  rw [pseudoHyperbolicExpr_eq_norm_div_norm, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 h))
    (by linarith : (0 : ℝ) < ‖1 - conj b * ζ‖).ne', neg_sub]

/-- The Green function of the unit disc is nonnegative. -/
private theorem neg_log_pseudoHyperbolicExpr_nonneg {ζ b : ℂ} (hζ : ‖ζ‖ < 1) (hb : ‖b‖ < 1) :
    0 ≤ -Real.log (pseudoHyperbolicExpr ζ b) :=
  neg_nonneg.2 (Real.log_nonpos (pseudoHyperbolicExpr_nonneg _ _)
    (pseudoHyperbolicExpr_lt_one_of_norm_lt_one hζ hb).le)

/-- The Green function of the unit disc, at a point of modulus `s` with the pole of modulus larger
than `t > s`, is at most the value for `s` and `t` on a radius. -/
private theorem neg_log_pseudoHyperbolicExpr_le_of_lt_norm {ζ b : ℂ} {s t : ℝ} (hζ : ‖ζ‖ = s)
    (hst : s < t) (htb : t < ‖b‖) (hb : ‖b‖ < 1) :
    -Real.log (pseudoHyperbolicExpr ζ b) ≤ Real.log ((1 - s * t) / (t - s)) := by
  have hs0 : 0 ≤ s := hζ ▸ norm_nonneg ζ
  have hs1 : s < 1 := hst.trans (htb.trans hb)
  have h2 := abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one (hζ ▸ hs1 : ‖ζ‖ < 1) hb
  rw [hζ, abs_sub_comm, abs_of_pos (by linarith)] at h2
  have h3 : 0 < 1 - s * t := by nlinarith
  have h4 : (t - s) / (1 - s * t) ≤ pseudoHyperbolicExpr ζ b := by
    refine le_trans ?_ h2
    have h5 : 0 < 1 - s * ‖b‖ := by nlinarith [norm_nonneg b]
    rw [div_le_div_iff₀ h3 h5]
    have : 0 ≤ (‖b‖ - t) * (1 - s ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    linear_combination this
  have h6 : 0 < (t - s) / (1 - s * t) := div_pos (by linarith) h3
  have h7 := Real.log_le_log h6 h4
  rw [Real.log_div (by linarith) h3.ne'] at h7
  rw [Real.log_div h3.ne' (by linarith)]
  linarith

/-- If `y ≤ 1` is at most `artanh p`, then `y / 2 ≤ p`. -/
private theorem half_le_of_le_artanh {p y : ℝ} (hpI : p ∈ Ioo (-1 : ℝ) 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hy : y ≤ Real.artanh p) : y / 2 ≤ p := by
  have h2 : Real.tanh y ≤ p := by
    have h3 := Real.tanh_strictMono.monotone hy
    rwa [Real.tanh_artanh hpI] at h3
  refine le_trans ?_ h2
  have h4 : Real.cosh y ≤ 2 := by
    refine (Real.cosh_le_exp_half_sq y).trans ((Real.exp_le_exp.2 (show y ^ 2 / 2 ≤ 1 / 2 by
      nlinarith)).trans ?_)
    refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  rw [Real.tanh_eq_sinh_div_cosh, div_le_div_iff₀ two_pos (Real.cosh_pos y)]
  exact mul_le_mul (Real.self_le_sinh_iff.2 hy0) h4 (Real.cosh_pos y).le
    (Real.sinh_nonneg_iff.2 hy0)

/-- A lower bound for `p` by the hyperbolic distance `d` near `0` gives the logarithmic bound of
`-log p`. -/
private theorem neg_log_le_of_artanh_lt {p d : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hd0 : 0 < d)
    (h : Real.artanh p < 1 → d ≤ 4 * Real.artanh p) :
    -Real.log p ≤ max 0 (Real.log d⁻¹) + Real.log 8 := by
  have hpI : p ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hp1⟩
  have hp8 : min d 1 / 8 ≤ p := by
    rcases lt_or_ge (Real.artanh p) 1 with h' | h'
    · have : 0 ≤ Real.artanh p := Real.artanh_nonneg hp0
      have h5 := half_le_of_le_artanh (y := d / 4) hpI (by positivity) (by linarith [h h'])
        (by linarith [h h'])
      linarith [min_le_left d 1]
    · have := half_le_of_le_artanh hpI zero_le_one le_rfl h'
      linarith [min_le_right d 1]
  have hmin : 0 < min d 1 := lt_min hd0 one_pos
  have h2 := Real.log_le_log (by positivity) hp8
  rw [Real.log_div hmin.ne' (by norm_num)] at h2
  have h3 : -Real.log (min d 1) ≤ max 0 (Real.log d⁻¹) := by
    rcases le_total d 1 with h | h
    · rw [min_eq_left h, Real.log_inv]
      exact le_max_right _ _
    · rw [min_eq_right h, Real.log_one, neg_zero]
      exact le_max_left _ _
  linarith

section Green
open Laplacian
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]

variable (S : FiniteSurface X) (hc : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))
include hc hH

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] hc in
/-- The surface itself carries a bounded nonconstant holomorphic function. -/
private theorem hasFunction_carrier : HasFunction S.carrier := hH.mono subset_closure

omit [PreconnectedSpace X] hc in
/-- Distinct points of the surface are at positive hyperbolic distance. -/
private theorem hypEDist_toReal_pos {z w : X} (hz : z ∈ S.carrier) (hw : w ∈ S.carrier)
    (hwz : w ≠ z) : 0 < (hypEDist S.carrier z w).toReal := by
  have hS := S.isOpen_carrier
  set e := chartAt ℂ z
  have hes : z ∈ e.source := mem_chart_source ℂ z
  obtain ⟨U, hU, -, a, ha, A, -, δ, hδ, -, -, hlow⟩ :=
    exists_local_comparison hS hH (chartAt_mem_charts z) hz hes
  have hzU : z ∈ U := mem_of_mem_nhds hU
  have hne : hypEDist S.carrier z w ≠ ∞ :=
    hypEDist_ne_top hS S.isConnected_carrier.isPreconnected hz hw
  refine ENNReal.toReal_pos (fun h ↦ ?_) hne
  obtain ⟨⟨-, hws⟩, h2⟩ := hlow z hzU w (h ▸ ENNReal.ofReal_pos.2 hδ)
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h2
  have h3 : ‖e z - e w‖ ≤ 0 := nonpos_of_mul_nonpos_right h2 ha
  exact hwz (e.injOn hws hes (sub_eq_zero.1 (norm_le_zero_iff.1 h3)).symm)

omit hc in
/-- The upper bound near a point of the surface, uniform in the pole. -/
private theorem exists_nhds_green_le {z₀ : X} (hz₀ : z₀ ∈ S.carrier) :
    ∃ U ∈ 𝓝 z₀, ∃ C : ℝ, ∀ z ∈ U, ∀ w ∈ S.carrier, w ≠ z →
      green S.carrier z w ≤ max 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹) + C := by
  have hS := S.isOpen_carrier
  obtain ⟨H, W, M, hW, hAW, hHd, hHM, hHne⟩ := id hH
  set e := chartAt ℂ z₀
  have he : e ∈ charts X := chartAt_mem_charts z₀
  have hes : z₀ ∈ e.source := mem_chart_source ℂ z₀
  obtain ⟨r, hr, hb, hcirc⟩ := exists_closedBall_forall_sphere_ne hS
    (hHne z₀ (hAW (subset_closure hz₀)) (H z₀)) hes hz₀
  have hbt : closedBall (e z₀) r ⊆ e.target := hb.trans inter_subset_left
  have hbo : ball (e z₀) r ⊆ e.target := ball_subset_closedBall.trans hbt
  have hHc : ContinuousOn (H ∘ e.symm) (e.target ∩ e.symm ⁻¹' S.carrier) :=
    continuousOn_comp_chart_symm (hHd.continuousOn.mono (subset_closure.trans hAW)) e
  -- the minimum of `‖H - H z₀‖` on the boundary circle
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (e z₀) r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) (f := fun w ↦ ‖H (e.symm w) - H z₀‖)
    (((hHc.mono (sphere_subset_closedBall.trans hb)).sub continuousOn_const).norm)
  set m := ‖H (e.symm w₀) - H z₀‖
  have hm0 : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 (hcirc w₀ hw₀))
  set N := 2 * |M| + 1
  have hN0 : 0 < N := by positivity
  set C₁ := max (Real.log (N / (m / 2))) 0
  -- the comparison with the hyperbolic distance
  obtain ⟨U', hU', hU's, -, -, A, hA, -, -, -, hup, -⟩ :=
    exists_local_comparison hS hH he hz₀ hes
  obtain ⟨ρ, hρ, hρU⟩ := exists_ball_chart e hes hU'
  set ρ' := min r ρ
  have hρ' : 0 < ρ' := lt_min hr hρ
  set U : Set X := (e.source ∩ e ⁻¹' ball (e z₀) (ρ' / 2)) ∩ {x | ‖H x - H z₀‖ < m / 2} ∩ U'
  have hUn : U ∈ 𝓝 z₀ := by
    refine inter_mem (inter_mem ((e.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hes, mem_ball_self (half_pos hρ')⟩) ?_) hU'
    have h1 : ContinuousAt (fun x ↦ ‖H x - H z₀‖) z₀ :=
      ((hHd.continuousOn.continuousAt (hW.mem_nhds (hAW (subset_closure hz₀)))).sub
        continuousAt_const).norm
    exact h1.eventually_lt continuousAt_const (by simpa using half_pos hm0)
  refine ⟨U, hUn, C₁ + |Real.log (2 * r * A)| + |Real.log (4 * r / ρ')|, fun z hz w hw hwz ↦ ?_⟩
  obtain ⟨⟨⟨hzs, hzb⟩, hzH⟩, hzU'⟩ := hz
  have hzS : z ∈ S.carrier := (hU's hzU').1
  have hzd : dist (e z) (e z₀) < ρ' / 2 := hzb
  have hρ'r : ρ' ≤ r := min_le_left _ _
  have hzB : z ∈ e.symm '' ball (e z₀) r :=
    (mem_chart_symm_image hbo).2 ⟨hzs, mem_ball.2 (by linarith)⟩
  -- on the boundary circle every member is at most `C₁`
  have hcircle : ∀ v ∈ perronFamily S.carrier z, ∀ y ∈ sphere (e z₀) r, v (e.symm y) ≤ C₁ := by
    intro v hv y hy
    have hyb := hb (sphere_subset_closedBall hy)
    have h1 : m ≤ ‖H (e.symm y) - H z₀‖ := hmin hy
    have h2 : m / 2 ≤ ‖H (e.symm y) - H z‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (H (e.symm y)) (H z) (H z₀)
      have : ‖H z - H z₀‖ < m / 2 := hzH
      linarith
    have hFN : ∀ x ∈ S.carrier, ‖H x - H z‖ ≤ N := fun x hx ↦ by
      refine (norm_sub_le _ _).trans ?_
      linarith [hHM x (subset_closure hx), hHM z (subset_closure hzS), le_abs_self M]
    have h3 := le_log_div_of_mem hS hzS (F := fun x ↦ H x - H z)
      ((hHd.mono (subset_closure.trans hAW)).sub mdifferentiableOn_const) (sub_self _) hN0 hFN
      hv hyb.2 (norm_pos_iff.1 ((half_pos hm0).trans_le h2))
    refine h3.trans ((Real.log_le_log ?_ ?_).trans (le_max_left _ _))
    · exact div_pos hN0 ((half_pos hm0).trans_le h2)
    · exact div_le_div_of_nonneg_left hN0.le (half_pos hm0) h2
  set d := (hypEDist S.carrier z w).toReal
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hconst : C₁ ≤ max 0 (Real.log d⁻¹)
      + (C₁ + |Real.log (2 * r * A)| + |Real.log (4 * r / ρ')|) := by
    linarith [le_max_left 0 (Real.log d⁻¹), abs_nonneg (Real.log (2 * r * A)),
      abs_nonneg (Real.log (4 * r / ρ'))]
  refine ciSup_le fun v ↦ ?_
  by_cases hwB : w ∈ e.symm '' ball (e z₀) r
  swap
  · exact (le_of_mem_of_notMem_disc hS hbt hzB v.property hC₁ (hcircle v.val v.property)
      hw hwB).trans hconst
  have hR : r + ‖e z - e z₀‖ ≤ 2 * r := by
    rw [← dist_eq_norm]; linarith
  have h1 := le_add_log_div_of_mem he hr hb hzB v.property (hcircle v.val v.property) hR hwB hwz
  have hws : w ∈ e.source := ((mem_chart_symm_image hbo).1 hwB).1
  have hdist : 0 < ‖e w - e z‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hwz (e.injOn hws hzs h))
  have hlog : Real.log (2 * r / ‖e w - e z‖) ≤ max 0 (Real.log d⁻¹)
      + (|Real.log (2 * r * A)| + |Real.log (4 * r / ρ')|) := by
    refine log_two_mul_div_le hr hA hρ' hdist ?_
    by_cases hwρ : e w ∈ ball (e z₀) ρ
    · have hwU' : w ∈ U' := by
        have := (hρU _ hwρ).2
        rwa [e.left_inv hws] at this
      refine Or.inl ⟨hypEDist_toReal_pos S hH hzS hw hwz, ?_⟩
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hup z hzU' w hwU')
      rwa [ENNReal.toReal_ofReal (by positivity), norm_sub_rev] at this
    · have h3 : ρ ≤ dist (e w) (e z₀) := not_lt.1 hwρ
      have h4 := dist_triangle (e w) (e z) (e z₀)
      have h5 : ρ' ≤ ρ := min_le_right _ _
      rw [← dist_eq_norm]
      exact Or.inr (by linarith)
  linarith

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] hc hH in
/-- The funnels are contained in the surface. -/
private theorem funnel_subset (i : Fin S.numEnds) (t : ℝ) : S.funnel i t ⊆ S.carrier :=
  fun x hx ↦ (S.mem_carrier_iff i x hx.1).2 hx.2.2

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] hc hH in
/-- Points of the closed unit disc outside an inner circle lie in the target of the collar. -/
private theorem mem_collar_target_of_le (i : Fin S.numEnds) {ζ : ℂ} (h : S.inner i < ‖ζ‖)
    (h1 : ‖ζ‖ ≤ 1) : ζ ∈ (S.collar i).target := by
  rw [S.collar_target]
  have h2 := S.inner_mem i
  exact ⟨h, h1.trans_lt ((one_lt_inv₀ h2.1).2 h2.2)⟩

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] hc hH in
/-- The closed part of a collar between an inner circle and the unit circle is compact. -/
private theorem isCompact_collar_annulus (i : Fin S.numEnds) {t : ℝ} (ht : S.inner i < t) :
    IsCompact ((S.collar i).symm '' (closedBall 0 1 ∩ {ζ | t ≤ ‖ζ‖})) :=
  ((isCompact_closedBall 0 1).inter_right
    (isClosed_le continuous_const continuous_norm)).image_of_continuousOn
    ((S.collar i).continuousOn_symm.mono fun _ hζ ↦
      mem_collar_target_of_le S i (ht.trans_le hζ.2) (mem_closedBall_zero_iff.1 hζ.1))

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] hc hH in
/-- The points of the closed part of a collar lie in its domain, outside the inner circle. -/
private theorem mem_collar_annulus (i : Fin S.numEnds) {t : ℝ} (ht : S.inner i < t) {y : X}
    (hy : y ∈ (S.collar i).symm '' (closedBall 0 1 ∩ {ζ | t ≤ ‖ζ‖})) :
    y ∈ (S.collar i).source ∧ t ≤ ‖S.collar i y‖ := by
  obtain ⟨ζ, hζ, rfl⟩ := hy
  have h := mem_collar_target_of_le S i (ht.trans_le hζ.2) (mem_closedBall_zero_iff.1 hζ.1)
  refine ⟨(S.collar i).map_target h, ?_⟩
  rw [(S.collar i).right_inv h]
  exact hζ.2

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] hc hH in
/-- A funnel lies in the closed part of its collar. -/
private theorem funnel_subset_collar_annulus (i : Fin S.numEnds) (t : ℝ) :
    S.funnel i t ⊆ (S.collar i).symm '' (closedBall 0 1 ∩ {ζ | t ≤ ‖ζ‖}) :=
  fun x hx ↦ ⟨S.collar i x, ⟨mem_closedBall_zero_iff.2 hx.2.2.le, hx.2.1.le⟩,
    (S.collar i).left_inv hx.1⟩

omit [IsManifold 𝓘(ℂ) 1 X] hc hH in
/-- A member which is at most `m ≥ 0` on a circle of a collar is at most `m` on the side of the
circle away from the boundary, if the pole is on the other side. -/
private theorem le_of_notMem_funnel (i : Fin S.numEnds) {t : ℝ} (ht : S.inner i < t)
    {z : X} (hz : z ∈ S.funnel i t) {v : X → ℝ} (hv : v ∈ perronFamily S.carrier z) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ ζ ∈ sphere (0 : ℂ) t, v ((S.collar i).symm ζ) ≤ m) {x : X}
    (hx : x ∈ S.carrier) (hxt : x ∉ S.funnel i t) : v x ≤ m := by
  set ψ := S.collar i
  set A : Set ℂ := closedBall 0 1 ∩ {ζ | t ≤ ‖ζ‖}
  have hB : IsCompact (ψ.symm '' A) := isCompact_collar_annulus S i ht
  have hmemA : ∀ y ∈ ψ.symm '' A, y ∈ ψ.source ∧ t ≤ ‖ψ y‖ :=
    fun y hy ↦ mem_collar_annulus S i ht hy
  have hcirc : ∀ y ∈ S.carrier, y ∈ ψ.symm '' A → y ∉ S.funnel i t → v y ≤ m := by
    intro y hy hyA hyt
    obtain ⟨hys, hyn⟩ := hmemA y hyA
    have hy1 := (S.mem_carrier_iff i y hys).1 hy
    have h : ‖ψ y‖ = t := le_antisymm (not_lt.1 fun h ↦ hyt ⟨hys, h, hy1⟩) hyn
    have := hm (ψ y) (mem_sphere_zero_iff_norm.2 h)
    rwa [ψ.left_inv hys] at this
  by_cases hxA : x ∈ ψ.symm '' A
  · exact hcirc x hx hxA hxt
  have hzA : z ∈ ψ.symm '' A := funnel_subset_collar_annulus S i t hz
  set W := S.carrier \ ψ.symm '' A
  have hW : IsOpen W := S.isOpen_carrier.sdiff hB.isClosed
  have hzW : z ∉ W := fun h ↦ h.2 hzA
  have hWz : W ⊆ S.carrier \ {z} := fun y hy ↦
    ⟨hy.1, fun h ↦ hzW (mem_singleton_iff.1 h ▸ hy)⟩
  obtain ⟨h1, ⟨K, hKS, hK, hK0⟩, -⟩ := hv
  refine (h1.mono hWz).le_of_compact hW (fun h ↦ hzW (h ▸ mem_univ z)) (fun m' hm' ↦
    ⟨(K \ S.funnel i t) ∩ v ⁻¹' Ici m', ?_, ?_, fun y hy ↦ ?_⟩) ⟨hx, hxA⟩
  · refine fun y hy ↦ ⟨hKS hy.1.1, fun h ↦ ?_⟩
    exact absurd ((mem_Ici.1 hy.2).trans (hcirc y (hKS hy.1.1) h hy.1.2)) (not_le.2 hm')
  · have hKb := hK.diff (FiniteSurface.isOpen_funnel (S := S) (i := i) t)
    refine hKb.of_isClosed_subset ?_ inter_subset_left
    refine (h1.1.mono fun y hy ↦ ?_).preimage_isClosed_of_isClosed hKb.isClosed isClosed_Ici
    exact ⟨hKS hy.1, fun h ↦ hy.2 (mem_singleton_iff.1 h ▸ hz)⟩
  · by_cases hyK : y ∈ K
    · refine (not_le.1 fun h ↦ hy.2 ⟨⟨hyK, fun hf ↦ hy.1.2 ?_⟩, h⟩).le
      exact funnel_subset_collar_annulus S i t hf
    · rw [hK0 y hyK]
      linarith

/-- The majorant in a collar: `c` times the Green function of the unit disc with pole at the
image of `z`, plus `d` times the harmonic measure of the circle of radius `t`. -/
private noncomputable def collarMajorant (i : Fin S.numEnds) (t : ℝ) (z : X) (c d : ℝ)
    (y : X) : ℝ :=
  c * -Real.log (pseudoHyperbolicExpr (S.collar i y) (S.collar i z))
    + d * (Real.log ‖S.collar i y‖ / Real.log t)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] hc hH in
/-- The collar majorant is harmonic on the funnel without the pole. -/
private theorem isHarmonicOn_collarMajorant (i : Fin S.numEnds) {t : ℝ} (ht0 : 0 < t)
    {z : X} (hz : z ∈ S.funnel i t) (c d : ℝ) :
    IsHarmonicOn (collarMajorant S i t z c d) (S.funnel i t ∩ {z}ᶜ) := by
  set ψ := S.collar i
  have hψ : ψ ∈ charts X := S.collar_mem i
  set b := ψ z with hbdef
  have hb1 : ‖b‖ < 1 := hz.2.2
  refine isHarmonicOn_of_exists_chart fun y hy ↦ ⟨ψ, hψ, hy.1.1, ?_⟩
  have hy1 : ‖ψ y‖ < 1 := hy.1.2.2
  have hy0 : ψ y ≠ 0 := norm_pos_iff.1 (ht0.trans hy.1.2.1)
  have hyb : ψ y ≠ b := fun e ↦ hy.2 (ψ.injOn hy.1.1 hz.1 e)
  have h1 : HarmonicAt (fun ζ ↦ c * (Real.log ‖1 - conj b * ζ‖ - Real.log ‖ζ - b‖)
      + d / Real.log t * Real.log ‖ζ‖) (ψ y) := by
    have h2 : HarmonicAt (fun ζ : ℂ ↦ Real.log ‖1 - conj b * ζ‖) (ψ y) := by
      have := one_sub_norm_le_norm_one_sub_conj_mul (b := b) hy1.le
      exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm
        (norm_pos_iff.1 (by linarith : (0 : ℝ) < ‖1 - conj b * ψ y‖))
    have h3 : HarmonicAt (fun ζ : ℂ ↦ Real.log ‖ζ - b‖) (ψ y) :=
      (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.2 hyb)
    have h4 : HarmonicAt (fun ζ : ℂ ↦ Real.log ‖ζ‖) (ψ y) :=
      analyticAt_id.harmonicAt_log_norm hy0
    exact ((h2.sub h3).const_smul (c := c)).add (h4.const_smul (c := d / Real.log t))
  refine (harmonicAt_congr_nhds ?_).1 h1
  have h5 : ∀ᶠ ζ in 𝓝 (ψ y), ζ ∈ ψ.target ∧ ‖ζ‖ < 1 ∧ ζ ≠ b :=
    (ψ.open_target.eventually_mem (ψ.map_source hy.1.1)).and
      ((continuous_norm.continuousAt.eventually_lt continuousAt_const hy1).and
        (eventually_ne_nhds hyb))
  filter_upwards [h5] with ζ hζ
  simp only [Function.comp_apply, collarMajorant]
  rw [ψ.right_inv hζ.1, ← hbdef, neg_log_pseudoHyperbolicExpr_eq hb1 hζ.2.1.le hζ.2.2]
  ring

omit [T2Space X] [PreconnectedSpace X] hc hH in
/-- Near the pole a member of the Perron family is below the collar majorant with a slightly larger
multiple of the singularity. -/
private theorem eventually_sub_collarMajorant_nonpos (i : Fin S.numEnds) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) {z : X} (hz : z ∈ S.funnel i t) {v : X → ℝ}
    (hv : v ∈ perronFamily S.carrier z) {m η : ℝ} (hm0 : 0 ≤ m) (hη : 0 < η) :
    ∀ᶠ y in 𝓝[≠] z, v y - collarMajorant S i t z (1 + η) m y ≤ 0 := by
  set ψ := S.collar i
  set b := ψ z with hbdef
  have hb1 : ‖b‖ < 1 := hz.2.2
  obtain ⟨-, -, C, hC⟩ := hv
  obtain ⟨C₁, hC₁⟩ := exists_eventually_log_norm_le (chartAt_mem_charts z) (S.collar_mem i)
    (mem_chart_source ℂ z) hz.1
  set C' := C + C₁ - (1 + η) * Real.log (1 - ‖b‖)
  have htend : Tendsto (fun y ↦ Real.log ‖ψ y - b‖) (𝓝[≠] z) atBot := by
    refine tendsto_atBot_mono' _ hC₁ ?_
    exact tendsto_atBot_add_const_right _ C₁ (tendsto_log_norm_chart z)
  filter_upwards [hC, hC₁, nhdsWithin_le_nhds ((FiniteSurface.isOpen_funnel t).mem_nhds hz),
    self_mem_nhdsWithin, htend.eventually (eventually_le_atBot (-C' / η))]
    with y hy1 hy2 hyf hyz hy3
  have h3 := mul_le_mul_of_nonneg_left hy3 hη.le
  rw [mul_div_cancel₀ _ hη.ne'] at h3
  have h4 := Real.log_le_log (by linarith)
    (one_sub_norm_le_norm_one_sub_conj_mul (b := b) hyf.2.2.le)
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 + η by linarith)
  have h6 : 0 ≤ m * (Real.log ‖ψ y‖ / Real.log t) := mul_nonneg hm0
    (div_nonneg_of_nonpos (Real.log_nonpos (norm_nonneg _) hyf.2.2.le)
      (Real.log_neg ht0 ht1).le)
  have hyb : ψ y ≠ b := fun e ↦ hyz (ψ.injOn hyf.1 hz.1 e)
  unfold collarMajorant
  rw [neg_log_pseudoHyperbolicExpr_eq hb1 hyf.2.2.le hyb]
  simp only [C'] at h3
  rw [← hbdef] at hy2
  linarith

omit hc hH in
/-- A member of the Perron family is below the collar majorant with any larger multiple of the
singularity. -/
private theorem le_collarMajorant (i : Fin S.numEnds) {t : ℝ} (ht : S.inner i < t) (ht1 : t < 1)
    {z : X} (hz : z ∈ S.funnel i t) {v : X → ℝ} (hv : v ∈ perronFamily S.carrier z) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ ζ ∈ sphere (0 : ℂ) t, v ((S.collar i).symm ζ) ≤ m) {x : X}
    (hx : x ∈ S.funnel i t) (hxz : x ≠ z) {η : ℝ} (hη : 0 < η) :
    v x ≤ collarMajorant S i t z (1 + η) m x := by
  set ψ := S.collar i
  set b := ψ z with hbdef
  have ht0 : 0 < t := (S.inner_mem i).1.trans ht
  have hb1 : ‖b‖ < 1 := hz.2.2
  have hlt : Real.log t < 0 := Real.log_neg ht0 ht1
  have hden0 : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → 0 < ‖1 - conj b * ζ‖ := fun ζ hζ ↦
    lt_of_lt_of_le (by linarith) (one_sub_norm_le_norm_one_sub_conj_mul hζ)
  have hψne : ∀ y ∈ ψ.source, y ≠ z → ψ y ≠ b := fun y hy h e ↦ h (ψ.injOn hy hz.1 e)
  set W := S.funnel i t ∩ {z}ᶜ
  have hW : IsOpen W := (FiniteSurface.isOpen_funnel t).inter isOpen_compl_singleton
  have hWz : W ⊆ S.carrier \ {z} := fun y hy ↦ ⟨funnel_subset S i t hy.1, hy.2⟩
  have hxW : x ∈ W := ⟨hx, hxz⟩
  set Φ := collarMajorant S i t z (1 + η) m with hΦ
  have hΦh : IsHarmonicOn Φ W := isHarmonicOn_collarMajorant S i ht0 hz _ _
  have hΦ0 : ∀ y ∈ W, 0 ≤ Φ y := fun y hy ↦
    add_nonneg (mul_nonneg (by linarith)
        (neg_log_pseudoHyperbolicExpr_nonneg hy.1.2.2 hb1))
      (mul_nonneg hm0
        (div_nonneg_of_nonpos (Real.log_nonpos (norm_nonneg _) hy.1.2.2.le) hlt.le))
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (eventually_sub_collarMajorant_nonpos S i ht0 ht1 hz hv hm0 hη))
  obtain ⟨h1, ⟨K, hKS, hK, hK0⟩, -⟩ := hv
  set A : Set ℂ := closedBall 0 1 ∩ {ζ | t ≤ ‖ζ‖}
  set L := (K ∩ ψ.symm '' A) \ N
  have hL : IsCompact L := (hK.inter (isCompact_collar_annulus S i ht)).diff hNo
  have hLm : ∀ y ∈ L, y ∈ S.carrier ∧ y ∈ ψ.source ∧ t ≤ ‖ψ y‖ ∧ ‖ψ y‖ < 1 ∧ y ≠ z := by
    intro y hy
    obtain ⟨⟨hyK, hyA⟩, hyN⟩ := hy
    obtain ⟨hys, hyn⟩ := mem_collar_annulus S i ht hyA
    exact ⟨hKS hyK, hys, hyn, (S.mem_carrier_iff i y hys).1 (hKS hyK), fun h ↦ hyN (h ▸ hzN)⟩
  have hΦc : ContinuousOn (fun y ↦ v y - Φ y) L := by
    have hψc : ContinuousOn ψ L := ψ.continuousOn.mono fun y hy ↦ (hLm y hy).2.1
    have h3 : ContinuousOn (fun y ↦ pseudoHyperbolicExpr (ψ y) b) L := by
      simp only [pseudoHyperbolicExpr_eq_norm_div_norm]
      refine (hψc.sub continuousOn_const).norm.div
        (continuousOn_const.sub (continuousOn_const.mul hψc)).norm fun y hy ↦
          (hden0 _ (hLm y hy).2.2.2.1.le).ne'
    have h4 : ContinuousOn (fun y ↦ -Real.log (pseudoHyperbolicExpr (ψ y) b)) L := by
      refine (h3.log fun y hy ↦ ?_).neg
      have hy' := hLm y hy
      rw [pseudoHyperbolicExpr_eq_norm_div_norm]
      exact (div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hψne y hy'.2.1 hy'.2.2.2.2)))
        (hden0 _ hy'.2.2.2.1.le)).ne'
    have h5 : ContinuousOn (fun y ↦ Real.log ‖ψ y‖ / Real.log t) L :=
      (hψc.norm.log fun y hy ↦ (ht0.trans_le (hLm y hy).2.2.1).ne').div_const _
    refine (h1.1.mono fun y hy ↦ ⟨(hLm y hy).1, (hLm y hy).2.2.2.2⟩).sub ?_
    exact (continuousOn_const.mul h4).add (continuousOn_const.mul h5)
  have hsub : IsSubharmonicOn (fun y ↦ v y + -Φ y) W :=
    (h1.mono hWz).add (IsHarmonicOn.isSubharmonicOn fun e' he' ζ hζ ↦ (hΦh e' he' ζ hζ).neg) hW
  have := hsub.le_of_compact (m := 0) hW
    (fun h ↦ (h ▸ mem_univ z : z ∈ W).2 rfl)
    (fun m' hm' ↦ ⟨L ∩ (fun y ↦ v y - Φ y) ⁻¹' Ici m', ?_, ?_, fun y hy ↦ ?_⟩) hxW
  · linarith
  · rintro y ⟨hy, hym⟩
    have hy' := hLm y hy
    refine ⟨⟨hy'.2.1, hy'.2.2.1.lt_of_ne fun h ↦ ?_, hy'.2.2.2.1⟩, hy'.2.2.2.2⟩
    have h6 : v y ≤ m := by
      have := hm (ψ y) (mem_sphere_zero_iff_norm.2 h.symm)
      rwa [ψ.left_inv hy'.2.1] at this
    have h9 : v y - Φ y ≤ 0 := by
      have := mul_nonneg (show (0 : ℝ) ≤ 1 + η by linarith)
        (neg_log_pseudoHyperbolicExpr_nonneg hy'.2.2.2.1 hb1)
      have h7 : Real.log ‖ψ y‖ / Real.log t = 1 := by
        rw [← h]
        exact div_self hlt.ne
      simp only [hΦ, collarMajorant]
      rw [show S.collar i y = ψ y from rfl, ← hbdef, h7]
      linarith
    exact absurd ((mem_Ici.1 hym).trans h9) (not_le.2 hm')
  · exact hL.of_isClosed_subset
      (hΦc.preimage_isClosed_of_isClosed hL.isClosed isClosed_Ici) inter_subset_left
  · rw [← sub_eq_add_neg]
    refine (not_le.1 fun h ↦ ?_).le
    by_cases hyN : y ∈ N
    · exact (not_le.2 hm') (h.trans (hN y hyN hy.1.2))
    by_cases hyK : y ∈ K
    · exact hy.2 ⟨⟨⟨hyK, funnel_subset_collar_annulus S i t hy.1.1⟩, hyN⟩, h⟩
    · have h10 := hΦ0 y hy.1
      rw [hK0 y hyK] at h
      exact (not_le.2 hm') (h.trans (by linarith))

omit hc hH in
/-- The comparison of a member with the Green function of the unit disc in a collar. -/
private theorem le_neg_log_add (i : Fin S.numEnds) {t : ℝ} (ht : S.inner i < t) (ht1 : t < 1)
    {z : X} (hz : z ∈ S.funnel i t) {v : X → ℝ} (hv : v ∈ perronFamily S.carrier z) {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ ζ ∈ sphere (0 : ℂ) t, v ((S.collar i).symm ζ) ≤ m) {x : X}
    (hx : x ∈ S.funnel i t) (hxz : x ≠ z) :
    v x ≤ -Real.log (pseudoHyperbolicExpr (S.collar i x) (S.collar i z))
      + m * (Real.log ‖S.collar i x‖ / Real.log t) := by
  have hGx := neg_log_pseudoHyperbolicExpr_nonneg hx.2.2 hz.2.2
  set G := -Real.log (pseudoHyperbolicExpr (S.collar i x) (S.collar i z))
  set Q := Real.log ‖S.collar i x‖ / Real.log t
  by_contra! hlt'
  set d := v x - (G + m * Q)
  have : 0 < d := by linarith
  have key : v x ≤ (1 + d / (2 * (G + 1))) * G + m * Q :=
    le_collarMajorant S i ht ht1 hz hv hm0 hm hx hxz (div_pos this (by linarith))
  have h2 : d / (2 * (G + 1)) * G ≤ d / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] hc hH in
/-- A point of a circle of a collar is a point of the surface, different from the points of the
funnels beyond the circle. -/
private theorem collar_symm_circle (i : Fin S.numEnds) {t t₁ : ℝ} (ht : S.inner i < t)
    (htt : t < t₁) (ht₁ : t₁ < 1) {z : X} (hz : z ∈ S.funnel i t₁) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) t) :
    (S.collar i).symm ζ ∈ S.carrier ∧ (S.collar i).symm ζ ≠ z ∧
      (S.collar i).symm ζ ∈ (S.collar i).source ∧ S.collar i ((S.collar i).symm ζ) = ζ := by
  set ψ := S.collar i with hψ
  rw [mem_sphere_zero_iff_norm] at hζ
  have hζt : ζ ∈ ψ.target := mem_collar_target_of_le S i (hζ ▸ ht) (hζ ▸ (htt.trans ht₁).le)
  have hs := ψ.map_target hζt
  have he := ψ.right_inv hζt
  refine ⟨(S.mem_carrier_iff i _ hs).2 ?_, fun h ↦ ?_, hs, he⟩
  · change ‖ψ (ψ.symm ζ)‖ < 1
    rw [he, hζ]
    exact htt.trans ht₁
  · have h2 := hz.2.1
    rw [← hψ, ← h, he, hζ] at h2
    exact lt_asymm h2 htt

omit hc in
/-- The Green function with a pole in a funnel attains its maximum on every circle of the collar
which separates the pole from the inner end. -/
private theorem exists_isMaxOn_green_circle (i : Fin S.numEnds) {t t₁ : ℝ} (ht : S.inner i < t)
    (htt : t < t₁) (ht₁ : t₁ < 1) {z : X} (hz : z ∈ S.funnel i t₁) :
    ∃ ζ₁ ∈ sphere (0 : ℂ) t, ∀ ζ ∈ sphere (0 : ℂ) t,
      green S.carrier z ((S.collar i).symm ζ) ≤ green S.carrier z ((S.collar i).symm ζ₁) := by
  set ψ := S.collar i
  have hsub : sphere (0 : ℂ) t ⊆ ψ.target := fun ζ hζ ↦ by
    rw [mem_sphere_zero_iff_norm] at hζ
    exact mem_collar_target_of_le S i (hζ ▸ ht) (hζ ▸ (htt.trans ht₁).le)
  have hg := isHarmonicOn_green S.isOpen_carrier (hasFunction_carrier S hH)
    (funnel_subset S i t₁ hz)
  have hcont : ContinuousOn (fun ζ ↦ green S.carrier z (ψ.symm ζ)) (sphere (0 : ℂ) t) :=
    hg.continuousOn.comp (ψ.continuousOn_symm.mono hsub) fun ζ hζ ↦
      have h := collar_symm_circle S i ht htt ht₁ hz hζ
      ⟨h.1, h.2.1⟩
  obtain ⟨ζ₁, hζ₁, h⟩ := (isCompact_sphere (0 : ℂ) t).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 ((S.inner_mem i).1.trans ht).le) hcont
  exact ⟨ζ₁, hζ₁, fun ζ hζ ↦ h hζ⟩

omit hc in
/-- The upper bound for a pole near the boundary. -/
private theorem exists_funnel_green_le (i : Fin S.numEnds) :
    ∃ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ, ∀ z ∈ S.funnel i t, ∀ w ∈ S.carrier, w ≠ z →
      green S.carrier z w ≤ max 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹) + C := by
  have hS := S.isOpen_carrier
  have hHS := hasFunction_carrier S hH
  have hρ := S.inner_mem i
  set ψ := S.collar i with hψ
  set t₀ := (S.inner i + 1) / 2 with ht₀
  set t₀' := (t₀ + 1) / 2 with ht₀'
  have h0 : S.inner i < t₀ := by rw [ht₀]; linarith [hρ.2]
  have h01 : t₀ < 1 := by rw [ht₀]; linarith [hρ.2]
  have h00 : 0 < t₀ := hρ.1.trans h0
  have h0' : t₀ < t₀' := by rw [ht₀']; linarith
  have h0'1 : t₀' < 1 := by rw [ht₀']; linarith
  obtain ⟨tc, htc, hcollar⟩ := S.hypEDist_collar hH i (R := 2) (ε := 1) (t₀ := 0)
    two_pos one_pos one_pos
  set t₁ := (max t₀' tc + 1) / 2 with ht₁
  have hmax : max t₀' tc < 1 := max_lt h0'1 htc.2
  have h1 : t₀' < t₁ := by rw [ht₁]; linarith [le_max_left t₀' tc]
  have h1c : tc < t₁ := by rw [ht₁]; linarith [le_max_right t₀' tc]
  have h11 : t₁ < 1 := by rw [ht₁]; linarith
  set θ := Real.log t₀' / Real.log t₀ with hθ
  have hl0 : Real.log t₀ < 0 := Real.log_neg h00 h01
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one_of_neg hl0]
    exact Real.log_lt_log h00 h0'
  set Gs := Real.log ((1 - t₀' * t₁) / (t₁ - t₀'))
  set Ms := Gs / (1 - θ) with hMs
  refine ⟨t₁, ⟨h0.trans (h0'.trans h1), h11⟩, Ms + Real.log 8, fun z hz w hw hwz ↦ ?_⟩
  have hzS : z ∈ S.carrier := funnel_subset S i t₁ hz
  have hzt : ∀ t ≤ t₁, z ∈ S.funnel i t := fun t ht ↦ ⟨hz.1, ht.trans_lt hz.2.1, hz.2.2⟩
  have hzt₀ := hzt t₀ (h0'.trans h1).le
  -- the maxima of the Green function on the two circles
  obtain ⟨ζ₁, hζ₁, hm⟩ := exists_isMaxOn_green_circle S hH i h0 (h0'.trans h1) h11 hz
  obtain ⟨ζ₂, hζ₂, hm'⟩ := exists_isMaxOn_green_circle S hH i (h0.trans h0') h1 h11 hz
  set m := green S.carrier z (ψ.symm ζ₁)
  set m' := green S.carrier z (ψ.symm ζ₂)
  have hm0 : 0 ≤ m := green_nonneg hS hHS hzS _
  have hm'0 : 0 ≤ m' := green_nonneg hS hHS hzS _
  have hle : ∀ t, S.inner i < t → t < t₁ → ∀ v ∈ perronFamily S.carrier z, ∀ M : ℝ,
      (∀ ζ ∈ sphere (0 : ℂ) t, green S.carrier z (ψ.symm ζ) ≤ M) →
      ∀ ζ ∈ sphere (0 : ℂ) t, v (ψ.symm ζ) ≤ M := fun t ht ht1 v hv M hM ζ hζ ↦
    (le_green hS hHS hzS (collar_symm_circle S i ht ht1 h11 hz hζ).2.1 hv).trans (hM ζ hζ)
  have hmm' : m ≤ m' := by
    refine ciSup_le fun v ↦ ?_
    obtain ⟨hS₁, -, -, he₁⟩ := collar_symm_circle S i h0 (h0'.trans h1) h11 hz hζ₁
    refine le_of_notMem_funnel S i (h0.trans h0') (hzt t₀' h1.le) v.property hm'0
      (hle t₀' (h0.trans h0') h1 v.val v.property m' hm') hS₁ fun h ↦ ?_
    have h2 := h.2.1
    rw [← hψ, he₁, mem_sphere_zero_iff_norm.1 hζ₁] at h2
    exact lt_asymm h2 h0'
  have hm'G : m' ≤ Gs + m * θ := by
    refine ciSup_le fun v ↦ ?_
    obtain ⟨-, hne₂, hs₂, he₂⟩ := collar_symm_circle S i (h0.trans h0') h1 h11 hz hζ₂
    have hn₂ : ‖ζ₂‖ = t₀' := mem_sphere_zero_iff_norm.1 hζ₂
    have hx : ψ.symm ζ₂ ∈ S.funnel i t₀ :=
      ⟨hs₂, by rw [← hψ, he₂, hn₂]; exact h0', by rw [← hψ, he₂, hn₂]; exact h0'1⟩
    refine (le_neg_log_add S i h0 h01 hzt₀ v.property hm0
      (hle t₀ h0 (h0'.trans h1) v.val v.property m hm) hx hne₂).trans ?_
    rw [← hψ, he₂, hn₂, ← hθ]
    gcongr
    exact neg_log_pseudoHyperbolicExpr_le_of_lt_norm hn₂ h1 hz.2.1 hz.2.2
  have hmMs : m ≤ Ms := by
    rw [hMs, le_div_iff₀ (by linarith)]
    linear_combination hmm'.trans hm'G
  have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  refine ciSup_le fun v ↦ ?_
  have hmv := hle t₀ h0 (h0'.trans h1) v.val v.property m hm
  by_cases hwf : w ∈ S.funnel i t₀
  swap
  · have := le_of_notMem_funnel S i h0 hzt₀ v.property hm0 hmv hw hwf
    linarith [le_max_left 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹)]
  refine (le_neg_log_add S i h0 h01 hzt₀ v.property hm0 hmv hwf hwz).trans ?_
  have hratio : m * (Real.log ‖ψ w‖ / Real.log t₀) ≤ m := by
    refine mul_le_of_le_one_right hm0 ?_
    rw [div_le_one_of_neg hl0]
    exact Real.log_le_log h00 hwf.2.1.le
  have hG : -Real.log (pseudoHyperbolicExpr (ψ w) (ψ z))
      ≤ max 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹) + Real.log 8 := by
    have hd0 := hypEDist_toReal_pos S hH hzS hw hwz
    set d := (hypEDist S.carrier z w).toReal
    have hw1 : ‖ψ w‖ < 1 := hwf.2.2
    have hz1 : ‖ψ z‖ < 1 := hz.2.2
    rw [pseudoHyperbolicExpr_comm]
    refine neg_log_le_of_artanh_lt (pseudoHyperbolicExpr_nonneg _ _)
      (pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz1 hw1) hd0 fun h ↦ ?_
    have h2 := ((hcollar z (hzt tc h1c.le)).2 (ψ w) hw1 (by
      rw [hyperbolicDist_def]
      linarith)).2
    rw [← hψ, ψ.left_inv hwf.1] at h2
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    have h4 : 0 ≤ Real.artanh (pseudoHyperbolicExpr (ψ z) (ψ w)) :=
      Real.artanh_nonneg (pseudoHyperbolicExpr_nonneg _ _)
    rw [hyperbolicDist_def, ENNReal.toReal_ofReal (by positivity)] at h3
    linarith
  linarith

/-- The upper bound for the Green function of the surface. -/
private theorem exists_green_carrier_le : ∃ C ≥ (0 : ℝ), ∀ z ∈ S.carrier, ∀ w ∈ S.carrier,
    w ≠ z → green S.carrier z w
      ≤ max 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹) + C := by
  have hfun := fun i ↦ exists_funnel_green_le S hH i
  choose t ht C hC using hfun
  -- the compact part
  have : Nonempty (Fin S.numEnds) := ⟨⟨0, S.numEnds_pos⟩⟩
  set T := Finset.univ.sup' Finset.univ_nonempty t
  have hT1 : T < 1 := (Finset.sup'_lt_iff _).2 fun i _ ↦ (ht i).2
  have htT : ∀ i, t i ≤ T := fun i ↦ Finset.le_sup' t (Finset.mem_univ i)
  set t₂ := (T + 1) / 2 with ht₂
  have hTt₂ : T < t₂ := by rw [ht₂]; linarith
  have ht₂1 : t₂ < 1 := by rw [ht₂]; linarith
  have hcore := S.isCompact_core hc ht₂1
  have hnhds : ∀ z₀ ∈ S.core t₂, ∃ U ∈ 𝓝 z₀, ∃ C : ℝ, ∀ z ∈ U, ∀ w ∈ S.carrier, w ≠ z →
      green S.carrier z w ≤ max 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹) + C :=
    fun z₀ hz₀ ↦ exists_nhds_green_le S hH hz₀.1
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ z ∈ S.core t₂, ∀ w ∈ S.carrier, w ≠ z →
      green S.carrier z w ≤ max 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹) + C₀ := by
    refine hcore.induction_on (p := fun L ↦ ∃ C₀ : ℝ, ∀ z ∈ L, ∀ w ∈ S.carrier, w ≠ z →
      green S.carrier z w ≤ max 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹) + C₀)
      ⟨0, fun z hz ↦ hz.elim⟩ (fun L L' h ⟨C, hC⟩ ↦ ⟨C, fun z hz ↦ hC z (h hz)⟩) ?_ ?_
    · rintro L L' ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨max C C', fun z hz w hw hwz ↦ ?_⟩
      rcases hz with hz | hz
      · exact (hC z hz w hw hwz).trans (add_le_add_right (le_max_left _ _) _)
      · exact (hC' z hz w hw hwz).trans (add_le_add_right (le_max_right _ _) _)
    · intro z₀ hz₀
      obtain ⟨U, hU, hC⟩ := hnhds z₀ hz₀
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hC⟩
  set D := Finset.univ.sup' Finset.univ_nonempty C
  refine ⟨max (max C₀ D) 0, le_max_right _ _, fun z hz w hw hwz ↦ ?_⟩
  by_cases hzc : z ∈ S.core t₂
  · exact (hC₀ z hzc w hw hwz).trans
      (add_le_add_right ((le_max_left _ _).trans (le_max_left _ _)) _)
  obtain ⟨i, hi⟩ : ∃ i, z ∈ S.funnel i t₂ := by
    by_contra h
    exact hzc ⟨hz, by simpa using h⟩
  have hzi : z ∈ S.funnel i (t i) := ⟨hi.1, ((htT i).trans_lt hTt₂).trans hi.2.1, hi.2.2⟩
  refine (hC i z hzi w hw hwz).trans (add_le_add_right ?_ _)
  exact (Finset.le_sup' C (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The Green functions of the subsets of `S` are uniformly bounded away from the pole. -/
theorem FiniteSurface.exists_green_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ V ⊆ S.carrier, IsOpen V → ∀ z ∈ V, ∀ w,
      ENNReal.ofReal ε ≤ hypEDist S.carrier z w → green V z w ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_green_carrier_le S hc hH
  refine ⟨max 0 (Real.log ε⁻¹) + C, fun V hVS hV z hz w hd ↦ ?_⟩
  by_cases hw : w ∈ V
  swap
  · rw [green_eq_zero hw]
    exact add_nonneg (le_max_left _ _) hC0
  have hzS := hVS hz
  have hwz : w ≠ z := by
    rintro rfl
    rw [hypEDist_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hd
    exact hd.not_gt hε
  refine (green_mono hV S.isOpen_carrier (hasFunction_carrier S hH) hVS hz w).trans
    ((hC z hzS w (hVS hw) hwz).trans ?_)
  have hne : hypEDist S.carrier z w ≠ ∞ :=
    hypEDist_ne_top S.isOpen_carrier S.isConnected_carrier.isPreconnected hzS (hVS hw)
  have h1 := ENNReal.toReal_mono hne hd
  rw [ENNReal.toReal_ofReal hε.le] at h1
  gcongr max 0 ?_ + C
  exact Real.log_le_log (inv_pos.2 (hε.trans_le h1)) (inv_anti₀ hε h1)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] hc hH in
/-- The hyperbolic distance of the unit disc is less than `s / 2` exactly when the
pseudo-hyperbolic expression is less than `tanh (s / 2)`. -/
private theorem two_mul_hyperbolicDist_lt_iff {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) (s : ℝ) :
    2 * hyperbolicDist a ζ < s ↔ pseudoHyperbolicExpr ζ a < Real.tanh (s / 2) := by
  rw [pseudoHyperbolicExpr_comm]
  have hp : pseudoHyperbolicExpr a ζ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (pseudoHyperbolicExpr_nonneg _ _),
      pseudoHyperbolicExpr_lt_one_of_norm_lt_one ha hζ⟩
  rw [hyperbolicDist_def]
  conv_rhs => rw [← Real.tanh_artanh hp]
  rw [Real.tanh_strictMono.lt_iff_lt]
  constructor <;> intro h <;> linarith

omit [PreconnectedSpace X] hc in
/-- A compact subset of the surface lies in a hyperbolic disc with any given centre. -/
private theorem exists_subset_hypDisc {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier)
    {p : X} (hp : p ∈ S.carrier) : ∃ R > (0 : ℝ), K ⊆ hypDisc S.carrier p R := by
  have hfin : ∀ w ∈ K, hypEDist S.carrier p w ≠ ∞ := fun w hw ↦
    hypEDist_ne_top S.isOpen_carrier S.isConnected_carrier.isPreconnected hp (hKS hw)
  have hcont : ContinuousOn (fun w ↦ (hypEDist S.carrier p w).toReal) K :=
    ENNReal.continuousOn_toReal.comp
      ((continuousOn_hypEDist S.isOpen_carrier hH p).mono hKS) hfin
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  refine ⟨|M| + 1, by positivity, fun w hw ↦ ⟨hKS hw, ?_⟩⟩
  refine (ENNReal.lt_ofReal_iff_toReal_lt (hfin w hw)).2 ?_
  exact (hM (mem_image_of_mem _ hw)).trans_lt ((le_abs_self M).trans_lt (lt_add_one _))

omit hc hH in
/-- Near the pole the Green function of an open set is at least `log (3 / 2)`. -/
private theorem log_le_green_of_dist_lt {V : Set X} (hV : IsOpen V) (hHV : HasFunction V)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {a : ℂ} {r ρ : ℝ} (hr : 0 < r)
    (hρ : closedBall a ρ ⊆ e.target ∩ e.symm ⁻¹' V) (hρr : 4 * r ≤ ρ) {z x : X} (hzV : z ∈ V)
    (hzs : z ∈ e.source) (hzb : dist (e z) a < r) (hx : x ∈ e.symm '' closedBall a r)
    (hxz : x ≠ z) : Real.log (3 / 2) ≤ green V z x := by
  have hbt : closedBall a r ⊆ e.target :=
    (closedBall_subset_closedBall (by linarith only [hρr, hr])).trans (hρ.trans inter_subset_left)
  obtain ⟨hxs, hxb⟩ := (mem_chart_symm_image hbt).1 hx
  have h3 : closedBall (e z) (3 * r) ⊆ e.target ∩ e.symm ⁻¹' V :=
    (closedBall_subset_closedBall' (by linarith only [hρr, hzb])).trans hρ
  refine le_trans ?_ (log_div_le_green hV hHV hzV he hzs (by positivity) h3 hxs hxz)
  have hd : 0 < ‖e x - e z‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hxz (e.injOn hxs hzs h))
  refine Real.log_le_log (by norm_num) ?_
  rw [le_div_iff₀ hd, ← dist_eq_norm]
  have h4 := dist_triangle_right (e x) (e z) a
  have h5 : dist (e x) a ≤ r := hxb
  linarith

omit hc hH in
/-- Comparison of the Green functions with two poles in a coordinate disc: if on the boundary
circle the first is at most `m` and the second is at least `c > 0`, then outside the closed disc
the first is at most `m / c` times the second. -/
private theorem green_le_div_mul_green {V : Set X} (hV : IsOpen V) (hHV : HasFunction V)
    {e : OpenPartialHomeomorph X ℂ} {a : ℂ} {r : ℝ} (hbt : closedBall a r ⊆ e.target) {z₀ z w : X}
    (hz₀V : z₀ ∈ V) (hzV : z ∈ V) (hz₀b : z₀ ∈ e.symm '' ball a r)
    (hzb : z ∈ e.symm '' ball a r) {m c : ℝ} (hm0 : 0 ≤ m) (hc0 : 0 < c)
    (hne : ∀ u ∈ sphere a r, e.symm u ≠ z₀) (h₀ : ∀ u ∈ sphere a r, green V z₀ (e.symm u) ≤ m)
    (h : ∀ u ∈ sphere a r, c ≤ green V z (e.symm u)) (hw : w ∈ V)
    (hwB : w ∉ e.symm '' closedBall a r) : green V z₀ w ≤ m / c * green V z w := by
  have hg := isHarmonicOn_green hV hHV hzV
  set B := e.symm '' closedBall a r
  refine ciSup_le fun v ↦ ?_
  obtain ⟨h1, ⟨Kv, hKvV, hKv, hKv0⟩, -⟩ := v.property
  have hW : IsOpen (V \ B) := hV.sdiff (isCompact_chart_closedBall hbt).isClosed
  have hz₀W : z₀ ∉ V \ B := fun h ↦ h.2 (image_mono ball_subset_closedBall hz₀b)
  have hWz₀ : V \ B ⊆ V \ {z₀} := fun y hy ↦
    ⟨hy.1, fun h ↦ hz₀W (mem_singleton_iff.1 h ▸ hy)⟩
  have hWz : V \ B ⊆ V \ {z} := fun y hy ↦
    ⟨hy.1, fun h ↦ hy.2 (mem_singleton_iff.1 h ▸ image_mono ball_subset_closedBall hzb)⟩
  set Ψ : X → ℝ := fun y ↦ v.val y + -(m / c * green V z y)
  have hmc : 0 ≤ m / c := div_nonneg hm0 hc0.le
  have hΨ : IsSubharmonicOn Ψ (V \ B) := by
    refine (h1.mono hWz₀).add (IsHarmonicOn.isSubharmonicOn fun e' he' ζ hζ ↦ ?_) hW
    exact ((hg.mono hWz e' he' ζ hζ).const_smul (c := m / c)).neg
  have hcirc : ∀ y ∈ B, y ∉ e.symm '' ball a r → Ψ y ≤ 0 := by
    rintro y hyB hy
    obtain ⟨u, hu, rfl⟩ := hyB
    rw [← ball_union_sphere] at hu
    have hus := hu.resolve_left fun h ↦ hy (mem_image_of_mem _ h)
    have h3 : v.val (e.symm u) ≤ m :=
      (le_green hV hHV hz₀V (hne u hus) v.property).trans (h₀ u hus)
    have h4 := mul_le_mul_of_nonneg_left (h u hus) hmc
    rw [div_mul_cancel₀ _ hc0.ne'] at h4
    simp only [Ψ]
    linarith
  have := hΨ.le_of_compact (m := 0) hW (fun h ↦ hz₀W (h ▸ mem_univ z₀)) (fun m' hm' ↦
    ⟨(Kv \ e.symm '' ball a r) ∩ Ψ ⁻¹' Ici m', ?_, ?_, fun y hy ↦ ?_⟩)
    (show w ∈ V \ B from ⟨hw, hwB⟩)
  · simp only [Ψ] at this
    linarith
  · refine fun y hy ↦ ⟨hKvV hy.1.1, fun h ↦ ?_⟩
    exact absurd ((mem_Ici.1 hy.2).trans (hcirc y h hy.1.2)) (not_le.2 hm')
  · have hKb := hKv.diff (isOpen_chart_ball (e := e) hbt)
    refine hKb.of_isClosed_subset ?_ inter_subset_left
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hKb.isClosed isClosed_Ici
    refine (h1.1.mono fun y hy ↦ ?_).add
      (continuousOn_const.mul (hg.continuousOn.mono fun y hy ↦ ?_)).neg
    · exact ⟨hKvV hy.1, fun h ↦ hy.2 (mem_singleton_iff.1 h ▸ hz₀b)⟩
    · exact ⟨hKvV hy.1, fun h ↦ hy.2 (mem_singleton_iff.1 h ▸ hzb)⟩
  · by_cases hyK : y ∈ Kv
    · refine (not_le.1 fun h ↦ hy.2 ⟨⟨hyK, fun hb' ↦ ?_⟩, h⟩).le
      exact hy.1.2 (image_mono ball_subset_closedBall hb')
    · have h2 := mul_nonneg hmc (green_nonneg hV hHV hzV y)
      simp only [Ψ, hKv0 y hyK]
      linarith

omit hc in
/-- A uniform lower bound for the Green functions of large discs with centre in a compact set. -/
theorem FiniteSurface.exists_le_green {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier) :
    ∃ r₁ κ : ℝ, 0 < κ ∧ ∀ r ≥ r₁, ∀ z ∈ K, ∀ w ∈ K, w ≠ z →
      κ ≤ green (hypDisc S.carrier z r) z w := by
  have hS := S.isOpen_carrier
  have hHS := hasFunction_carrier S hH
  obtain ⟨p, hp⟩ := S.isConnected_carrier.nonempty
  obtain ⟨R, hR, hKV⟩ := exists_subset_hypDisc S hH hK hKS hp
  set V := hypDisc S.carrier p R
  have hV : IsOpen V := isOpen_hypDisc hS hH p R
  have hVS : V ⊆ S.carrier := fun u hu ↦ hu.1
  have hVc : IsPreconnected V := isPreconnected_hypDisc hp R
  have hHV : HasFunction V := hHS.mono hVS
  -- it is enough to bound the Green function of the fixed disc `V`
  suffices h : ∃ κ > (0 : ℝ), ∀ z ∈ K, ∀ w ∈ K, w ≠ z → κ ≤ green V z w by
    obtain ⟨κ, hκ, h⟩ := h
    refine ⟨2 * R, κ, hκ, fun r hr z hz w hw hwz ↦ (h z hz w hw hwz).trans ?_⟩
    have hsub : V ⊆ hypDisc S.carrier z r := fun u hu ↦ by
      refine ⟨hu.1, ?_⟩
      have h1 := (hKV hz).2
      rw [hypEDist_comm] at h1
      refine lt_of_le_of_lt (hypEDist_triangle z p u) ?_
      refine (ENNReal.add_lt_add h1 hu.2).trans_le ?_
      rw [← ENNReal.ofReal_add hR.le hR.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact green_mono hV (isOpen_hypDisc hS hH z r) (hHS.mono fun u hu ↦ hu.1) hsub (hKV hz) w
  refine hK.induction_on (p := fun L ↦ ∃ κ > (0 : ℝ), ∀ z ∈ L, ∀ w ∈ K, w ≠ z → κ ≤ green V z w)
    ⟨1, one_pos, fun z hz ↦ hz.elim⟩ (fun L L' h ⟨κ, hκ, hC⟩ ↦ ⟨κ, hκ, fun z hz ↦ hC z (h hz)⟩)
    ?_ fun z₀ hz₀ ↦ ?_
  · rintro L L' ⟨κ, hκ, hC⟩ ⟨κ', hκ', hC'⟩
    refine ⟨min κ κ', lt_min hκ hκ', fun z hz w hw hwz ↦ ?_⟩
    rcases hz with hz | hz
    · exact (min_le_left _ _).trans (hC z hz w hw hwz)
    · exact (min_le_right _ _).trans (hC' z hz w hw hwz)
  set e := chartAt ℂ z₀
  have he : e ∈ charts X := chartAt_mem_charts z₀
  have hes : z₀ ∈ e.source := mem_chart_source ℂ z₀
  obtain ⟨ρ, hρ, hρb⟩ : ∃ ρ > (0 : ℝ), closedBall (e z₀) ρ ⊆ e.target ∩ e.symm ⁻¹' V := by
    obtain ⟨ρ, h1, h2⟩ := ((eventually_closedBall_chart_subset hV hes (hKV hz₀)).and
      self_mem_nhdsWithin).exists
    exact ⟨ρ, h2, h1⟩
  set r := ρ / 4 with hr4
  have hr : 0 < r := by positivity
  have hb : closedBall (e z₀) r ⊆ e.target ∩ e.symm ⁻¹' V :=
    (closedBall_subset_closedBall (by linarith)).trans hρb
  have hbt : closedBall (e z₀) r ⊆ e.target := hb.trans inter_subset_left
  have hbo : ball (e z₀) r ⊆ e.target := ball_subset_closedBall.trans hbt
  set U := e.source ∩ e ⁻¹' ball (e z₀) r
  have hUn : U ∈ 𝓝 z₀ :=
    (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hes, mem_ball_self hr⟩
  set B := e.symm '' closedBall (e z₀) r
  have hBV : B ⊆ V := image_subset_iff.2 (hb.trans inter_subset_right)
  have hUB : U ⊆ e.symm '' ball (e z₀) r := fun u hu ↦
    (mem_chart_symm_image hbo).2 ⟨hu.1, hu.2⟩
  have hUV : U ⊆ V := fun u hu ↦ hBV (image_mono ball_subset_closedBall (hUB hu))
  set c := Real.log (3 / 2)
  have hc0 : 0 < c := Real.log_pos (by norm_num)
  -- the lower bound near the pole
  have hnear : ∀ z ∈ U, ∀ x ∈ B, x ≠ z → c ≤ green V z x := fun z hz x hx hxz ↦
    log_le_green_of_dist_lt hV hHV he hr hρb (by linarith) (hUV hz) hz.1 hz.2 hx hxz
  have hz₀V := hKV hz₀
  have hg₀ := isHarmonicOn_green hV hHV hz₀V
  have hz₀b : z₀ ∈ e.symm '' ball (e z₀) r := hUB (mem_of_mem_nhds hUn)
  have hsph : ∀ w ∈ sphere (e z₀) r, e.symm w ∈ V ∧ e.symm w ≠ z₀ := fun w hw ↦ by
    have hws := sphere_subset_closedBall hw
    refine ⟨(hb hws).2, fun h ↦ hr.ne ?_⟩
    rw [← mem_sphere.1 hw, ← e.right_inv (hbt hws), h, dist_self]
  obtain ⟨w₁, hw₁, hmax⟩ := (isCompact_sphere (e z₀) r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 hr.le) (f := fun w ↦ green V z₀ (e.symm w))
    (hg₀.continuousOn.comp (e.continuousOn_symm.mono (sphere_subset_closedBall.trans hbt))
      hsph)
  set m := green V z₀ (e.symm w₁)
  have hm0 : 0 < m := green_pos hV hVc hHV hz₀V (hsph w₁ hw₁).1 (hsph w₁ hw₁).2
  -- the minimum of the Green function with pole `z₀` away from the disc
  set L := K \ e.symm '' ball (e z₀) r
  have hL : IsCompact L := hK.diff (isOpen_chart_ball hbt)
  have hLV : ∀ x ∈ L, x ∈ V ∧ x ≠ z₀ := fun x hx ↦ ⟨hKV hx.1, fun h ↦ hx.2 (h ▸ hz₀b)⟩
  obtain ⟨μ, hμ, hμL⟩ : ∃ μ > (0 : ℝ), ∀ x ∈ L, μ ≤ green V z₀ x := by
    rcases L.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx ↦ by simp [h] at hx⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hL.exists_isMinOn h (hg₀.continuousOn.mono hLV)
    exact ⟨_, green_pos hV hVc hHV hz₀V (hLV x₀ hx₀).1 (hLV x₀ hx₀).2, fun x hx ↦ hmin hx⟩
  refine ⟨U, mem_nhdsWithin_of_mem_nhds hUn, min c (c / m * μ),
    lt_min hc0 (mul_pos (div_pos hc0 hm0) hμ), fun z hz w hw hwz ↦ ?_⟩
  by_cases hwB : w ∈ B
  · exact (min_le_left _ _).trans (hnear z hz w hwB hwz)
  have hwL : w ∈ L := ⟨hw, fun h ↦ hwB (image_mono ball_subset_closedBall h)⟩
  refine (min_le_right _ _).trans ?_
  have key : green V z₀ w ≤ m / c * green V z w := by
    refine green_le_div_mul_green hV hHV hbt hz₀V (hUV hz) hz₀b (hUB hz) hm0.le hc0
      (fun u hu ↦ (hsph u hu).2) (fun u hu ↦ hmax hu) (fun u hu ↦ ?_) (hKV hw) hwB
    refine hnear z hz _ (image_mono sphere_subset_closedBall (mem_image_of_mem _ hu)) fun h ↦ ?_
    have h1 : dist (e z) (e z₀) < r := hz.2
    rw [← h, e.right_inv (hbt (sphere_subset_closedBall hu)), mem_sphere.1 hu] at h1
    exact lt_irrefl _ h1
  have h2 := mul_le_mul_of_nonneg_left ((hμL w hwL).trans key) (div_pos hc0 hm0).le
  rwa [← mul_assoc, div_mul_div_cancel₀ hm0.ne', div_self hc0.ne', one_mul] at h2

variable [MeasurableSpace X] [BorelSpace X] {A : Measure X}

/-- The integrals of the Green function with respect to the hyperbolic area are uniformly
bounded. -/
theorem FiniteSurface.exists_integral_green_le (hA : IsHypArea S.carrier A) :
    (∀ K ⊆ S.carrier, IsCompact K → ∃ C : NNReal, ∀ z ∈ S.carrier,
      ∫⁻ w in K, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C) ∧
    ∀ a : ℝ, ∃ C : NNReal, ∀ z ∈ S.carrier,
      ∫⁻ w in hypDisc S.carrier z a, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C := by
  have hS := S.isOpen_carrier
  obtain ⟨C, -, hC⟩ := exists_green_carrier_le S hc hH
  obtain ⟨⟨C₁, hC₁⟩, -, -⟩ := S.area_hypDisc hc hH hA one_pos
  -- the sum of the areas of the discs of radius `exp (-k)`
  set q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1))
  set T : ℝ≥0∞ := ENNReal.ofReal C₁ * (1 - q)⁻¹
  have hq : q < 1 := ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hT : T ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne')
  have key : ∀ z ∈ S.carrier, ∀ M : Set X,
      ∫⁻ w in M, ENNReal.ofReal (green S.carrier z w) ∂A ≤ T + ENNReal.ofReal C * A M := by
    intro z hz M
    set D : ℕ → Set X := fun k ↦ hypDisc S.carrier z (Real.exp (-k))
    have hD : ∀ k, MeasurableSet (D k) := fun k ↦ (isOpen_hypDisc hS hH z _).measurableSet
    set F : X → ℝ≥0∞ := fun w ↦ ∑' k, (D k).indicator 1 w
    have hF : Measurable F := Measurable.tsum fun k ↦ measurable_one.indicator (hD k)
    have hpt : ∀ w, ENNReal.ofReal (green S.carrier z w) ≤ F w + ENNReal.ofReal C := by
      intro w
      by_cases hw : w ∈ S.carrier
      swap
      · simp [green_eq_zero hw]
      rcases eq_or_ne w z with rfl | hwz
      · simp [green_self hz]
      refine (ENNReal.ofReal_le_ofReal (hC z hz w hw hwz)).trans
        (ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _))
      set d := (hypEDist S.carrier z w).toReal
      set l := Real.log d⁻¹ with hl
      rcases le_or_gt l 0 with h | h
      · simp [max_eq_left h]
      have hd := hypEDist_toReal_pos S hH hz hw hwz
      have hne : hypEDist S.carrier z w ≠ ∞ :=
        hypEDist_ne_top hS S.isConnected_carrier.isPreconnected hz hw
      have hmem : ∀ k ∈ Finset.range ⌈l⌉₊, (D k).indicator (1 : X → ℝ≥0∞) w = 1 := by
        intro k hk
        refine indicator_of_mem (show w ∈ hypDisc S.carrier z (Real.exp (-k)) from
          ⟨hw, (ENNReal.lt_ofReal_iff_toReal_lt hne).2 ?_⟩) _
        have h1 : (k : ℝ) < l := Nat.lt_ceil.1 (Finset.mem_range.1 hk)
        rw [hl, Real.log_inv] at h1
        exact (Real.log_lt_iff_lt_exp hd).1 (by linarith)
      rw [max_eq_right h.le]
      refine le_trans ?_ (sum_le_tsum (Finset.range ⌈l⌉₊))
      rw [Finset.sum_congr rfl hmem, Finset.sum_const, Finset.card_range, nsmul_one,
        ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil l)
    have hFT : ∫⁻ w, F w ∂A ≤ T := by
      rw [lintegral_tsum fun k ↦ (measurable_one.indicator (hD k)).aemeasurable]
      simp only [T, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      rw [lintegral_indicator_one (hD k)]
      have h1 : Real.exp (-k) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 k.cast_nonneg)
      refine (hC₁ z hz _ ⟨Real.exp_pos _, h1⟩).trans ?_
      have h2 : Real.exp (-1) ^ k = Real.exp (-k) := by rw [← Real.exp_natCast_mul, mul_neg_one]
      rw [← ENNReal.ofReal_pow (Real.exp_pos (-1)).le, ← ENNReal.ofReal_mul C₁.coe_nonneg, h2]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ C₁.coe_nonneg)
      rw [sq]
      exact mul_le_of_le_one_left (Real.exp_pos _).le h1
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left hF, setLIntegral_const]
    exact add_le_add_left ((setLIntegral_le_lintegral _ _).trans hFT) _
  -- areas of the discs
  have hdisc : ∀ a : ℝ, ∃ C₂ : NNReal, ∀ z ∈ S.carrier, A (hypDisc S.carrier z a) ≤ C₂ := by
    intro a
    rcases le_or_gt a 0 with ha | ha
    · refine ⟨0, fun z _ ↦ ?_⟩
      have : hypDisc S.carrier z a = ∅ := eq_empty_of_forall_notMem fun w hw ↦ by
        have h := hw.2
        rw [ENNReal.ofReal_of_nonpos ha] at h
        exact not_lt_zero h
      simp [this]
    exact (S.area_hypDisc hc hH hA ha).2.1
  have hfin : ∀ (M : Set X) (B : NNReal), A M ≤ B → ∀ z ∈ S.carrier,
      ∫⁻ w in M, ENNReal.ofReal (green S.carrier z w) ∂A
        ≤ (T + ENNReal.ofReal C * B).toNNReal := by
    intro M B hM z hz
    rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2
      ⟨hT, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top⟩)]
    exact (key z hz M).trans (add_le_add_right (mul_le_mul_right hM _) _)
  constructor
  · intro K hKS hK
    obtain ⟨p, hp⟩ := S.isConnected_carrier.nonempty
    obtain ⟨R, -, hKR⟩ := exists_subset_hypDisc S hH hK hKS hp
    obtain ⟨B, hB⟩ := hdisc R
    exact ⟨_, hfin K B ((measure_mono hKR).trans (hB p hp))⟩
  · intro a
    obtain ⟨B, hB⟩ := hdisc a
    exact ⟨_, fun z hz ↦ hfin _ B (hB z hz) z hz⟩

end Green

end FRS
