/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.LowerTools

/-!
# The points of a separated set in an end (blueprint M14, B4)

The sub-mean value inequality over a small Euclidean disc of a collar, and the resulting bound of
the sum of the values of the Green function at separated points of a shell.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex TauCeti
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS.Density

open Disc

/-! ### The Euclidean discs -/

/-- The ratio of the radius of the Euclidean disc to `1 - |λ|²`, for the radius `δ` of the disc. -/
noncomputable def discRatio (δ : ℝ) : ℝ := Real.tanh (δ / 2) / (1 + Real.tanh (δ / 2))

/-- The ratio is positive, at most `1 / 2`, and recovers `tanh (δ / 2)`. -/
theorem discRatio_props {δ : ℝ} (hδ : 0 < δ) : 0 < discRatio δ ∧ discRatio δ ≤ 1 / 2 ∧
    discRatio δ / (1 - discRatio δ) = Real.tanh (δ / 2) := by
  set t := Real.tanh (δ / 2) with ht
  have ht0 : 0 < t := by
    rw [ht, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
  have ht1 : t < 1 := Real.tanh_lt_one _
  have hc : discRatio δ = t / (1 + t) := rfl
  have h1 : 1 + t ≠ 0 := by linarith
  refine ⟨hc ▸ div_pos ht0 (by linarith), ?_, ?_⟩
  · rw [hc, div_le_iff₀ (by linarith)]
    linarith
  have h2 : 1 - t / (1 + t) = 1 / (1 + t) := by
    field_simp
    ring
  rw [hc, h2]
  field_simp

/-- A Euclidean disc of radius `c (1 - |λ|²)` near the boundary lies in the disc of radius `δ`
around `λ` and stays outside the circle of radius `s₀`. -/
theorem ball_discRatio_props {δ s₀ s' : ℝ} (hδ : 0 < δ) (hs' : 0 ≤ s')
    (hq : s₀ < s' ^ 2 + s' - 1) {l ζ : ℂ} (hl : ‖l‖ < 1) (hls : s' < ‖l‖)
    (hζ : ζ ∈ ball l (discRatio δ * (1 - ‖l‖ ^ 2))) : (s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1) ∧ dd l ζ < δ := by
  obtain ⟨hc0, hc2, hct⟩ := discRatio_props hδ
  set c := discRatio δ
  set q := 1 - ‖l‖ ^ 2 with hqdef
  have hq0 : 0 < q := by rw [hqdef]; nlinarith [norm_nonneg l]
  have hd : ‖ζ - l‖ < c * q := mem_ball_iff_norm.1 hζ
  have hcq : c * q ≤ q / 2 := (mul_le_mul_of_nonneg_right hc2 hq0.le).trans_eq (by ring)
  have hζ0 : s₀ < ‖ζ‖ := by
    have h3 := norm_sub_norm_le l ζ
    rw [norm_sub_rev] at h3
    have h4 : s' ^ 2 ≤ ‖l‖ ^ 2 := pow_le_pow_left₀ hs' hls.le 2
    linarith
  have hζ1 : ‖ζ‖ < 1 := by
    have h3 := norm_sub_norm_le ζ l
    have h4 : 0 < (1 - ‖l‖) ^ 2 := pow_pos (by linarith) 2
    have : 1 - (‖l‖ + q / 2) = (1 - ‖l‖) ^ 2 / 2 := by rw [hqdef]; ring
    linarith
  refine ⟨⟨hζ0, hζ1⟩, (dd_lt_iff hl hζ1 δ).2 ?_⟩
  have hw : q - ‖ζ - l‖ ≤ ‖1 - conj l * ζ‖ := by
    have h3 : 1 - conj l * ζ = (q : ℂ) - conj l * (ζ - l) := by
      rw [hqdef]
      push_cast
      rw [← Complex.conj_mul']
      ring
    have h4 := norm_sub_norm_le (q : ℂ) (conj l * (ζ - l))
    rw [← h3, Complex.norm_real, Real.norm_of_nonneg hq0.le, norm_mul, Complex.norm_conj] at h4
    have h5 := mul_le_of_le_one_left (norm_nonneg (ζ - l)) hl.le
    linarith
  have h1c : 0 < 1 - c := by linarith
  have hw0 : 0 < ‖1 - conj l * ζ‖ := norm_pos_iff.2 (one_sub_conj_mul_ne_zero hl hζ1)
  rw [pseudoHyperbolicExpr_def, norm_div, div_lt_iff₀ hw0, ← hct, div_mul_eq_mul_div,
    lt_div_iff₀ h1c]
  have h6 : (1 - c) * q ≤ ‖1 - conj l * ζ‖ := by linarith
  have h7 := mul_lt_mul_of_pos_right hd h1c
  have h8 := mul_le_mul_of_nonneg_left h6 hc0.le
  linarith

/-- A nonnegative function which is at least `q` in the average over a circle has integral at
least `2πq` over the angles. -/
private theorem ofReal_two_pi_mul_le_of_le_circleAverage {Q : ℂ → ℝ} (hQ0 : ∀ ζ, 0 ≤ Q ζ) {l : ℂ}
    {x q : ℝ} (h : q ≤ Real.circleAverage Q l x) :
    ENNReal.ofReal (2 * Real.pi * q) ≤
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (Q (circleMap l x θ)) := by
  rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ Real.two_pi_pos, mul_comm,
    intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  by_cases hi : IntegrableOn (fun θ ↦ Q (circleMap l x θ)) (Ioc 0 (2 * Real.pi))
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ hQ0 _)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- If the integrals over all the circles of radius smaller than `ρ` are at least `2πq`, then the
integral over the disc is at least `πρ²q`. -/
private theorem ofReal_pi_mul_sq_le_setLIntegral_ball {Q : ℂ → ℝ}
    (hQm : Measurable fun ζ ↦ ENNReal.ofReal (Q ζ)) {l : ℂ} {ρ q : ℝ} (hρ0 : 0 < ρ)
    (hcirc : ∀ x ∈ Ioo 0 ρ, ENNReal.ofReal (2 * Real.pi * q) ≤
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (Q (circleMap l x θ))) :
    ENNReal.ofReal (Real.pi * ρ ^ 2 * q) ≤ ∫⁻ ζ in ball l ρ, ENNReal.ofReal (Q ζ) := by
  have hint : ∫⁻ x in Ioo 0 ρ, ENNReal.ofReal x = ENNReal.ofReal (ρ ^ 2 / 2) := by
    have hI : IntegrableOn (fun x : ℝ ↦ x) (Ioc 0 ρ) := continuous_id.integrableOn_Ioc
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hI
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hx.1.le),
      ← intervalIntegral.integral_of_le hρ0.le]
    simp
  rw [AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap l ρ hQm]
  have h : ENNReal.ofReal (Real.pi * ρ ^ 2 * q)
      = ∫⁻ x in Ioo 0 ρ, ENNReal.ofReal x * ENNReal.ofReal (2 * Real.pi * q) := by
    rw [lintegral_mul_const _ ENNReal.measurable_ofReal, hint,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [h]
  exact setLIntegral_mono' measurableSet_Ioo fun x hx ↦ mul_le_mul_right (hcirc x hx) _

/-- On the disc of Euclidean radius `c (1 - |l|²)` around `l`, the Lebesgue integral is bounded by
a multiple of the integral for the hyperbolic area. -/
private theorem setLIntegral_ball_le_areaDisc {l : ℂ} (hl : ‖l‖ < 1) {c : ℝ} (hc : 0 ≤ c)
    (hb1 : ball l (c * (1 - ‖l‖ ^ 2)) ⊆ ball 0 1) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ζ in ball l (c * (1 - ‖l‖ ^ 2)), f ζ ≤
      ENNReal.ofReal ((1 + 2 * c) ^ 2 * (1 - ‖l‖ ^ 2) ^ 2 / 4) *
        ∫⁻ ζ in ball l (c * (1 - ‖l‖ ^ 2)), f ζ ∂areaDisc := by
  have hl1 : 0 < 1 - ‖l‖ ^ 2 := by nlinarith [norm_nonneg l]
  set ρ := c * (1 - ‖l‖ ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hc hl1.le
  set k := (1 + 2 * c) ^ 2 * (1 - ‖l‖ ^ 2) ^ 2 / 4 with hk
  have hk0 : 0 < k := by positivity
  rw [setLIntegral_areaDisc measurableSet_ball hb1 hf, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_
  have hζ1 := mem_ball_zero_iff.1 (hb1 hζ)
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have h2 : 1 - ‖ζ‖ ^ 2 ≤ (1 + 2 * c) * (1 - ‖l‖ ^ 2) := by
    have h3 : ‖l‖ - ‖ζ‖ ≤ ρ := by
      have := norm_sub_norm_le l ζ
      rw [← dist_eq_norm, dist_comm] at this
      exact this.trans (mem_ball.1 hζ).le
    have h4 : ‖l‖ ^ 2 - ‖ζ‖ ^ 2 ≤ 2 * ρ := by
      rcases le_total ‖l‖ ‖ζ‖ with h | _
      · have := pow_le_pow_left₀ (norm_nonneg l) h 2
        linarith
      · have h5 : (‖l‖ - ‖ζ‖) * (‖l‖ + ‖ζ‖) ≤ ρ * 2 :=
          mul_le_mul h3 (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hρ0
        linarith
    rw [hρ] at h4
    linarith
  have h6 : 1 ≤ k * dens ζ := by
    have h7 := pow_le_pow_left₀ h1.le h2 2
    have e : k * dens ζ = ((1 + 2 * c) * (1 - ‖l‖ ^ 2)) ^ 2 / (1 - ‖ζ‖ ^ 2) ^ 2 := by
      rw [hk, dens, inv_pow]
      ring
    rw [e, one_le_div (pow_pos h1 2)]
    exact h7
  rw [← mul_assoc, ← ENNReal.ofReal_mul hk0.le]
  exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 h6)

/-! ### The estimates on the surface -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
/-- The part of a funnel over a measurable set of the collar is measurable. -/
theorem measurableSet_funnel_preimage (i : Fin S.numEnds) {t : ℝ} {U : Set ℂ}
    (hU : MeasurableSet U) : MeasurableSet (S.funnel i t ∩ S.collar i ⁻¹' U) := by
  have h : S.funnel i t ∩ S.collar i ⁻¹' U
      = S.funnel i t ∩ ((S.collar i).source ∩ S.collar i ⁻¹' U) := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, h.1.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  rw [h]
  exact (FiniteSurface.isOpen_funnel t).measurableSet.inter
    (measurableSet_source_inter_preimage (S.collar i) hU)

include hH

omit [MeasurableSpace X] [BorelSpace X] in
/-- The sub-mean value inequality of the Green function over a Euclidean disc of a collar, for the
area of the disc. -/
theorem green_le_setLIntegral_disc {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X}
    (hz : z ∈ V) (i : Fin S.numEnds) {l : ℂ} (hl : ‖l‖ < 1) {c : ℝ} (hc : 0 < c)
    (hsub : ball l (c * (1 - ‖l‖ ^ 2)) ⊆ {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (hne : ∀ ζ ∈ ball l (c * (1 - ‖l‖ ^ 2)), (S.collar i).symm ζ ≠ z) :
    ENNReal.ofReal (green V z ((S.collar i).symm l)) ≤
      ENNReal.ofReal ((1 + 2 * c) ^ 2 / (4 * Real.pi * c ^ 2)) *
        ∫⁻ ζ in ball l (c * (1 - ‖l‖ ^ 2)),
          ENNReal.ofReal (green V z ((S.collar i).symm ζ)) ∂areaDisc := by
  have hl1 : 0 < 1 - ‖l‖ ^ 2 := by nlinarith [norm_nonneg l]
  set ρ := c * (1 - ‖l‖ ^ 2) with hρ
  have hρ0 : 0 < ρ := mul_pos hc hl1
  set Q := gcol S V z i
  have hQm : Measurable fun ζ ↦ ENNReal.ofReal (Q ζ) :=
    (measurable_gcol S hH hV hVS hz i).ennreal_ofReal
  have hQ0 : ∀ ζ, 0 ≤ Q ζ := gcol_nonneg S hH hV hVS hz i
  have hQg : ∀ ζ ∈ ball l ρ, Q ζ = green V z ((S.collar i).symm ζ) := fun ζ hζ ↦
    indicator_of_mem (show ζ ∈ ann S i from hsub hζ) _
  have hQl := hQg l (mem_ball_self hρ0)
  rw [← hQl]
  -- the sub-mean value inequality on the circles
  have hcirc : ∀ x ∈ Ioo 0 ρ, ENNReal.ofReal (2 * Real.pi * Q l) ≤
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (Q (circleMap l x θ)) := by
    intro x hx
    have hcb : closedBall l x ⊆ ball l ρ := closedBall_subset_ball hx.2
    have h := (green_harmonic_submean S hH hV hVS hz i).2 l x hx.1 (hcb.trans hsub)
      fun ζ hζ ↦ hne ζ (hcb hζ)
    have hav : Real.circleAverage (green V z ∘ (S.collar i).symm) l x
        = Real.circleAverage Q l x := by
      refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
      rw [abs_of_pos hx.1] at hζ
      exact (hQg ζ (hcb (sphere_subset_closedBall hζ))).symm
    rw [hav, ← hQl] at h
    exact ofReal_two_pi_mul_le_of_le_circleAverage hQ0 h
  -- polar coordinates and the area of the disc
  set k := (1 + 2 * c) ^ 2 * (1 - ‖l‖ ^ 2) ^ 2 / 4 with hk
  have hb1 : ball l ρ ⊆ ball 0 1 := fun ζ hζ ↦ mem_ball_zero_iff.2 (hsub hζ).2
  have h := (ofReal_pi_mul_sq_le_setLIntegral_ball hQm hρ0 hcirc).trans
    (setLIntegral_ball_le_areaDisc hl hc.le hb1 hQm)
  have htarget : ∫⁻ ζ in ball l ρ, ENNReal.ofReal (Q ζ) ∂areaDisc
      = ∫⁻ ζ in ball l ρ, ENNReal.ofReal (green V z ((S.collar i).symm ζ)) ∂areaDisc :=
    setLIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ by rw [hQg ζ hζ]
  rw [← htarget]
  have hp : 0 < Real.pi * ρ ^ 2 := mul_pos Real.pi_pos (pow_pos hρ0 2)
  have e : (1 + 2 * c) ^ 2 / (4 * Real.pi * c ^ 2) = (Real.pi * ρ ^ 2)⁻¹ * k := by
    rw [hk, hρ]
    have := Real.pi_pos.ne'
    have := hl1.ne'
    have := hc.ne'
    field_simp
  have e' : ENNReal.ofReal (Q l)
      = ENNReal.ofReal (Real.pi * ρ ^ 2)⁻¹ * ENNReal.ofReal (Real.pi * ρ ^ 2 * Q l) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel_left₀ hp.ne']
  rw [e', e, ENNReal.ofReal_mul (inv_nonneg.2 hp.le)]
  exact (mul_le_mul_right h _).trans_eq (mul_assoc _ _ _).symm

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The disc around a point of the shell lies in the funnel, at small distance from the point, in a
slightly wider shell and away from the pole. -/
private theorem shell_disc_props {z : X} (hz : z ∈ S.carrier) {r : ℝ} {i : Fin S.numEnds}
    {s₀ s' sN a' δ : ℝ} (h₀ : S.inner i < s₀) (hs0' : s₀ < s') (hs'q : s₀ < s' ^ 2 + s' - 1)
    (hsN : sN < s₀)
    (h4 : ∀ i, ∀ p ∈ S.funnel i sN, ∀ q ∈ S.funnel i sN,
      (dS S p q ≤ 1 ∨ dd (S.collar i p) (S.collar i q) ≤ 1) →
        dd (S.collar i p) (S.collar i q) ≤ (1 + 1) * dS S p q ∧
        dS S p q ≤ (1 + 1) * dd (S.collar i p) (S.collar i q))
    (ha2 : 2 ≤ a') (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) {l : X} (hlf : l ∈ S.funnel i s')
    (hlS : l ∈ S.carrier) (hla : a' ≤ dS S z l) (hshell : r - a' ≤ dS S z l) {ζ : ℂ}
    (hζ : ζ ∈ ball (S.collar i l) (discRatio δ * (1 - ‖S.collar i l‖ ^ 2))) :
    (s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1) ∧ dd (S.collar i l) ζ < δ ∧ (S.collar i).symm ζ ∈ S.funnel i s₀ ∧
      r - (a' + 1) ≤ dS S z ((S.collar i).symm ζ) ∧ (S.collar i).symm ζ ≠ z := by
  have hs00 : 0 < s₀ := (S.inner_mem i).1.trans h₀
  set lam : X → ℂ := fun x ↦ S.collar i x
  have hlam1 : ‖lam l‖ < 1 := hlf.2.2
  obtain ⟨⟨hζ0, hζ1⟩, hdd⟩ := ball_discRatio_props hδ0 (hs00.trans hs0').le hs'q hlam1
    hlf.2.1 hζ
  obtain ⟨hw1, hw2⟩ := collar_symm_mem S i (h₀.trans hζ0) hζ1.le
  set w := (S.collar i).symm ζ
  have hwf : w ∈ S.funnel i s₀ := ⟨hw1, by rwa [hw2], by rwa [hw2]⟩
  have hlfN : l ∈ S.funnel i sN := ⟨hlf.1, hsN.trans (hs0'.trans hlf.2.1), hlam1⟩
  have hwfN : w ∈ S.funnel i sN := ⟨hw1, hsN.trans hwf.2.1, hwf.2.2⟩
  have hdS := (h4 i l hlfN w hwfN
    (Or.inr (by rw [hw2]; change dd (lam l) ζ ≤ 1; linarith))).2
  rw [hw2] at hdS
  change dS S l w ≤ (1 + 1) * dd (lam l) ζ at hdS
  have hwS := FiniteSurface.funnel_subset_carrier s₀ hwf
  have hmet := dS_metric S hH
  have htri := hmet.2.2.2 z hz w hwS l hlS
  rw [hmet.2.1 w l] at htri
  have hfar : dS S z l - 1 / 2 ≤ dS S z w := by linarith
  refine ⟨⟨hζ0, hζ1⟩, hdd, hwf, by linarith, fun h ↦ ?_⟩
  rw [h, hmet.1] at hfar
  linarith

omit [PreconnectedSpace X] in
/-- The integral of the Green function of `D(z, r)` over a part of a funnel whose points are at
distance at least `b` from `z` is at most its integral over the shell beyond `b`. -/
private theorem setLIntegral_funnel_preimage_le_shell {A : Measure X} {z : X} {r b s₀ : ℝ}
    {i : Fin S.numEnds} {U : Set ℂ} (hUm : MeasurableSet U)
    (hU : ∀ ζ ∈ U, b ≤ dS S z ((S.collar i).symm ζ)) :
    ∫⁻ x in S.funnel i s₀ ∩ S.collar i ⁻¹' U,
        ENNReal.ofReal (green (hypDisc S.carrier z r) z x) ∂A ≤
      ∫⁻ x in {w ∈ hypDisc S.carrier z r | ENNReal.ofReal b ≤ hypEDist S.carrier z w},
        ENNReal.ofReal (green (hypDisc S.carrier z r) z x) ∂A := by
  have hVo : IsOpen (hypDisc S.carrier z r) := isOpen_hypDisc S.isOpen_carrier hH z r
  set V := hypDisc S.carrier z r
  set Sh := {w ∈ V | ENNReal.ofReal b ≤ hypEDist S.carrier z w}
  have hShm : MeasurableSet Sh := by
    have h : Sh = V \ hypDisc S.carrier z b := by
      ext w
      refine ⟨fun h ↦ ⟨h.1, fun h' ↦ not_lt.2 h.2 h'.2⟩, fun h ↦ ⟨h.1, ?_⟩⟩
      exact not_lt.1 fun h' ↦ h.2 ⟨h.1.1, h'⟩
    rw [h]
    exact hVo.measurableSet.diff (isOpen_hypDisc S.isOpen_carrier hH z _).measurableSet
  rw [← lintegral_indicator hShm]
  refine (setLIntegral_mono' (measurableSet_funnel_preimage S i hUm) fun x hx ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  by_cases hxV : x ∈ V
  swap
  · rw [green_eq_zero hxV, ENNReal.ofReal_zero]
    exact zero_le
  have h3 := hU _ hx.2
  rw [(S.collar i).left_inv hx.1.1] at h3
  have hxS : x ∈ Sh := ⟨hxV, (ENNReal.ofReal_le_ofReal h3).trans ENNReal.ofReal_toReal_le⟩
  rw [indicator_of_mem hxS]

include hS

/-- The sum of the values of the Green function of `D(z, r)` at separated points of the shell which
lie in one end is bounded by its integral over a slightly wider shell. -/
theorem sum_green_le_shell {A : Measure X} {z : X} (hz : z ∈ S.carrier) {r : ℝ} (hr : 0 < r)
    (i : Fin S.numEnds) {s₀ s' sN a a' δ : ℝ} {B : ℝ≥0} (h₀ : S.inner i < s₀) (hs0' : s₀ < s')
    (hs'q : s₀ < s' ^ 2 + s' - 1) (hsN : sN < s₀)
    (h4 : ∀ i, ∀ p ∈ S.funnel i sN, ∀ q ∈ S.funnel i sN,
      (dS S p q ≤ 1 ∨ dd (S.collar i p) (S.collar i q) ≤ 1) →
        dd (S.collar i p) (S.collar i q) ≤ (1 + 1) * dS S p q ∧
        dS S p q ≤ (1 + 1) * dd (S.collar i p) (S.collar i q))
    (ha2 : 2 ≤ a') (haa : a ≤ a') (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hB0 : 0 < B)
    (hlo : B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A) {F : Finset X}
    (hF : ∀ x ∈ F, x ∈ S.funnel i s' ∧ a' ≤ dS S z x ∧ x ∈ hypDisc S.carrier z r ∧
      r - a ≤ dS S z x)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * δ ≤ dd (S.collar i x) (S.collar i y)) :
    ∑ x ∈ F, ENNReal.ofReal (green (hypDisc S.carrier z r) z x) ≤
      ENNReal.ofReal ((1 + 2 * discRatio δ) ^ 2 / (4 * Real.pi * discRatio δ ^ 2) * B) *
        ∫⁻ x in {w ∈ hypDisc S.carrier z r |
          ENNReal.ofReal (r - (a' + 1)) ≤ hypEDist S.carrier z w},
          ENNReal.ofReal (green (hypDisc S.carrier z r) z x) ∂A := by
  obtain ⟨hVo, hVS, -, hzV⟩ := disc_props S hS hH hz hr
  set V := hypDisc S.carrier z r
  set Sh := {w ∈ V | ENNReal.ofReal (r - (a' + 1)) ≤ hypEDist S.carrier z w}
  have hs00 : 0 < s₀ := (S.inner_mem i).1.trans h₀
  have hc0 := (discRatio_props hδ0).1
  set c := discRatio δ
  set K := (1 + 2 * c) ^ 2 / (4 * Real.pi * c ^ 2)
  have hK0 : 0 ≤ K := by
    have := Real.pi_pos
    positivity
  set lam : X → ℂ := fun x ↦ S.collar i x
  set D : X → Set ℂ := fun x ↦ ball (lam x) (c * (1 - ‖lam x‖ ^ 2))
  -- the geometry of one disc
  have hball : ∀ l ∈ F, ∀ ζ ∈ D l, (s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1) ∧ dd (lam l) ζ < δ ∧
      (S.collar i).symm ζ ∈ S.funnel i s₀ ∧
      r - (a' + 1) ≤ dS S z ((S.collar i).symm ζ) ∧ (S.collar i).symm ζ ≠ z := by
    intro l hl ζ hζ
    obtain ⟨hlf, hla, hlV, hshell⟩ := hF l hl
    exact shell_disc_props S hH hz h₀ hs0' hs'q hsN h4 ha2 hδ0 hδ4 hlf hlV.1 hla
      (by linarith) hζ
  have hDa : ∀ l ∈ F, D l ⊆ ann S i := fun l hl ζ hζ ↦
    ⟨h₀.trans (hball l hl ζ hζ).1.1, (hball l hl ζ hζ).1.2⟩
  have hmv : ∀ l ∈ F, ENNReal.ofReal (green V z l) ≤ ENNReal.ofReal K *
      ∫⁻ ζ in D l, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc := by
    intro l hl
    have hlf := (hF l hl).1
    have h := green_le_setLIntegral_disc S hH hVo hVS hzV i (l := lam l) (c := c) hlf.2.2 hc0
      (hDa l hl) fun ζ hζ ↦ (hball l hl ζ hζ).2.2.2.2
    have hback : (S.collar i).symm (lam l) = l := (S.collar i).left_inv hlf.1
    rw [hback] at h
    refine h.trans_eq (congrArg _ (setLIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_))
    have e : gcol S V z i ζ = green V z ((S.collar i).symm ζ) :=
      indicator_of_mem (hDa l hl hζ) _
    rw [e]
  have hdisj : (F : Set X).PairwiseDisjoint D := by
    intro l hl l₂ hl₂ hll
    refine disjoint_left.2 fun ζ hζ hζ₂ ↦ ?_
    have h3 := hball l hl ζ hζ
    have h5 := (hball l₂ hl₂ ζ hζ₂).2.1
    have h6 := hsep l hl l₂ hl₂ hll
    have h7 := dD_triangle (a := lam l) (b := ζ) (c := lam l₂) (hF l hl).1.2.2 h3.1.2
      (hF l₂ hl₂).1.2.2
    rw [dd_symm ζ (lam l₂)] at h7
    change 2 * δ ≤ dd (lam l) (lam l₂) at h6
    linarith [h3.2.1]
  have hgm := measurable_gcol S hH hVo hVS hzV i
  set U := ⋃ l ∈ F, D l
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun l _ ↦ measurableSet_ball
  have hUs : U ⊆ {ζ | s₀ < ‖ζ‖} := iUnion₂_subset fun l hl ζ hζ ↦ (hball l hl ζ hζ).1.1
  have hint : ∫⁻ x in S.funnel i s₀ ∩ S.collar i ⁻¹' U, ENNReal.ofReal (green V z x) ∂A
      ≤ ∫⁻ x in Sh, ENNReal.ofReal (green V z x) ∂A := by
    refine setLIntegral_funnel_preimage_le_shell S hH hUm fun ζ hζ ↦ ?_
    obtain ⟨l, hl, hζD⟩ := mem_iUnion₂.1 hζ
    exact (hball l hl ζ hζD).2.2.2.1
  have hsum : ∑ l ∈ F, ∫⁻ ζ in D l, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc
      = ∫⁻ ζ in U, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc :=
    (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball) _).symm
  have htr := setLIntegral_gcol_le S i hgm h₀ hB0 hlo hUm hUs
  refine (Finset.sum_le_sum hmv).trans ?_
  rw [← Finset.mul_sum, hsum, ENNReal.ofReal_mul hK0, mul_assoc, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right (htr.trans (mul_le_mul_right hint _)) _

end FRS.Density
