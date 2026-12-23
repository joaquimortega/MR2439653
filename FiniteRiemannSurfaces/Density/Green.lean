/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.Distance
public import FiniteRiemannSurfaces.Disc.Kernel
public import FiniteRiemannSurfaces.Density.LowerTools
public import FiniteRiemannSurfaces.Density.ShellTools
public import FiniteRiemannSurfaces.Density.BadTools

/-!
# Two estimates for the Green function of a hyperbolic disc (blueprint M14, part B)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS.Density

open Disc TauCeti

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

include hS hH

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- The bound of `mass_lower` in one collar when the centre lies in the core: the Green function
is bounded below on a circle of the collar, and the collar of radius `r / 4` is long. -/
private theorem mass_core_le {s₀ s₄ s₅ CA D κ r : ℝ}
    {i₀ : Fin S.numEnds} (h₀ : ∀ i, S.inner i < s₀) (h₀₄ : s₀ < s₄) (h₅ : s₄ < s₅) (h₅1 : s₅ < 1)
    (hup : ∀ i, ∀ p ∈ S.funnel i s₀, ∀ q ∈ S.funnel i s₀,
      dS S p q ≤ (1 + 1 / 8) * dd (S.collar i p) (S.collar i q) + CA) (hCA0 : 0 ≤ CA)
    (hD : ∀ x ∈ S.core s₄ ∪ collarBand S i₀ s₅ s₅, ∀ y ∈ S.core s₄ ∪ collarBand S i₀ s₅ s₅,
      dS S x y ≤ D) (hD0 : 0 ≤ D) (hκ : 0 ≤ κ)
    (hG : ∀ x ∈ S.core s₄ ∪ collarBand S i₀ s₅ s₅, ∀ y ∈ S.core s₄ ∪ collarBand S i₀ s₅ s₅,
      x ≠ y → κ ≤ P S r x y)
    (hr : 0 < r) (hr4 : 3 * D + 3 * CA + 6 * Real.artanh s₅ < r) (h5ϱ : s₅ < Real.tanh (r / 4))
    {z : X} (hz : z ∈ S.carrier) (hzc : z ∈ S.core s₄) (hVo : IsOpen (hypDisc S.carrier z r))
    (hVS : hypDisc S.carrier z r ⊆ S.carrier) (hzV : z ∈ hypDisc S.carrier z r) :
    ENNReal.ofReal (κ / -Real.log s₅ * (2 * Real.pi * s₅) / 2 * r -
        κ / -Real.log s₅ * (2 * Real.pi * s₅) * (Real.log 2 + 1 - Real.log (1 - s₅))) ≤
      ∫⁻ ζ in {ζ : ℂ | s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1},
        ENNReal.ofReal (gcol S (hypDisc S.carrier z r) z i₀ ζ) ∂areaDisc := by
  have hs50 : 0 < s₅ := (S.inner_mem i₀).1.trans ((h₀ i₀).trans (h₀₄.trans h₅))
  have : 0 ≤ Real.artanh s₅ := Real.artanh_nonneg hs50.le
  set m := -Real.log s₅ with hm
  have hm0 : 0 < m := neg_pos.2 (Real.log_neg hs50 h₅1)
  set k := κ / m * (2 * Real.pi * s₅) with hk
  have hk0 : 0 ≤ k := mul_nonneg (div_nonneg hκ hm0.le) (mul_pos Real.two_pi_pos hs50).le
  set ϱ := Real.tanh (r / 4) with hϱdef
  have hϱ1 : ϱ < 1 := Real.tanh_lt_one _
  have hzf : z ∉ S.funnel i₀ s₄ := fun h ↦ hzc.2 (mem_iUnion.2 ⟨i₀, h⟩)
  have h05 : s₀ < s₅ := h₀₄.trans h₅
  have hn : ‖(s₅ : ℂ)‖ = s₅ := by rw [Complex.norm_real, Real.norm_of_nonneg hs50.le]
  obtain ⟨hu1, hu2⟩ := collar_symm_mem S i₀ (ζ := s₅)
    (by rw [hn]; exact (h₀ i₀).trans h05) (hn.le.trans h₅1.le)
  set u := (S.collar i₀).symm s₅
  have huK : u ∈ collarBand S i₀ s₅ s₅ := ⟨hu1, by rw [hu2, hn], by rw [hu2, hn]⟩
  have hu0 : u ∈ S.funnel i₀ s₀ := ⟨hu1, by rw [hu2, hn]; exact h05, by rwa [hu2, hn]⟩
  have huS := FiniteSurface.funnel_subset_carrier s₀ hu0
  have hsub : ∀ ζ : ℂ, s₅ ≤ ‖ζ‖ → ‖ζ‖ ≤ ϱ →
      (S.collar i₀).symm ζ ∈ hypDisc S.carrier z r := by
    intro ζ hζ1 hζ2
    have hζ : ‖ζ‖ < 1 := hζ2.trans_lt hϱ1
    obtain ⟨hq1, hq2⟩ := collar_symm_mem S i₀ ((h₀ i₀).trans (h05.trans_le hζ1)) hζ.le
    set q := (S.collar i₀).symm ζ
    have hq0 : q ∈ S.funnel i₀ s₀ :=
      ⟨hq1, by rw [hq2]; exact h05.trans_le hζ1, by rwa [hq2]⟩
    have hqS := FiniteSurface.funnel_subset_carrier s₀ hq0
    refine mem_hypDisc_of_dS_lt S hH hz hqS ?_
    have h1 := (dS_metric S hH).2.2.2 z hz u huS q hqS
    have h2 := hD z (Or.inl hzc) u (Or.inr huK)
    have h3 := hup i₀ u hu0 q hq0
    rw [hu2, hq2] at h3
    have h4 := dD_triangle (a := (s₅ : ℂ)) (b := 0) (c := ζ) (hn.le.trans_lt h₅1) (by simp) hζ
    rw [dd_symm (s₅ : ℂ) 0, dD_zero_left, hn] at h4
    have h6 : dd 0 ζ ≤ r / 2 := by
      have h7 : Real.artanh ‖ζ‖ ≤ Real.artanh ϱ :=
        Real.artanh_le_artanh (by linarith [norm_nonneg ζ]) hϱ1 hζ2
      rw [hϱdef, Real.artanh_tanh] at h7
      rw [dD_zero_left]
      linarith
    linarith
  have hinner : ∀ ζ : ℂ, ‖ζ‖ = s₅ →
      κ ≤ green (hypDisc S.carrier z r) z ((S.collar i₀).symm ζ) := by
    intro ζ hζ
    obtain ⟨hq1, hq2⟩ := collar_symm_mem S i₀ (by rw [hζ]; exact (h₀ i₀).trans h05)
      (hζ.le.trans h₅1.le)
    have hwK : (S.collar i₀).symm ζ ∈ collarBand S i₀ s₅ s₅ :=
      ⟨hq1, by rw [hq2, hζ], by rw [hq2, hζ]⟩
    refine hG z (Or.inl hzc) _ (Or.inr hwK) fun h ↦ hzf ?_
    rw [h]
    exact ⟨hq1, by rw [hq2, hζ]; exact h₅, by rwa [hq2, hζ]⟩
  have h := mass_case_core S hH h₀ h05 h₅ h5ϱ hϱ1 hκ hVo hVS hzV hzf hsub hinner
  refine (ENNReal.ofReal_le_ofReal ?_).trans h
  have h1 : Real.log (1 - ϱ) ≤ Real.log 2 - r / 2 := by
    have h2 := Real.log_le_log (by linarith) (one_sub_tanh_le (r / 4))
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith
  have h3 : k * (Real.log (1 - s₅) + r / 2 - Real.log 2 - 1) ≤
      k * (Real.log (1 - s₅) - Real.log (1 - ϱ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hk0
  have h4 : κ / -Real.log s₅ *
      (2 * Real.pi * s₅ * (Real.log (1 - s₅) - Real.log (1 - ϱ) - 1))
        = k * (Real.log (1 - s₅) - Real.log (1 - ϱ) - 1) := by
    rw [hk, hm]; ring
  rw [h4]
  refine le_trans (le_of_eq ?_) h3
  ring

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- The bound of `mass_lower` in one collar when the centre lies in a funnel: either the whole
circle of radius `s₃` is far from the centre, or the centre is close to it. -/
private theorem mass_funnel_le {s₀ s₃ s₄ CA r : ℝ} {i : Fin S.numEnds} (h₀ : ∀ i, S.inner i < s₀)
    (h₃ : s₀ < s₃) (h₄ : s₃ < s₄) (h₄1 : s₄ < 1) (hlog : Real.log s₄ = Real.log s₃ / 8)
    (hup : ∀ i, ∀ p ∈ S.funnel i s₀, ∀ q ∈ S.funnel i s₀,
      dS S p q ≤ (1 + 1 / 8) * dd (S.collar i p) (S.collar i q) + CA) (hCA0 : 0 ≤ CA)
    (hr : 0 < r) (hr2 : 2 * CA < r) (hr3 : 4 * CA + 8 * Real.artanh s₃ < r)
    (hϱ3 : s₃ < Real.tanh (r / 4)) (hϱ : Real.exp (Real.log s₃ / 2) ≤ Real.tanh (r / 4))
    {z : X} (hi : z ∈ S.funnel i s₄) (hVo : IsOpen (hypDisc S.carrier z r))
    (hVc : closure (hypDisc S.carrier z r) ⊆ S.carrier) (hzV : z ∈ hypDisc S.carrier z r) :
    ENNReal.ofReal (min (2 * Real.pi * (r / 8 - 2 * Real.log 2 - 2))
        (2 * Real.pi * (r / 4 - 2 * Real.artanh s₃ - 2 * Real.log 2 - 2))) ≤
      ∫⁻ ζ in {ζ : ℂ | s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1},
        ENNReal.ofReal (gcol S (hypDisc S.carrier z r) z i ζ) ∂areaDisc := by
  have hi0 : z ∈ S.funnel i s₀ := ⟨hi.1, (h₃.trans h₄).trans hi.2.1, hi.2.2⟩
  by_cases hfar : ∀ ζ : ℂ, ‖ζ‖ ≤ s₃ → r / 8 ≤ dd (S.collar i z) ζ
  · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
      (mass_case_deep S hH h₀ h₃ hup hr hr2 hi0 hVo hVc hzV hfar)
  · push Not at hfar
    have hϱl : Real.log s₃ / 2 ≤ Real.log (Real.tanh (r / 4)) := by
      have h2 := Real.log_le_log (Real.exp_pos _) hϱ
      rwa [Real.log_exp] at h2
    exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
      (mass_case_shallow S hH h₀ h₃ h₄ h₄1 hlog hup hCA0 hr3 hϱ3 hϱl hi hVo hVc hzV hfar)

/-- A bound in one collar which holds for all large radii gives the bound of `mass_lower`. -/
private theorem mass_lower_of_collar {A : Measure X} (hA : IsHypArea S.carrier A) {s₀ c C R : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (hs₀1 : s₀ < 1) (hc0 : 0 < c)
    (main : ∀ r, R ≤ r → 0 < r → ∀ z ∈ S.carrier, ∃ i, ENNReal.ofReal (c * r - C) ≤
      ∫⁻ ζ in {ζ : ℂ | s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1},
        ENNReal.ofReal (gcol S (hypDisc S.carrier z r) z i ζ) ∂areaDisc) :
    ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ S.carrier, ∀ r > 0, ENNReal.ofReal (c * r - C) ≤
      ∫⁻ w in hypDisc S.carrier z r, ENNReal.ofReal (green (hypDisc S.carrier z r) z w) ∂A := by
  obtain ⟨B, hB, hAB⟩ := exists_push_area_comparison S hS hH hA h₀ hs₀1
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hBr : (0 : ℝ) < B := hB0
  refine ⟨c / B, max (C / B) (c / B * max R 0), div_pos hc0 hBr, fun z hz r hr ↦ ?_⟩
  rcases lt_or_ge r R with h | h
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    refine sub_nonpos.2 (le_max_of_le_right ?_)
    exact mul_le_mul_of_nonneg_left (h.le.trans (le_max_left _ _)) (div_pos hc0 hBr).le
  obtain ⟨i, hi⟩ := main r h hr z hz
  obtain ⟨hVo, hVS, -, hzV⟩ := disc_props S hS hH hz hr
  have hF : MeasurableSet {ζ : ℂ | s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have h1 := setLIntegral_gcol_le S i (measurable_gcol S hH hVo hVS hzV i) (h₀ i) hB0
    (hAB i).1 hF fun ζ hζ ↦ hζ.1
  have h2 := hi.trans (h1.trans (mul_le_mul_right
    (setLIntegral_green_le_self hVo.measurableSet _ A) _))
  have h3 : ENNReal.ofReal (c / B * r - max (C / B) (c / B * max R 0))
      ≤ ENNReal.ofReal (c * r - C) / B := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos hBr]
    refine ENNReal.ofReal_le_ofReal ?_
    have := le_max_left (C / B) (c / B * max R 0)
    have e : (c * r - C) / B = c / B * r - C / B := by ring
    linarith
  exact h3.trans (ENNReal.div_le_of_le_mul' h2)

/-- **B1**. The integral of the Green function of the disc `D(z, r)` grows at least linearly in
`r`, uniformly in the centre. -/
theorem mass_lower {A : Measure X} (hA : IsHypArea S.carrier A) : ∃ c C : ℝ, 0 < c ∧
    ∀ z ∈ S.carrier, ∀ r > 0, ENNReal.ofReal (c * r - C) ≤
      ∫⁻ w in hypDisc S.carrier z r, ENNReal.ofReal (green (hypDisc S.carrier z r) z w) ∂A := by
  have hne : (Finset.univ : Finset (Fin S.numEnds)).Nonempty :=
    ⟨⟨0, S.numEnds_pos⟩, Finset.mem_univ _⟩
  obtain ⟨s₀, hs₀, hs₀1⟩ := exists_between
    ((Finset.sup'_lt_iff hne).2 fun i _ ↦ (S.inner_mem i).2 : Finset.univ.sup' hne S.inner < 1)
  have h₀ : ∀ i, S.inner i < s₀ := fun i ↦
    (Finset.le_sup' S.inner (Finset.mem_univ i)).trans_lt hs₀
  obtain ⟨s₃, h₃, h₃1⟩ := exists_between hs₀1
  set i₀ : Fin S.numEnds := ⟨0, S.numEnds_pos⟩
  have hs30 : 0 < s₃ := (S.inner_mem i₀).1.trans ((h₀ i₀).trans h₃)
  have hl : Real.log s₃ < 0 := Real.log_neg hs30 h₃1
  set s₄ := Real.exp (Real.log s₃ / 8) with hs₄
  have h₄ : s₃ < s₄ := (Real.log_lt_iff_lt_exp hs30).1 (by linarith)
  have h₄1 : s₄ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set s₅ := (s₄ + 1) / 2 with hs₅
  have h₅ : s₄ < s₅ := by rw [hs₅]; linarith
  have h₅1 : s₅ < 1 := by rw [hs₅]; linarith
  have hs50 : 0 < s₅ := hs30.trans (h₄.trans h₅)
  obtain ⟨C₀, hC₀⟩ := exists_dS_dd_comparison S hH h₀ hs₀1 (η := 1 / 8) (by norm_num) (by norm_num)
  set CA := max C₀ 0
  have hCA0 : 0 ≤ CA := le_max_right _ _
  have hup : ∀ i, ∀ p ∈ S.funnel i s₀, ∀ q ∈ S.funnel i s₀,
      dS S p q ≤ (1 + 1 / 8) * dd (S.collar i p) (S.collar i q) + CA := fun i p hp q hq ↦
    (hC₀ i p hp q hq).2.trans (by have := le_max_left C₀ 0; linarith)
  set K := S.core s₄ ∪ collarBand S i₀ s₅ s₅
  have hK : IsCompact K := (S.isCompact_core hS h₄1).union
    (isCompact_collarBand S i₀ ((h₀ i₀).trans (h₃.trans (h₄.trans h₅))) h₅1.le)
  have hKS : K ⊆ S.carrier :=
    union_subset (fun x hx ↦ hx.1) (collarBand_subset_carrier S i₀ s₅ h₅1)
  obtain ⟨κ, hκ, r₁, hG⟩ := exists_pos_le_P S hH hK hKS
  obtain ⟨D, hD0, hD⟩ := exists_dS_le S hH hK hKS
  set e₃ := Real.artanh s₃
  set e₅ := Real.artanh s₅
  have : 0 ≤ e₃ := Real.artanh_nonneg hs30.le
  have : 0 ≤ e₅ := Real.artanh_nonneg hs50.le
  set M := max (Real.exp (Real.log s₃ / 2)) s₅
  have hM1 : M < 1 := max_lt (Real.exp_lt_one_iff.2 (by linarith)) h₅1
  have hev : ∀ᶠ r : ℝ in atTop, r₁ ≤ r ∧ 2 * CA < r ∧ 4 * CA + 8 * e₃ < r ∧
      3 * D + 3 * CA + 6 * e₅ < r ∧ M < 1 - 2 * Real.exp (-(2 * (r / 4))) := by
    refine (eventually_ge_atTop _).and ((eventually_gt_atTop _).and
      ((eventually_gt_atTop _).and ((eventually_gt_atTop _).and ?_)))
    have h : Tendsto (fun r : ℝ ↦ 1 - 2 * Real.exp (-(2 * (r / 4)))) atTop (𝓝 (1 - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_id.atTop_div_const (by norm_num)).const_mul_atTop two_pos)))
    rw [mul_zero, sub_zero] at h
    exact h.eventually_const_lt hM1
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev
  set m := -Real.log s₅
  have hm0 : 0 < m := neg_pos.2 (Real.log_neg hs50 h₅1)
  set k := κ / m * (2 * Real.pi * s₅)
  have : 0 < k := mul_pos (div_pos hκ hm0) (mul_pos Real.two_pi_pos hs50)
  set c := min (Real.pi / 4) (k / 2)
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set C₁ := 2 * Real.pi * (2 * Real.log 2 + 2)
  set C₂ := 2 * Real.pi * (2 * e₃ + 2 * Real.log 2 + 2)
  set C₃ := k * (Real.log 2 + 1 - Real.log (1 - s₅))
  set C := max C₁ (max C₂ C₃)
  -- the bound in one collar, for the large radii
  have main : ∀ r, R ≤ r → 0 < r → ∀ z ∈ S.carrier, ∃ i, ENNReal.ofReal (c * r - C) ≤
      ∫⁻ ζ in {ζ : ℂ | s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1},
        ENNReal.ofReal (gcol S (hypDisc S.carrier z r) z i ζ) ∂areaDisc := by
    intro r hRr hr z hz
    obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hR r hRr
    obtain ⟨hVo, hVS, hVc, hzV⟩ := disc_props S hS hH hz hr
    have hϱ : M < Real.tanh (r / 4) := by
      have := one_sub_tanh_le (r / 4)
      linarith
    have hcr : ∀ d : ℝ, c ≤ d → c * r ≤ d * r := fun d hd ↦ mul_le_mul_of_nonneg_right hd hr.le
    by_cases hzc : z ∈ S.core s₄
    · refine ⟨i₀, ?_⟩
      have h := mass_core_le S hH h₀ (h₃.trans h₄) h₅ h₅1 hup hCA0 hD hD0 hκ.le
        (fun w hw u hu hne ↦ hG r hr1 w hw u hu hne) hr hr4 ((le_max_right _ _).trans_lt hϱ)
        hz hzc hVo hVS hzV
      refine (ENNReal.ofReal_le_ofReal ?_).trans h
      have h5 := hcr (k / 2) (min_le_right _ _)
      have h6 : C₃ ≤ C := le_max_of_le_right (le_max_right _ _)
      change c * r - C ≤ k / 2 * r - C₃
      linarith
    · obtain ⟨i, hi⟩ : ∃ i, z ∈ S.funnel i s₄ := by
        by_contra h
        exact hzc ⟨hz, fun h' ↦ h (mem_iUnion.1 h')⟩
      refine ⟨i, le_trans (ENNReal.ofReal_le_ofReal ?_) (mass_funnel_le S hH h₀ h₃ h₄ h₄1
        (by rw [hs₄, Real.log_exp]) hup hCA0 hr hr2 hr3
        (((h₄.trans h₅).trans_le (le_max_right _ _)).trans hϱ)
        ((le_max_left _ _).trans hϱ.le) hi hVo hVc hzV)⟩
      have h1 := hcr (Real.pi / 4) (min_le_left _ _)
      have h2 := hcr (Real.pi / 2) ((min_le_left _ _).trans (by linarith [Real.pi_pos]))
      have h3 : C₁ ≤ C := le_max_left _ _
      have h4 : C₂ ≤ C := le_max_of_le_right (le_max_left _ _)
      exact le_min (by linarith) (by linarith)
  exact mass_lower_of_collar S hS hH hA h₀ hs₀1 hc0 main

omit hS hH [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [BorelSpace X] in
/-- The integral over a part of the surface is at most the integral over the core plus the sum of
the integrals over the parts in the funnels. -/
private theorem lintegral_le_core_add_funnels (A : Measure X) (s : ℝ) {E : Set X}
    (hE : E ⊆ S.carrier) (f : X → ℝ≥0∞) :
    ∫⁻ w in E, f w ∂A ≤ ∫⁻ w in S.core s, f w ∂A + ∑ i, ∫⁻ w in S.funnel i s ∩ E, f w ∂A := by
  have hsub : E ⊆ S.core s ∪ ⋃ i, S.funnel i s ∩ E := fun w hw ↦ by
    by_cases h : w ∈ ⋃ i, S.funnel i s
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, hi, hw⟩)
    · exact Or.inl ⟨hE hw, h⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    (add_le_add le_rfl ((lintegral_iUnion_le _ _).trans_eq ?_)))
  rw [tsum_fintype]

/-- **B2**. The integral of the Green function of `D(z, r)` over the shell of width `a` at its
boundary grows arbitrarily slowly in `r`. -/
theorem shell_estimate {A : Measure X} (hA : IsHypArea S.carrier A) (a η : ℝ) (ha : 0 < a)
    (hη : 0 < η) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∫⁻ w in {w ∈ hypDisc S.carrier z r | ENNReal.ofReal (r - a) ≤ hypEDist S.carrier z w},
        ENNReal.ofReal (green (hypDisc S.carrier z r) z w) ∂A ≤ ENNReal.ofReal (η * r + C) := by
  have hne : (Finset.univ : Finset (Fin S.numEnds)).Nonempty :=
    ⟨⟨0, S.numEnds_pos⟩, Finset.mem_univ _⟩
  obtain ⟨t, ht, ht1⟩ := exists_between
    ((Finset.sup'_lt_iff hne).2 fun i _ ↦ (S.inner_mem i).2 : Finset.univ.sup' hne S.inner < 1)
  have hti : ∀ i, S.inner i < t := fun i ↦
    (Finset.le_sup' S.inner (Finset.mem_univ i)).trans_lt ht
  obtain ⟨s₁, h1, h11⟩ := exists_between ht1
  obtain ⟨s₂, h2, h21⟩ := exists_between h11
  have h1i : ∀ i, S.inner i < s₁ := fun i ↦ (hti i).trans h1
  have hs₂2 : 0 < 1 - s₂ ^ 2 := by
    have : 0 < s₂ := (S.inner_mem ⟨0, S.numEnds_pos⟩).1.trans ((h1i _).trans h2)
    nlinarith
  obtain ⟨M, hM0, hM⟩ := exists_cutoff_bound s₁ s₂
  obtain ⟨B, hB, hAB⟩ := exists_push_area_comparison S hS hH hA hti ht1
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hG4 := (exists_lintegral_green_le S hS hH hA).1
  choose Cb hCb using fun i ↦ hG4 _ (collarBand_subset_carrier S i s₁ h21)
    (isCompact_collarBand S i (h1i i) h21.le)
  obtain ⟨Cc, hCc⟩ := hG4 _ (fun x hx ↦ hx.1 : S.core s₂ ⊆ S.carrier)
    (S.isCompact_core hS h21)
  set G : ℝ≥0 := B * ∑ i, Cb i
  set Cs := 2 * Real.pi + (M + 4 * M / (1 - s₂ ^ 2)) * G
  have hCs0 : 0 < Cs := by
    have h0 : 0 ≤ (M + 4 * M / (1 - s₂ ^ 2)) * G :=
      mul_nonneg (add_nonneg hM0 (div_nonneg (by linarith) hs₂2.le)) G.coe_nonneg
    have := Real.two_pi_pos
    linarith
  set k : ℝ := S.numEnds * B * Cs with hk
  have hk0 : 0 < k := by
    have : (0 : ℝ) < S.numEnds := by exact_mod_cast S.numEnds_pos
    have : (0 : ℝ) < B := hB0
    positivity
  set θ := min (1 / 4) (η / (4 * k)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθk : 4 * θ * k ≤ η := by
    have h := min_le_right (1 / 4) (η / (4 * k))
    rw [← hθ, le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨C₂, hC₂⟩ := exists_dS_dd_comparison S hH hti ht1 hθ0 hθ4
  obtain ⟨C₃, hC₃⟩ := exists_dS_comparison_of_notMem_funnel S hH hti ht1 hθ0 hθ4
  set CA := max (max C₂ C₃) 0
  have hCA0 : 0 ≤ CA := le_max_right _ _
  have hC₂A : C₂ ≤ CA := le_max_of_le_left (le_max_left _ _)
  have hC₃A : C₃ ≤ CA := le_max_of_le_left (le_max_right _ _)
  set C' := 3 * CA + a + 2 with hC'
  refine ⟨Cc + k * (C' + 3), fun z hz r hr ↦ ?_⟩
  obtain ⟨hVo, hVS, -, hzV⟩ := disc_props S hS hH hz hr
  set V := hypDisc S.carrier z r
  set Sh := {w ∈ V | ENNReal.ofReal (r - a) ≤ hypEDist S.carrier z w}
  -- the shell in one end
  have hend : ∀ i, ∫⁻ w in S.funnel i s₂ ∩ Sh, ENNReal.ofReal (green V z w) ∂A
      ≤ ENNReal.ofReal (B * Cs * (4 * θ * r + C' + 3)) := by
    intro i
    refine lintegral_shell_end S hS hH hz i (hti i) h1 h2 h21 hM0 hM hB0 (hAB i).1 (hAB i).2
      (hCb i z hz) ?_ hθ0 hθ4 hCA0 ha hr ?_
    · exact mul_le_mul_right
        (Finset.single_le_sum (f := Cb) (fun _ _ ↦ zero_le) (Finset.mem_univ i)) _
    by_cases hzf : z ∈ S.funnel i t
    · refine ⟨S.collar i z, 0, hzf.2.2, le_rfl, fun x hx ↦ ?_⟩
      obtain ⟨h3, h4⟩ := hC₂ i z hzf x hx
      constructor <;> linarith
    · obtain ⟨b, hb, h⟩ := hC₃ i z ⟨hz, hzf⟩
      refine ⟨0, b, by simp, hb, fun x hx ↦ ?_⟩
      obtain ⟨h3, h4⟩ := h x hx
      constructor <;> linarith
  -- the whole shell
  have hcore : ∫⁻ w in S.core s₂, ENNReal.ofReal (green V z w) ∂A ≤ (Cc : ℝ≥0∞) :=
    (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (green_le_green_all S hH hVo S.isOpen_carrier hVS subset_rfl hzV x)).trans (hCc z hz)
  refine (lintegral_le_core_add_funnels S A s₂ (show Sh ⊆ S.carrier from fun w hw ↦ hVS hw.1)
    _).trans ?_
  have hsum : ∑ i, ∫⁻ w in S.funnel i s₂ ∩ Sh, ENNReal.ofReal (green V z w) ∂A
      ≤ ENNReal.ofReal (S.numEnds * (B * Cs * (4 * θ * r + C' + 3))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (Finset.sum_le_sum fun i _ ↦ hend i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : 0 ≤ (S.numEnds : ℝ) * (B * Cs * (4 * θ * r + C' + 3)) := by
    have h3 : 0 ≤ 4 * θ * r + C' + 3 := by
      have := mul_nonneg hθ0.le hr.le
      rw [hC']
      linarith
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg B.coe_nonneg hCs0.le) h3)
  refine (add_le_add hcore hsum).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add Cc.coe_nonneg h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (S.numEnds : ℝ) * (B * Cs * (4 * θ * r + C' + 3))
      = 4 * θ * k * r + k * (C' + 3) := by
    rw [hk]
    ring
  have := mul_le_mul_of_nonneg_right hθk hr.le
  linarith

/-- The integral of the Green function of `D(z, r)` over the set where the averaging fails
grows arbitrarily slowly in `r`. -/
theorem exists_lintegral_P_bad_le {A : Measure X} (hA : IsHypArea S.carrier A) {s a η : ℝ}
    (hs : s < 1) (ha : 0 < a) (hη : 0 < η) :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∫⁻ w in bad S s a r z, ENNReal.ofReal (P S r z w) ∂A ≤ ENNReal.ofReal (η * r + C) := by
  obtain ⟨C₁, hC₁⟩ := (exists_lintegral_green_le S hS hH hA).1 _
    (fun x hx ↦ hx.1 : S.core s ⊆ S.carrier)
    (S.isCompact_core hS hs)
  obtain ⟨C₂, hC₂⟩ := (exists_lintegral_green_le S hS hH hA).2 a
  obtain ⟨C₃, hC₃⟩ := shell_estimate S hS hH hA a η ha hη
  refine ⟨C₁ + C₂ + max C₃ 0, fun z hz r hr ↦ ?_⟩
  obtain ⟨hVo, hVS, -, hzV⟩ := disc_props S hS hH hz hr
  set V := hypDisc S.carrier z r
  set Sh := {w ∈ V | ENNReal.ofReal (r - a) ≤ hypEDist S.carrier z w}
  have hle : ∀ s' : Set X, ∫⁻ w in s', ENNReal.ofReal (green V z w) ∂A
      ≤ ∫⁻ w in s', ENNReal.ofReal (green S.carrier z w) ∂A := fun s' ↦
    lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (green_le_green_all S hH hVo S.isOpen_carrier hVS subset_rfl hzV x)
  have hsub : bad S s a r z ⊆ (S.core s ∪ hypDisc S.carrier z a) ∪ Sh := by
    rintro w ⟨hw, h | h | ⟨h1, h2⟩⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (mem_hypDisc_of_dS_lt S hH hz hw h))
    · refine Or.inr ⟨mem_hypDisc_of_dS_lt S hH hz hw h2, ?_⟩
      exact (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_toReal_le
  change ∫⁻ w in bad S s a r z, ENNReal.ofReal (green V z w) ∂A ≤ _
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add ((lintegral_union_le _ _ _).trans (add_le_add ((hle _).trans (hC₁ z hz))
      ((hle _).trans (hC₂ z hz)))) (hC₃ z hz r hr)).trans ?_))
  have h0 : 0 ≤ η * r + max C₃ 0 := add_nonneg (mul_nonneg hη.le hr.le) (le_max_right _ _)
  have h1 : ENNReal.ofReal (η * r + C₃) ≤ ENNReal.ofReal (η * r + max C₃ 0) :=
    ENNReal.ofReal_le_ofReal (by have := le_max_left C₃ 0; linarith)
  refine (add_le_add le_rfl h1).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add C₁.coe_nonneg C₂.coe_nonneg,
    ← ENNReal.ofReal_add (add_nonneg C₁.coe_nonneg C₂.coe_nonneg) h0]
  exact ENNReal.ofReal_le_ofReal (by linarith)

omit hS hH [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A radius close to `1` such that the small balls around the points beyond it stay beyond
`s₀`. -/
private theorem exists_radius_near_one {s₀ s : ℝ} (h₀1 : s₀ < 1) (hs : s < 1) :
    ∃ s' : ℝ, max s₀ s < s' ∧ s' < 1 ∧ s₀ < s' ^ 2 + s' - 1 := by
  have h1 : ∀ᶠ x in 𝓝[<] (1 : ℝ), max s₀ s < x :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt h₀1 hs))
  have h2 : ∀ᶠ x in 𝓝[<] (1 : ℝ), s₀ < x ^ 2 + x - 1 := by
    have hc : Continuous fun x : ℝ ↦ x ^ 2 + x - 1 := by fun_prop
    refine nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt ?_)
    norm_num
    exact h₀1
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨x, hx1, hx3, hx2⟩

/-- The sum of the values of the Green function of `D(z, r)` at the separated points of the
shell which lie beyond the core is bounded by the integral over the shells of all the ends. -/
private theorem sum_green_far_le {A : Measure X} {z : X} (hz : z ∈ S.carrier) {r : ℝ} (hr : 0 < r)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    {s s₀ s' sN a a' δ E : ℝ} {B : ℝ≥0} (h₀ : ∀ i, S.inner i < s₀) (hs0' : s₀ < s')
    (hs'q : s₀ < s' ^ 2 + s' - 1) (hsN : sN < s₀) (hss' : s < s')
    (h4 : ∀ i, ∀ p ∈ S.funnel i sN, ∀ q ∈ S.funnel i sN,
      (dS S p q ≤ 1 ∨ dd (S.collar i p) (S.collar i q) ≤ 1) →
        dd (S.collar i p) (S.collar i q) ≤ (1 + 1) * dS S p q ∧
        dS S p q ≤ (1 + 1) * dd (S.collar i p) (S.collar i q))
    (ha2 : 2 ≤ a') (haa : a ≤ a') (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hB0 : 0 < B)
    (hlo : ∀ i, B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A)
    (hsh : ∫⁻ x in {w ∈ hypDisc S.carrier z r |
        ENNReal.ofReal (r - (a' + 1)) ≤ hypEDist S.carrier z w},
        ENNReal.ofReal (green (hypDisc S.carrier z r) z x) ∂A ≤ ENNReal.ofReal E) {F : Finset X}
    (hF : ∀ x ∈ F, x ∈ Λ ∧ x ∈ bad S s a r z ∧ x ∉ S.core s' ∧ ¬dS S z x < a' ∧
      x ∈ hypDisc S.carrier z r)
    (hsep : ∀ i, ∀ p ∈ S.pts i s' Λ, ∀ q ∈ S.pts i s' Λ, p ≠ q → 2 * δ ≤ dd p q) :
    ∑ x ∈ F, ENNReal.ofReal (green (hypDisc S.carrier z r) z x) ≤
      ENNReal.ofReal (S.numEnds *
        ((1 + 2 * discRatio δ) ^ 2 / (4 * Real.pi * discRatio δ ^ 2) * B * E)) := by
  classical
  set K := (1 + 2 * discRatio δ) ^ 2 / (4 * Real.pi * discRatio δ ^ 2)
  have hK0 : 0 ≤ K := by
    have := Real.pi_pos
    positivity
  set f : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (green (hypDisc S.carrier z r) z x)
  -- the points of the shell, end by end
  set F' := fun i ↦ F.filter (· ∈ S.funnel i s') with hF'
  have h34 : ∑ x ∈ F, f x ≤ ∑ i, ∑ x ∈ F' i, f x := by
    simp only [hF', Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i, x ∈ S.funnel i s' := by
      by_contra h
      exact (hF x hx).2.2.1 ⟨hΛ (hF x hx).1, fun h' ↦ h (mem_iUnion.1 h')⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    rw [ite_eq_left hi]
  have hend : ∀ i, ∑ x ∈ F' i, f x ≤ ENNReal.ofReal (K * B * E) := by
    intro i
    have h := sum_green_le_shell S hS hH (A := A) hz hr i (h₀ i) hs0' hs'q hsN h4 ha2 haa
      hδ0 hδ4 hB0 (hlo i) (F := F' i) (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_
    · refine h.trans ((mul_le_mul_right hsh _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg hK0 B.coe_nonneg)]
    · obtain ⟨hxF, hxf⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, hxbad, hxc, hxa, hxV⟩ := hF x hxF
      refine ⟨hxf, not_lt.1 hxa, hxV, ?_⟩
      -- the point `x` lies in the shell
      rcases hxbad.2 with h | h | h
      · have h5 : x ∈ S.core s' := ⟨h.1, fun h'' ↦ h.2 (by
          obtain ⟨j, hj⟩ := mem_iUnion.1 h''
          exact mem_iUnion.2 ⟨j, hj.1, hss'.trans hj.2.1, hj.2.2⟩)⟩
        exact absurd h5 hxc
      · exact absurd (h.trans_le haa) hxa
      · exact h.1
    · obtain ⟨hxF, hxf⟩ := Finset.mem_filter.1 hx
      obtain ⟨hyF, hyf⟩ := Finset.mem_filter.1 hy
      have hne' : S.collar i x ≠ S.collar i y := fun h ↦ hxy ((S.collar i).injOn hxf.1 hyf.1 h)
      exact hsep i _ ⟨x, ⟨(hF x hxF).1, hxf⟩, rfl⟩ _ ⟨y, ⟨(hF y hyF).1, hyf⟩, rfl⟩ hne'
  refine h34.trans ((Finset.sum_le_sum fun i _ ↦ hend i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

open scoped Classical in
omit hS [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The sum of a bounded function which vanishes outside `D(z, r)`, over points of `Λ`: the points
in the core or close to `z` are few, and it remains the sum over the other points of the disc. -/
private theorem sum_le_near_add_far {Λ : Set X} (hΛ : Λ ⊆ S.carrier) {z : X} (hz : z ∈ S.carrier)
    {r s' a' : ℝ} (hfin : (Λ ∩ S.core s').Finite) {Na : ℕ}
    (hNa : (Λ ∩ hypDisc S.carrier z a').encard ≤ Na) {G : Finset X} {f : X → ℝ≥0∞} {M : ℝ≥0∞}
    (hGm : ∀ x ∈ G, x ∈ Λ) (hfle : ∀ x ∈ G, f x ≤ M)
    (hf0 : ∀ x ∉ hypDisc S.carrier z r, f x = 0) :
    ∑ x ∈ G, f x ≤ (hfin.toFinset.card + Na : ℕ) * M +
      ∑ x ∈ G.filter (fun x ↦ x ∉ S.core s' ∧ ¬dS S z x < a' ∧ x ∈ hypDisc S.carrier z r),
        f x := by
  set V := hypDisc S.carrier z r
  set F₁ := G.filter (· ∈ S.core s') with hF₁
  set F₂ := G.filter (fun x ↦ x ∉ S.core s' ∧ dS S z x < a') with hF₂
  set F₃ := G.filter (fun x ↦ x ∉ S.core s' ∧ ¬dS S z x < a' ∧ x ∈ V) with hF₃
  have hsplit : ∑ x ∈ G, f x ≤ ∑ x ∈ F₁, f x + ∑ x ∈ F₂, f x + ∑ x ∈ F₃, f x := by
    rw [hF₁, hF₂, hF₃]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases h1 : x ∈ S.core s'
    · rw [ite_eq_left h1]
      exact le_add_right (le_add_right le_rfl)
    by_cases h2 : dS S z x < a'
    · rw [ite_eq_right h1, ite_eq_left (show x ∉ S.core s' ∧ dS S z x < a' from ⟨h1, h2⟩)]
      exact le_add_right (le_add_left le_rfl)
    by_cases h3 : x ∈ V
    · rw [ite_eq_left (show x ∉ S.core s' ∧ ¬dS S z x < a' ∧ x ∈ V from ⟨h1, h2, h3⟩)]
      exact le_add_left le_rfl
    · rw [hf0 x h3]
      exact zero_le
  have hcard : ∀ H ⊆ G, ∀ T : Finset X, H ⊆ T → ∑ x ∈ H, f x ≤ T.card * M := by
    intro H hH T hHT
    refine (Finset.sum_le_card_nsmul H f _ fun x hx ↦ hfle x (hH hx)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast Finset.card_le_card hHT) _
  have h1 : ∑ x ∈ F₁, f x ≤ hfin.toFinset.card * M := by
    refine hcard _ (Finset.filter_subset _ _) _ fun x hx ↦ ?_
    obtain ⟨hxG, hxc⟩ := Finset.mem_filter.1 hx
    rw [Finite.mem_toFinset]
    exact ⟨hGm x hxG, hxc⟩
  have h2 : ∑ x ∈ F₂, f x ≤ Na * M := by
    have hfa : (Λ ∩ hypDisc S.carrier z a').Finite := finite_of_encard_le_coe hNa
    have hcd : hfa.toFinset.card ≤ Na := by
      have h := hNa
      rw [hfa.encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    refine (hcard F₂ (Finset.filter_subset _ _) hfa.toFinset fun x hx ↦ ?_).trans
      (mul_le_mul_left (by exact_mod_cast hcd) _)
    obtain ⟨hxG, -, hxa⟩ := Finset.mem_filter.1 hx
    have hxΛ := hGm x hxG
    rw [Finite.mem_toFinset]
    exact ⟨hxΛ, mem_hypDisc_of_dS_lt S hH hz (hΛ hxΛ) hxa⟩
  refine hsplit.trans (add_le_add ?_ le_rfl)
  rw [Nat.cast_add, add_mul]
  exact add_le_add h1 h2

/-- The sum of the values of the Green function of `D(z, r)` at the points of a uniformly
separated set where the averaging fails grows arbitrarily slowly in `r`. -/
theorem exists_tsum_P_bad_le {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s a η : ℝ} (hs : s < 1) (hη : 0 < η) :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∑' l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) ≤
        ENNReal.ofReal (η * r + C) := by
  have hne : (Finset.univ : Finset (Fin S.numEnds)).Nonempty :=
    ⟨⟨0, S.numEnds_pos⟩, Finset.mem_univ _⟩
  obtain ⟨sN, hsN, h4⟩ := exists_dS_dd_comparison_small S hH one_pos
  obtain ⟨s₀, h₀, h₀1⟩ := exists_between (max_lt hsN
    ((Finset.sup'_lt_iff hne).2 fun i _ ↦ (S.inner_mem i).2 : Finset.univ.sup' hne S.inner < 1))
  obtain ⟨hsN0, hsup⟩ := max_lt_iff.1 h₀
  have h₀i : ∀ i, S.inner i < s₀ := fun i ↦
    (Finset.le_sup' S.inner (Finset.mem_univ i)).trans_lt hsup
  -- a radius close to `1`, such that the small balls stay outside `s₀`
  obtain ⟨s', hs', hs'1, hs'q⟩ := exists_radius_near_one h₀1 hs
  obtain ⟨hs0', hss'⟩ := max_lt_iff.1 hs'
  have h'i : ∀ i, S.inner i < s' := fun i ↦ (h₀i i).trans hs0'
  set a' := max a 2
  have haa : a ≤ a' := le_max_left _ _
  have ha2 : 2 ≤ a' := le_max_right _ _
  obtain ⟨hcount, hsepc⟩ := exists_card_le_and_separated S hS hH hΛ hsep
  obtain ⟨δ, hδ0, hδ⟩ := hsepc s' hs'1 h'i
  obtain ⟨Na, hNa⟩ := hcount a'
  set δ' := min (δ / 2) (1 / 4)
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by norm_num)
  have hδ'4 : δ' ≤ 1 / 4 := min_le_right _ _
  have hδ'2 : δ' ≤ δ / 2 := min_le_left _ _
  set K := (1 + 2 * discRatio δ') ^ 2 / (4 * Real.pi * discRatio δ' ^ 2)
  have hK0 : 0 < K := by
    have := Real.pi_pos
    have := (discRatio_props hδ'0).1
    positivity
  obtain ⟨A, hA⟩ := S.exists_isHypArea hS
  obtain ⟨B, hB, hAB⟩ := exists_push_area_comparison S hS hH hA h₀i h₀1
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  set k : ℝ := S.numEnds * (K * B) with hk
  have hk0 : 0 < k := by
    have : (0 : ℝ) < S.numEnds := by exact_mod_cast S.numEnds_pos
    have : (0 : ℝ) < B := hB0
    positivity
  obtain ⟨Csh, hCsh⟩ := shell_estimate S hS hH hA (a' + 1) (η / k) (by linarith) (div_pos hη hk0)
  set C₃ := max Csh 0
  -- the points of the core
  have hfin : (Λ ∩ S.core s').Finite := by
    obtain ⟨N1, hN1⟩ := hcount 1
    exact finite_inter_of_encard_le S hH hN1 (fun x hx ↦ hx.1) (S.isCompact_core hS hs'1)
  obtain ⟨C₁, hC₁⟩ := exists_green_le_of_le_dS S hS hH (ε := 1 / 2) (by norm_num)
  set M := max C₁ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  set N₀ := hfin.toFinset.card + Na with hN₀
  refine ⟨N₀ * M + k * C₃, fun z hz r hr ↦ ?_⟩
  obtain ⟨hVo, hVS, -, hzV⟩ := disc_props S hS hH hz hr
  set V := hypDisc S.carrier z r
  set Sh := {w ∈ V | ENNReal.ofReal (r - (a' + 1)) ≤ hypEDist S.carrier z w}
  refine CompleteLattice.summable.tsum_le_of_sum_le fun F ↦ ?_
  classical
  set f : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (P S r z x) with hf
  rw [← Finset.sum_image (f := f) (s := F) (g := Subtype.val) Subtype.val_injective.injOn]
  set G := F.image Subtype.val
  have hGm : ∀ x ∈ G, x ∈ Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w} := fun x hx ↦ by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    exact l.property
  have hfle : ∀ x ∈ G, f x ≤ ENNReal.ofReal M := fun x hx ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    refine (green_le_green_all S hH hVo S.isOpen_carrier hVS subset_rfl hzV _).trans ?_
    exact (hC₁ z hz _ (hΛ (hGm x hx).1.1) (le_of_lt (hGm x hx).2)).trans (le_max_left _ _)
  set F₃ := G.filter (fun x ↦ x ∉ S.core s' ∧ ¬dS S z x < a' ∧ x ∈ V)
  -- the points of the core and the points near the pole
  have h12 := sum_le_near_add_far S hH hΛ hz hfin (hNa z hz) (r := r) (f := f)
    (M := ENNReal.ofReal M) (fun x hx ↦ (hGm x hx).1.1) hfle fun x hx ↦ by
      simp only [hf, P]
      rw [green_eq_zero hx, ENNReal.ofReal_zero]
  -- the points of the shell
  have : 0 ≤ η / k * r + C₃ :=
    add_nonneg (mul_nonneg (div_pos hη hk0).le hr.le) (le_max_right _ _)
  have h3 : ∑ x ∈ F₃, f x ≤ ENNReal.ofReal (η * r + k * C₃) := by
    have hsh : ∫⁻ x in Sh, ENNReal.ofReal (green V z x) ∂A ≤ ENNReal.ofReal (η / k * r + C₃) :=
      (hCsh z hz r hr).trans (ENNReal.ofReal_le_ofReal
        (by have := le_max_left Csh 0; change Csh ≤ C₃ at this; linarith))
    refine (sum_green_far_le S hS hH hz hr hΛ h₀i hs0' hs'q hsN0 hss' h4 ha2 haa hδ'0 hδ'4 hB0
      (fun i ↦ (hAB i).1) hsh (s := s) (a := a) (F := F₃) (fun x hx ↦ ?_)
      fun i p hp q hq hpq ↦ (by linarith [hδ i p hp q hq hpq])).trans_eq ?_
    · obtain ⟨hxG, hx'⟩ := Finset.mem_filter.1 hx
      exact ⟨(hGm x hxG).1.1, (hGm x hxG).1.2, hx'⟩
    congr 1
    have e : (S.numEnds : ℝ) * (K * B * (η / k * r + C₃)) = k * (η / k * r) + k * C₃ := by
      rw [hk]
      ring
    rw [e, ← mul_assoc, mul_div_cancel₀ _ hk0.ne']
  refine h12.trans ((add_le_add le_rfl h3).trans_eq ?_)
  have hkC : 0 ≤ η * r + k * C₃ :=
    add_nonneg (mul_nonneg hη.le hr.le) (mul_nonneg hk0.le (le_max_right _ _))
  rw [← hN₀, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hM0) hkC]
  congr 1
  ring

end FRS.Density
