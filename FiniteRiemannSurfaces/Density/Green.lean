/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.Distance
public import FiniteRiemannSurfaces.Disc.Kernel
public import FiniteRiemannSurfaces.Density.LowerTools

/-!
# Two estimates for the Green function of a hyperbolic disc (blueprint M14, part B)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

include hS hH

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
  obtain ⟨C₀, hC₀⟩ := A2 S hH h₀ hs₀1 (η := 1 / 8) (by norm_num) (by norm_num)
  set CA := max C₀ 0
  have hCA0 : 0 ≤ CA := le_max_right _ _
  have hup : ∀ i, ∀ p ∈ S.funnel i s₀, ∀ q ∈ S.funnel i s₀,
      dS S p q ≤ (1 + 1 / 8) * dd (S.collar i p) (S.collar i q) + CA := fun i p hp q hq ↦
    (hC₀ i p hp q hq).2.trans (by have := le_max_left C₀ 0; linarith)
  obtain ⟨B, hB, hAB⟩ := N5 S hS hH hA h₀ hs₀1
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  set K := S.core s₄ ∪ collarBand S i₀ s₅ s₅
  have hK : IsCompact K := (S.isCompact_core hS h₄1).union
    (isCompact_collarBand S i₀ ((h₀ i₀).trans (h₃.trans (h₄.trans h₅))) h₅1.le)
  have hKS : K ⊆ S.carrier :=
    union_subset (fun x hx ↦ hx.1) (collarBand_subset_carrier S i₀ s₅ h₅1)
  obtain ⟨κ, hκ, r₁, hG⟩ := G5 S hH hK hKS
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
  set m := -Real.log s₅ with hm
  have hm0 : 0 < m := neg_pos.2 (Real.log_neg hs50 h₅1)
  set k := κ / m * (2 * Real.pi * s₅) with hk
  have hk0 : 0 < k := mul_pos (div_pos hκ hm0) (mul_pos Real.two_pi_pos hs50)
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
      set ϱ := Real.tanh (r / 4) with hϱdef
      have hϱ1 : ϱ < 1 := Real.tanh_lt_one _
      have h5ϱ : s₅ < ϱ := (le_max_right _ _).trans_lt hϱ
      have hzf : z ∉ S.funnel i₀ s₄ := fun h ↦ hzc.2 (mem_iUnion.2 ⟨i₀, h⟩)
      have h05 : s₀ < s₅ := h₃.trans (h₄.trans h₅)
      have hn : ‖(s₅ : ℂ)‖ = s₅ := by rw [Complex.norm_real, Real.norm_of_nonneg hs50.le]
      obtain ⟨hu1, hu2⟩ := collar_symm_mem S i₀ (ζ := s₅)
        (by rw [hn]; exact (h₀ i₀).trans h05) (hn.le.trans h₅1.le)
      set u := (S.collar i₀).symm s₅
      have huK : u ∈ collarBand S i₀ s₅ s₅ := ⟨hu1, by rw [hu2, hn], by rw [hu2, hn]⟩
      have hu0 : u ∈ S.funnel i₀ s₀ := ⟨hu1, by rw [hu2, hn]; exact h05, by rwa [hu2, hn]⟩
      have huS := funnel_subset_carrier S i₀ s₀ hu0
      have hsub : ∀ ζ : ℂ, s₅ ≤ ‖ζ‖ → ‖ζ‖ ≤ ϱ →
          (S.collar i₀).symm ζ ∈ hypDisc S.carrier z r := by
        intro ζ hζ1 hζ2
        have hζ : ‖ζ‖ < 1 := hζ2.trans_lt hϱ1
        obtain ⟨hq1, hq2⟩ := collar_symm_mem S i₀ ((h₀ i₀).trans (h05.trans_le hζ1)) hζ.le
        set q := (S.collar i₀).symm ζ
        have hq0 : q ∈ S.funnel i₀ s₀ :=
          ⟨hq1, by rw [hq2]; exact h05.trans_le hζ1, by rwa [hq2]⟩
        have hqS := funnel_subset_carrier S i₀ s₀ hq0
        refine mem_hypDisc_of_dS_lt S hH hz hqS ?_
        have h1 := (dS_metric S hH).2.2.2 z hz u huS q hqS
        have h2 := hD z (Or.inl hzc) u (Or.inr huK)
        have h3 := hup i₀ u hu0 q hq0
        rw [hu2, hq2] at h3
        have h4 := dD_triangle (a := (s₅ : ℂ)) (b := 0) (c := ζ) (hn.le.trans_lt h₅1) (by simp) hζ
        rw [dD_comm (s₅ : ℂ) 0, dD_zero_left, hn] at h4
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
        refine hG r hr1 z (Or.inl hzc) _ (Or.inr hwK) fun h ↦ hzf ?_
        rw [h]
        exact ⟨hq1, by rw [hq2, hζ]; exact h₅, by rwa [hq2, hζ]⟩
      have h := mass_case_core S hH h₀ h05 h₅ h5ϱ hϱ1 hκ.le hVo hVS hzV hzf hsub hinner
      refine (ENNReal.ofReal_le_ofReal ?_).trans h
      have h1 : Real.log (1 - ϱ) ≤ Real.log 2 - r / 2 := by
        have h2 := Real.log_le_log (by linarith) (one_sub_tanh_le (r / 4))
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h2
        linarith
      have h3 : k * (Real.log (1 - s₅) + r / 2 - Real.log 2 - 1) ≤
          k * (Real.log (1 - s₅) - Real.log (1 - ϱ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0.le
      have h4 : κ / -Real.log s₅ *
          (2 * Real.pi * s₅ * (Real.log (1 - s₅) - Real.log (1 - ϱ) - 1))
            = k * (Real.log (1 - s₅) - Real.log (1 - ϱ) - 1) := by
        rw [hk, hm]; ring
      have h5 := hcr (k / 2) (min_le_right _ _)
      have h6 : C₃ ≤ C := le_max_of_le_right (le_max_right _ _)
      rw [h4]
      refine le_trans ?_ h3
      have : k * (Real.log (1 - s₅) + r / 2 - Real.log 2 - 1) = k / 2 * r - C₃ := by
        simp only [C₃]; ring
      linarith
    · obtain ⟨i, hi⟩ : ∃ i, z ∈ S.funnel i s₄ := by
        by_contra h
        exact hzc ⟨hz, fun h' ↦ h (mem_iUnion.1 h')⟩
      refine ⟨i, ?_⟩
      have hi0 : z ∈ S.funnel i s₀ := ⟨hi.1, (h₃.trans h₄).trans hi.2.1, hi.2.2⟩
      by_cases hfar : ∀ ζ : ℂ, ‖ζ‖ ≤ s₃ → r / 8 ≤ dd (S.collar i z) ζ
      · have h := mass_case_deep S hH h₀ h₃ hup hr hr2 hi0 hVo hVc hzV hfar
        refine (ENNReal.ofReal_le_ofReal ?_).trans h
        have h1 := hcr (Real.pi / 4) (min_le_left _ _)
        have h2 : C₁ ≤ C := le_max_left _ _
        have : 2 * Real.pi * (r / 8 - 2 * Real.log 2 - 2) = Real.pi / 4 * r - C₁ := by
          simp only [C₁]; ring
        linarith
      · push Not at hfar
        have hϱ3 : s₃ < Real.tanh (r / 4) :=
          ((h₄.trans h₅).trans_le (le_max_right _ _)).trans hϱ
        have hϱl : Real.log s₃ / 2 ≤ Real.log (Real.tanh (r / 4)) := by
          have h1 : Real.exp (Real.log s₃ / 2) ≤ Real.tanh (r / 4) :=
            (le_max_left _ _).trans hϱ.le
          have h2 := Real.log_le_log (Real.exp_pos _) h1
          rwa [Real.log_exp] at h2
        have h := mass_case_shallow S hH h₀ h₃ h₄ h₄1 (by rw [hs₄, Real.log_exp]) hup hCA0 hr3
          hϱ3 hϱl hi hVo hVc hzV hfar
        refine (ENNReal.ofReal_le_ofReal ?_).trans h
        have h1 := hcr (Real.pi / 2) ((min_le_left _ _).trans (by linarith [Real.pi_pos]))
        have h2 : C₂ ≤ C := le_max_of_le_right (le_max_left _ _)
        have : 2 * Real.pi * (r / 4 - 2 * e₃ - 2 * Real.log 2 - 2) = Real.pi / 2 * r - C₂ := by
          simp only [C₂]; ring
        linarith
  -- transfer to the surface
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

theorem shell_estimate {A : Measure X} (hA : IsHypArea S.carrier A) (a η : ℝ) (ha : 0 < a)
    (hη : 0 < η) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∫⁻ w in {w ∈ hypDisc S.carrier z r | ENNReal.ofReal (r - a) ≤ hypEDist S.carrier z w},
        ENNReal.ofReal (green (hypDisc S.carrier z r) z w) ∂A ≤ ENNReal.ofReal (η * r + C) := sorry

theorem B3 {A : Measure X} (hA : IsHypArea S.carrier A) {s a η : ℝ} (hs : s < 1) (ha : 0 < a)
    (hη : 0 < η) :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∫⁻ w in bad S s a r z, ENNReal.ofReal (P S r z w) ∂A ≤ ENNReal.ofReal (η * r + C) := sorry

/-- the sub-mean value over a Euclidean disc centred at `ψᵢ l`, for `P` extended by `0` off `V` -/
theorem B4_mean {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V) (i :
    Fin S.numEnds)
    {l : ℂ} (hl : ‖l‖ < 1) {c : ℝ} (hc : 0 < c) (hsub : ball l (c * (1 - ‖l‖ ^ 2)) ⊆
    {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (hne : ∀ ζ ∈ ball l (c * (1 - ‖l‖ ^ 2)), (S.collar i).symm ζ ≠ z) :
    ENNReal.ofReal (green V z ((S.collar i).symm l)) ≤ ENNReal.ofReal ((1 + 2 * c) ^ 2 / (4 *
    Real.pi * c ^ 2)) *
      ∫⁻ ζ in ball l (c * (1 - ‖l‖ ^ 2)), ENNReal.ofReal (green V z
      ((S.collar i).symm ζ)) ∂areaDisc := sorry

theorem B4 {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s a η : ℝ}
    (hs : s < 1)
    (ha : 0 < a) (hη : 0 < η) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∑' l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) ≤
        ENNReal.ofReal (η * r + C) := sorry

end FRS.Density
