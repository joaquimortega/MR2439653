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
  obtain ⟨B, hB, hAB⟩ := exists_push_area_comparison S hS hH hA h₀ hs₀1
  have hB0 : 0 < B := zero_lt_one.trans_le hB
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
  have hsub : Sh ⊆ S.core s₂ ∪ ⋃ i, S.funnel i s₂ ∩ Sh := fun w hw ↦ by
    by_cases h : w ∈ ⋃ i, S.funnel i s₂
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, hi, hw⟩)
    · exact Or.inl ⟨hVS hw.1, h⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  have hsum : ∫⁻ w in ⋃ i, S.funnel i s₂ ∩ Sh, ENNReal.ofReal (green V z w) ∂A
      ≤ ENNReal.ofReal (S.numEnds * (B * Cs * (4 * θ * r + C' + 3))) := by
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [tsum_fintype, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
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

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- The sub-mean value over a Euclidean disc centred at `ψᵢ l`, for `P` extended by `0` off `V` -/
theorem green_le_lintegral_ball {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X}
    (hz : z ∈ V) (i : Fin S.numEnds) {l : ℂ} (hl : ‖l‖ < 1) {c : ℝ} (hc : 0 < c)
    (hsub : ball l (c * (1 - ‖l‖ ^ 2)) ⊆ {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (hne : ∀ ζ ∈ ball l (c * (1 - ‖l‖ ^ 2)), (S.collar i).symm ζ ≠ z) :
    ENNReal.ofReal (green V z ((S.collar i).symm l)) ≤ ENNReal.ofReal ((1 + 2 * c) ^ 2 / (4 *
    Real.pi * c ^ 2)) *
      ∫⁻ ζ in ball l (c * (1 - ‖l‖ ^ 2)), ENNReal.ofReal (green V z
      ((S.collar i).symm ζ)) ∂areaDisc := 
  green_le_setLIntegral_disc S hH hV hVS hz i hl hc hsub hne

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
  obtain ⟨s', hs', hs'1, hs'q⟩ : ∃ s' : ℝ, max s₀ s < s' ∧ s' < 1 ∧ s₀ < s' ^ 2 + s' - 1 := by
    have h1 : ∀ᶠ x in 𝓝[<] (1 : ℝ), max s₀ s < x :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt h₀1 hs))
    have h2 : ∀ᶠ x in 𝓝[<] (1 : ℝ), s₀ < x ^ 2 + x - 1 := by
      have hc : Continuous fun x : ℝ ↦ x ^ 2 + x - 1 := by fun_prop
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt ?_)
      norm_num
      exact h₀1
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨x, hx1, hx3, hx2⟩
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
  have hcoreS : S.core s' ⊆ S.carrier := fun x hx ↦ hx.1
  have hfin : (Λ ∩ S.core s').Finite := by
    obtain ⟨N1', hN1⟩ := hcount 1
    obtain ⟨T, hTK, hT, hcov⟩ := (S.isCompact_core hS hs'1).elim_finite_subcover_image
      (b := S.core s') (c := fun x ↦ hypDisc S.carrier x 1)
      (fun x _ ↦ isOpen_hypDisc S.isOpen_carrier hH x 1)
      fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, hcoreS hx, by rw [hypEDist_self]; simp⟩
    refine (hT.biUnion fun x hx ↦ finite_of_encard_le_coe (hN1 x (hcoreS (hTK hx)))).subset ?_
    intro l hl
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 (hcov hl.2)
    exact mem_iUnion₂.2 ⟨x, hx, hl.1, h⟩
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
  set f : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}) → ℝ≥0∞ :=
    fun l ↦ ENNReal.ofReal (P S r z l) with hf
  have hfle : ∀ l, f l ≤ ENNReal.ofReal M := fun l ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hlS : l.val ∈ S.carrier := hΛ l.property.1.1
    refine (green_le_green_all S hH hVo S.isOpen_carrier hVS subset_rfl hzV _).trans ?_
    exact (hC₁ z hz _ hlS (le_of_lt l.property.2)).trans (le_max_left _ _)
  set F₁ := F.filter (fun l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}) ↦
    l.val ∈ S.core s') with hF₁
  set F₂ := F.filter (fun l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}) ↦
    l.val ∉ S.core s' ∧ dS S z l.val < a') with hF₂
  set F₃ := F.filter (fun l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}) ↦
    l.val ∉ S.core s' ∧ ¬dS S z l.val < a' ∧ l.val ∈ V) with hF₃
  have hsplit : ∑ l ∈ F, f l ≤ ∑ l ∈ F₁, f l + ∑ l ∈ F₂, f l + ∑ l ∈ F₃, f l := by
    rw [hF₁, hF₂, hF₃]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases h1 : l.val ∈ S.core s'
    · rw [ite_eq_left h1]
      exact le_add_right (le_add_right le_rfl)
    by_cases h2 : dS S z l < a'
    · rw [ite_eq_right h1, ite_eq_left (show l.val ∉ S.core s' ∧ dS S z l < a' from ⟨h1, h2⟩)]
      exact le_add_right (le_add_left le_rfl)
    by_cases h3 : l.val ∈ V
    · rw [ite_eq_left (show l.val ∉ S.core s' ∧ ¬dS S z l < a' ∧ l.val ∈ V from ⟨h1, h2, h3⟩)]
      exact le_add_left le_rfl
    · have h0 : f l = 0 := by
        simp only [hf, P]
        rw [green_eq_zero h3, ENNReal.ofReal_zero]
      rw [h0]
      exact zero_le
  -- the points of the core and the points near the pole
  have hcard : ∀ (G : Finset ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w})) (T : Finset X),
      (∀ l ∈ G, l.val ∈ T) → ∑ l ∈ G, f l ≤ T.card * ENNReal.ofReal M := by
    intro G T hGT
    refine (Finset.sum_le_card_nsmul G f _ fun l _ ↦ hfle l).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    exact_mod_cast Finset.card_le_card_of_injOn Subtype.val hGT Subtype.val_injective.injOn
  have h1 : ∑ l ∈ F₁, f l ≤ hfin.toFinset.card * ENNReal.ofReal M := by
    refine hcard _ _ fun l hl ↦ ?_
    rw [Finite.mem_toFinset]
    exact ⟨l.property.1.1, (Finset.mem_filter.1 hl).2⟩
  have h2 : ∑ l ∈ F₂, f l ≤ Na * ENNReal.ofReal M := by
    have hfa : (Λ ∩ hypDisc S.carrier z a').Finite := finite_of_encard_le_coe (hNa z hz)
    have hcd : hfa.toFinset.card ≤ Na := by
      have h := hNa z hz
      rw [hfa.encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    refine (hcard F₂ hfa.toFinset fun l hl ↦ ?_).trans
      (mul_le_mul_left (by exact_mod_cast hcd) _)
    rw [Finite.mem_toFinset]
    exact ⟨l.property.1.1,
      mem_hypDisc_of_dS_lt S hH hz (hΛ l.property.1.1) (Finset.mem_filter.1 hl).2.2⟩
  -- the points of the shell, end by end
  set F₄ := fun i ↦ F₃.filter (fun l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}) ↦
    l.val ∈ S.funnel i s') with hF₄
  have h34 : ∑ l ∈ F₃, f l ≤ ∑ i, ∑ l ∈ F₄ i, f l := by
    simp only [hF₄, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    obtain ⟨-, hlc, -, -⟩ := Finset.mem_filter.1 hl
    obtain ⟨i, hi⟩ : ∃ i, l.val ∈ S.funnel i s' := by
      by_contra h
      exact hlc ⟨hΛ l.property.1.1, fun h' ↦ h (mem_iUnion.1 h')⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    rw [ite_eq_left hi]
  have hend : ∀ i, ∑ l ∈ F₄ i, f l ≤ ENNReal.ofReal (K * B * (η / k * r + C₃)) := by
    intro i
    have hinj : InjOn (fun l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}) ↦ (l : X))
        (F₄ i) := Subtype.val_injective.injOn
    have h := sum_green_le_shell S hS hH (A := A) hz hr i (h₀i i) hs0' hs'q hsN0 h4 ha2 haa
      hδ'0 hδ'4 hB0 (hAB i).1 (F := (F₄ i).image Subtype.val) ?_ ?_
    · rw [Finset.sum_image hinj] at h
      refine h.trans ?_
      have hsh : ∫⁻ x in Sh, ENNReal.ofReal (green V z x) ∂A ≤ ENNReal.ofReal (η / k * r + C₃) :=
        (hCsh z hz r hr).trans (ENNReal.ofReal_le_ofReal
          (by have := le_max_left Csh 0; change Csh ≤ C₃ at this; linarith))
      refine (mul_le_mul_right hsh _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hK0.le B.coe_nonneg)]
    · intro x hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hl3, hlf⟩ := Finset.mem_filter.1 hl
      obtain ⟨-, hlc, hla, hlV⟩ := Finset.mem_filter.1 hl3
      refine ⟨hlf, not_lt.1 hla, hlV, ?_⟩
      -- the point `l` lies in the shell
      rcases l.property.1.2.2 with h | h | h
      · have h5 : (l : X) ∈ S.core s' := ⟨h.1, fun h'' ↦ h.2 (by
          obtain ⟨j, hj⟩ := mem_iUnion.1 h''
          exact mem_iUnion.2 ⟨j, hj.1, hss'.trans hj.2.1, hj.2.2⟩)⟩
        exact absurd h5 hlc
      · exact absurd (h.trans_le haa) hla
      · exact h.1
    · intro x hx y hy hxy
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨l₂, hl₂, rfl⟩ := Finset.mem_image.1 hy
      have hlf := (Finset.mem_filter.1 hl).2
      have hlf₂ := (Finset.mem_filter.1 hl₂).2
      have hne' : S.collar i l ≠ S.collar i l₂ := fun h ↦
        hxy ((S.collar i).injOn hlf.1 hlf₂.1 h)
      have h6 := hδ i _ ⟨l, ⟨l.property.1.1, hlf⟩, rfl⟩ _ ⟨l₂, ⟨l₂.property.1.1, hlf₂⟩, rfl⟩ hne'
      linarith
  -- the sum of the three parts
  have : 0 ≤ η / k * r + C₃ :=
    add_nonneg (mul_nonneg (div_pos hη hk0).le hr.le) (le_max_right _ _)
  have h3 : ∑ l ∈ F₃, f l ≤ ENNReal.ofReal (η * r + k * C₃) := by
    refine h34.trans ((Finset.sum_le_sum fun i _ ↦ hend i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have e : (S.numEnds : ℝ) * (K * B * (η / k * r + C₃)) = k * (η / k * r) + k * C₃ := by
      rw [hk]
      ring
    rw [e, ← mul_assoc, mul_div_cancel₀ _ hk0.ne']
  refine hsplit.trans ((add_le_add (add_le_add h1 h2) h3).trans_eq ?_)
  have hkC : 0 ≤ η * r + k * C₃ :=
    add_nonneg (mul_nonneg hη.le hr.le) (mul_nonneg hk0.le (le_max_right _ _))
  rw [← add_mul, ← Nat.cast_add, ← hN₀, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hM0) hkC]
  congr 1
  ring


end FRS.Density
