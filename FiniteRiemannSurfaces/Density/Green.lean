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

/-!
# Two estimates for the Green function of a hyperbolic disc (blueprint M14, part B)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS.Density

open Disc TauCeti

/-- The part of a funnel over a measurable set of the collar is measurable. -/
private theorem measurableSet_funnel_preimage {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [MeasurableSpace X] [BorelSpace X] (S : FiniteSurface X) (i : Fin S.numEnds) {t : ℝ}
    {U : Set ℂ} (hU : MeasurableSet U) : MeasurableSet (S.funnel i t ∩ S.collar i ⁻¹' U) := by
  have h : S.funnel i t ∩ S.collar i ⁻¹' U
      = S.funnel i t ∩ ((S.collar i).source ∩ S.collar i ⁻¹' U) := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, h.1.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  rw [h]
  exact (isOpen_funnel S i t).measurableSet.inter
    (measurableSet_source_inter_preimage (S.collar i) hU)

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
  obtain ⟨B, hB, hAB⟩ := N5 S hS hH hA hti ht1
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hG4 := (G4 S hS hH hA).1
  choose Cb hCb using fun i ↦ hG4 _ (collarBand_subset_carrier S i s₁ h21)
    (isCompact_collarBand S i (h1i i) h21.le)
  obtain ⟨Cc, hCc⟩ := hG4 _ (fun x hx ↦ hx.1 : S.core s₂ ⊆ S.carrier)
    (S.isCompact_core hS h21)
  set G : ℝ≥0 := B * ∑ i, Cb i with hGdef
  set Cs := 2 * Real.pi + (M + 4 * M / (1 - s₂ ^ 2)) * G with hCs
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
  obtain ⟨C₂, hC₂⟩ := A2 S hH hti ht1 hθ0 hθ4
  obtain ⟨C₃, hC₃⟩ := A3 S hH hti ht1 hθ0 hθ4
  set CA := max (max C₂ C₃) 0
  have hCA0 : 0 ≤ CA := le_max_right _ _
  have hC₂A : C₂ ≤ CA := le_max_of_le_left (le_max_left _ _)
  have hC₃A : C₃ ≤ CA := le_max_of_le_left (le_max_right _ _)
  set C' := 3 * CA + a + 2 with hC'
  refine ⟨Cc + k * (C' + 3), fun z hz r hr ↦ ?_⟩
  obtain ⟨hVo, hVS, hVc, hzV⟩ := disc_props S hS hH hz hr
  set V := hypDisc S.carrier z r with hVdef
  set Sh := {w ∈ V | ENNReal.ofReal (r - a) ≤ hypEDist S.carrier z w} with hShdef
  have hShm : MeasurableSet Sh := by
    have h : Sh = V \ hypDisc S.carrier z (r - a) := by
      ext w
      refine ⟨fun h ↦ ⟨h.1, fun h' ↦ not_lt.2 h.2 h'.2⟩, fun h ↦ ⟨h.1, ?_⟩⟩
      exact not_lt.1 fun h' ↦ h.2 ⟨hVS h.1, h'⟩
    rw [h]
    exact hVo.measurableSet.diff (isOpen_hypDisc S.isOpen_carrier hH z _).measurableSet
  -- the shell in one end
  have hend : ∀ i, ∫⁻ w in S.funnel i s₂ ∩ Sh, ENNReal.ofReal (green V z w) ∂A
      ≤ ENNReal.ofReal (B * Cs * (4 * θ * r + C' + 3)) := by
    intro i
    have hL0 : 0 ≤ 4 * θ * r + C' := by
      have := mul_nonneg hθ0.le hr.le
      rw [hC']
      linarith
    have h12 : t < s₂ := h1.trans h2
    have hfun : S.funnel i s₂ ⊆ S.funnel i t := fun x hx ↦ ⟨hx.1, h12.trans hx.2.1, hx.2.2⟩
    obtain ⟨a₀, b, ha₀, hb, hd⟩ : ∃ (a₀ : ℂ) (b : ℝ), ‖a₀‖ < 1 ∧ 0 ≤ b ∧
        ∀ x ∈ S.funnel i t, b + (1 - θ) * dd a₀ (S.collar i x) - CA ≤ dS S z x ∧
          dS S z x ≤ b + (1 + θ) * dd a₀ (S.collar i x) + CA := by
      by_cases hzf : z ∈ S.funnel i t
      · refine ⟨S.collar i z, 0, hzf.2.2, le_rfl, fun x hx ↦ ?_⟩
        obtain ⟨h3, h4⟩ := hC₂ i z hzf x hx
        constructor <;> linarith
      · obtain ⟨b, hb, h⟩ := hC₃ i z ⟨hz, hzf⟩
        refine ⟨0, b, by simp, hb, fun x hx ↦ ?_⟩
        obtain ⟨h3, h4⟩ := h x hx
        constructor <;> linarith
    have hVr : ∀ x ∈ S.funnel i t, x ∈ V → dS S z x < r := fun x _ hx ↦
      dS_lt_of_mem_hypDisc S hH hz hx
    rcases lt_or_ge (r + CA) b with hbr | hbr
    · have h0 : S.funnel i s₂ ∩ Sh = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        have h3 := hVr x (hfun hx.1) hx.2.1
        have h4 := (hd x (hfun hx.1)).1
        have h5 : 0 ≤ (1 - θ) * dd a₀ (S.collar i x) :=
          mul_nonneg (by linarith) (dD_nonneg _ _)
        linarith
      rw [h0, setLIntegral_empty]
      exact zero_le
    set Δr := r - b with hΔr
    set Y₂ := (Δr + CA) / (1 - θ) with hY₂
    set Y₁ := (Δr - a - CA) / (1 + θ) - 2 * Real.log 2 with hY₁
    set L := max 0 (Y₂ - Y₁) with hLdef
    have h1θ : 0 < 1 - θ := by linarith
    have h2θ : 0 < 1 + θ := by linarith
    have hL : L ≤ 4 * θ * r + C' := by
      refine max_le hL0 ?_
      have h3 : Δr / (1 - θ) - Δr / (1 + θ) ≤ 4 * θ * r := by
        have h4 : Δr / (1 - θ) - Δr / (1 + θ) = Δr * (2 * θ / ((1 - θ) * (1 + θ))) := by
          rw [div_sub_div _ _ h1θ.ne' h2θ.ne', mul_div_assoc']
          ring
        have h5 : 0 ≤ 2 * θ / ((1 - θ) * (1 + θ)) :=
          div_nonneg (by linarith) (mul_pos h1θ h2θ).le
        have h6 : 2 * θ / ((1 - θ) * (1 + θ)) ≤ 4 * θ := by
          rw [div_le_iff₀ (mul_pos h1θ h2θ)]
          have : θ * θ ≤ 1 / 4 * (1 / 4) := mul_le_mul hθ4 hθ4 hθ0.le (by norm_num)
          have h7 : 2 ≤ 4 * ((1 - θ) * (1 + θ)) := by linarith
          have := mul_le_mul_of_nonneg_left h7 hθ0.le
          linarith
        rw [h4]
        refine (mul_le_mul_of_nonneg_right (by linarith : Δr ≤ r) h5).trans ?_
        exact (mul_le_mul_of_nonneg_left h6 hr.le).trans_eq (by ring)
      have h8 : CA / (1 - θ) ≤ 2 * CA := by
        rw [div_le_iff₀ h1θ]
        have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - θ) by linarith) hCA0
        linarith
      have h9 : (a + CA) / (1 + θ) ≤ a + CA := div_le_self (by linarith) (by linarith)
      have e : Y₂ - Y₁ = (Δr / (1 - θ) - Δr / (1 + θ)) + CA / (1 - θ) + (a + CA) / (1 + θ)
          + 2 * Real.log 2 := by
        rw [hY₂, hY₁]
        ring
      have := Real.log_two_lt_d9
      rw [e, hC']
      linarith
    set F : Set ℂ := {ζ | s₂ < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩ (S.collar i).symm ⁻¹' Sh
    have hAn : MeasurableSet {ζ : ℂ | s₂ < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet
    have hFm : MeasurableSet F := by
      have htar : {ζ : ℂ | s₂ < ‖ζ‖ ∧ ‖ζ‖ < 1} ⊆ (S.collar i).target := fun ζ hζ ↦
        ann_subset_target S i ⟨(h1i i).trans (h2.trans hζ.1), hζ.2⟩
      have h : F = {ζ : ℂ | s₂ < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩
          ((S.collar i).target ∩ (S.collar i).symm ⁻¹' Sh) := by
        ext ζ
        exact ⟨fun h ↦ ⟨h.1, htar h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
      rw [h]
      exact hAn.inter (measurableSet_inter_preimage_of_continuousOn
        (S.collar i).continuousOn_symm (S.collar i).open_target.measurableSet hShm)
    have hset : S.funnel i s₂ ∩ Sh = S.funnel i t ∩ S.collar i ⁻¹' F := by
      ext x
      constructor
      · intro h
        refine ⟨hfun h.1, ⟨h.1.2.1, h.1.2.2⟩, ?_⟩
        rw [mem_preimage, (S.collar i).left_inv h.1.1]
        exact h.2
      · rintro ⟨h3, h4, h5⟩
        refine ⟨⟨h3.1, h4.1, h4.2⟩, ?_⟩
        rwa [mem_preimage, (S.collar i).left_inv h3.1] at h5
    have hmem : ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 →
        (S.collar i).symm ζ ∈ S.funnel i t ∧ S.collar i ((S.collar i).symm ζ) = ζ := by
      intro ζ h3 h4
      obtain ⟨h5, h6⟩ := collar_symm_mem S i ((hti i).trans h3) h4.le
      exact ⟨⟨h5, by rwa [h6], by rwa [h6]⟩, h6⟩
    have hband : ∫⁻ ζ in {ζ : ℂ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂}, ENNReal.ofReal (gcol S V z i ζ)
        ≤ ENNReal.ofReal G := by
      set Bd := {ζ : ℂ | s₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s₂}
      have hBm : MeasurableSet Bd :=
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)).measurableSet
      have hgm := measurable_gcol S hH hVo hVS hzV i
      have h3 : ∫⁻ ζ in Bd, ENNReal.ofReal (gcol S V z i ζ)
          ≤ ∫⁻ ζ in Bd, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc := by
        have hB1 : Bd ⊆ ball 0 1 := fun ζ hζ ↦ mem_ball_zero_iff.2 (hζ.2.trans_lt h21)
        rw [setLIntegral_areaDisc hBm hB1 hgm.ennreal_ofReal]
        refine setLIntegral_mono' hBm fun ζ hζ ↦ le_mul_of_one_le_left zero_le ?_
        exact ENNReal.one_le_ofReal.2 (one_le_dens (mem_ball_zero_iff.1 (hB1 hζ)))
      have h4 := setLIntegral_gcol_le S i hgm (hti i) hB0 (hAB i).1 hBm
        fun ζ hζ ↦ h1.trans_le hζ.1
      have h5 : ∫⁻ x in S.funnel i t ∩ S.collar i ⁻¹' Bd, ENNReal.ofReal (green V z x) ∂A
          ≤ (Cb i : ℝ≥0∞) := by
        refine le_trans ?_ (hCb i z hz)
        refine le_trans (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
          (green_le_green_all S hH hVo S.isOpen_carrier hVS subset_rfl hzV x))
          (lintegral_mono_set fun x hx ↦ ?_)
        exact ⟨hx.1.1, hx.2.1, hx.2.2⟩
      refine h3.trans (h4.trans ?_)
      rw [ENNReal.ofReal_coe_nnreal, hGdef, ENNReal.coe_mul]
      refine mul_le_mul_right (h5.trans ?_) _
      exact ENNReal.coe_le_coe.2
        (Finset.single_le_sum (f := Cb) (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    have hbar := lintegral_gcol_shell_le S hH hVo hVc hzV i (s₁ := s₁) (s₂ := s₂) (M := M)
      (G := G) (L := L) (Y := Y₂ + 1) (h1i i) h2 h21 (le_max_left _ _) hM0 G.coe_nonneg hM hband
      ha₀ (fun ζ h3 h4 h5 ↦ by
        obtain ⟨h6, h7⟩ := hmem ζ (h1.trans_le h3) h4
        have h8 := hVr _ h6 h5
        have h9 := (hd _ h6).1
        rw [h7] at h9
        rw [add_sub_cancel_right, hY₂, le_div_iff₀ h1θ]
        have h10 := mul_le_mul_of_nonneg_left (yfun_bounds ha₀ h4).2 h1θ.le
        linarith) hFm inter_subset_left (fun ζ h3 _ ↦ by
        obtain ⟨⟨h4, h5⟩, h6⟩ := h3
        obtain ⟨h7, h8⟩ := hmem ζ (h12.trans h4) h5
        have h9 := (hd _ h7).2
        rw [h8] at h9
        have h10 : r - a ≤ dS S z ((S.collar i).symm ζ) := by
          have hfin := (N1 S hH).1 z hz _ (hVS h6.1)
          rcases le_total (r - a) 0 with h | h
          · exact h.trans ENNReal.toReal_nonneg
          exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h6.2
        have h11 : (Δr - a - CA) / (1 + θ) ≤ dd a₀ ζ := by
          rw [div_le_iff₀ h2θ]
          linarith
        have h13 := (yfun_bounds ha₀ h5).1
        have h14 : Y₂ - Y₁ ≤ L := le_max_right _ _
        linarith)
    rw [hset]
    refine (setLIntegral_funnel_le S i (measurable_gcol S hH hVo hVS hzV i) (hti i) (hAB i).2 hFm
      fun ζ hζ ↦ h12.trans hζ.1.1).trans ?_
    refine (mul_le_mul_right hbar _).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul B.coe_nonneg, mul_assoc (B : ℝ)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ B.coe_nonneg)
    exact mul_le_mul_of_nonneg_left (by linarith) hCs0.le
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
  have e : (S.numEnds : ℝ) * (B * Cs * (4 * θ * r + C' + 3))
      = 4 * θ * k * r + k * (C' + 3) := by
    rw [hk]
    ring
  have := mul_le_mul_of_nonneg_right hθk hr.le
  linarith

/-- **B3**. The integral of the Green function of `D(z, r)` over the set where the averaging fails
grows arbitrarily slowly in `r`. -/
theorem B3 {A : Measure X} (hA : IsHypArea S.carrier A) {s a η : ℝ} (hs : s < 1) (ha : 0 < a)
    (hη : 0 < η) :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∫⁻ w in bad S s a r z, ENNReal.ofReal (P S r z w) ∂A ≤ ENNReal.ofReal (η * r + C) := by
  obtain ⟨C₁, hC₁⟩ := (G4 S hS hH hA).1 _ (fun x hx ↦ hx.1 : S.core s ⊆ S.carrier)
    (S.isCompact_core hS hs)
  obtain ⟨C₂, hC₂⟩ := (G4 S hS hH hA).2 a
  obtain ⟨C₃, hC₃⟩ := shell_estimate S hS hH hA a η ha hη
  refine ⟨C₁ + C₂ + max C₃ 0, fun z hz r hr ↦ ?_⟩
  obtain ⟨hVo, hVS, -, hzV⟩ := disc_props S hS hH hz hr
  set V := hypDisc S.carrier z r with hVdef
  set Sh := {w ∈ V | ENNReal.ofReal (r - a) ≤ hypEDist S.carrier z w} with hShdef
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

/-- the sub-mean value over a Euclidean disc centred at `ψᵢ l`, for `P` extended by `0` off `V` -/
theorem B4_mean {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V) (i :
    Fin S.numEnds)
    {l : ℂ} (hl : ‖l‖ < 1) {c : ℝ} (hc : 0 < c) (hsub : ball l (c * (1 - ‖l‖ ^ 2)) ⊆
    {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (hne : ∀ ζ ∈ ball l (c * (1 - ‖l‖ ^ 2)), (S.collar i).symm ζ ≠ z) :
    ENNReal.ofReal (green V z ((S.collar i).symm l)) ≤ ENNReal.ofReal ((1 + 2 * c) ^ 2 / (4 *
    Real.pi * c ^ 2)) *
      ∫⁻ ζ in ball l (c * (1 - ‖l‖ ^ 2)), ENNReal.ofReal (green V z
      ((S.collar i).symm ζ)) ∂areaDisc := by
  have hl1 : 0 < 1 - ‖l‖ ^ 2 := by nlinarith [norm_nonneg l]
  set ρ := c * (1 - ‖l‖ ^ 2) with hρ
  have hρ0 : 0 < ρ := mul_pos hc hl1
  set Q := gcol S V z i with hQ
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
    have h := (G2 S hH hV hVS hz i).2 l x hx.1 (hcb.trans hsub) fun ζ hζ ↦ hne ζ (hcb hζ)
    have hav : Real.circleAverage (green V z ∘ (S.collar i).symm) l x
        = Real.circleAverage Q l x := by
      refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
      rw [abs_of_pos hx.1] at hζ
      exact (hQg ζ (hcb (sphere_subset_closedBall hζ))).symm
    rw [hav, ← hQl, Real.circleAverage_def, smul_eq_mul, inv_mul_eq_div,
      le_div_iff₀ Real.two_pi_pos, mul_comm, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      at h
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    by_cases hi : IntegrableOn (fun θ ↦ Q (circleMap l x θ)) (Ioc 0 (2 * Real.pi))
    · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ hQ0 _)]
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact zero_le
  -- polar coordinates
  have hpolar : ENNReal.ofReal (Real.pi * ρ ^ 2 * Q l) ≤ ∫⁻ ζ in ball l ρ,
      ENNReal.ofReal (Q ζ) := by
    have hint : ∫⁻ x in Ioo 0 ρ, ENNReal.ofReal x = ENNReal.ofReal (ρ ^ 2 / 2) := by
      have hI : IntegrableOn (fun x : ℝ ↦ x) (Ioc 0 ρ) := continuous_id.integrableOn_Ioc
      rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hI
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hx.1.le),
        ← intervalIntegral.integral_of_le hρ0.le]
      simp
    rw [AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap l ρ hQm]
    have h : ENNReal.ofReal (Real.pi * ρ ^ 2 * Q l)
        = ∫⁻ x in Ioo 0 ρ, ENNReal.ofReal x * ENNReal.ofReal (2 * Real.pi * Q l) := by
      rw [lintegral_mul_const _ ENNReal.measurable_ofReal, hint,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [h]
    exact setLIntegral_mono' measurableSet_Ioo fun x hx ↦ mul_le_mul_right (hcirc x hx) _
  -- the area of the disc
  set k := (1 + 2 * c) ^ 2 * (1 - ‖l‖ ^ 2) ^ 2 / 4 with hk
  have hk0 : 0 < k := by positivity
  have hb1 : ball l ρ ⊆ ball 0 1 := fun ζ hζ ↦ mem_ball_zero_iff.2 (hsub hζ).2
  have harea : ∫⁻ ζ in ball l ρ, ENNReal.ofReal (Q ζ)
      ≤ ENNReal.ofReal k * ∫⁻ ζ in ball l ρ, ENNReal.ofReal (Q ζ) ∂areaDisc := by
    rw [setLIntegral_areaDisc measurableSet_ball hb1 hQm, ← lintegral_const_mul' _ _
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
        rcases le_total ‖l‖ ‖ζ‖ with h | h
        · have := pow_le_pow_left₀ (norm_nonneg l) h 2
          linarith
        · have h5 : (‖l‖ - ‖ζ‖) * (‖l‖ + ‖ζ‖) ≤ ρ * 2 :=
            mul_le_mul h3 (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hρ0.le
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
  have htarget : ∫⁻ ζ in ball l ρ, ENNReal.ofReal (Q ζ) ∂areaDisc
      = ∫⁻ ζ in ball l ρ, ENNReal.ofReal (green V z ((S.collar i).symm ζ)) ∂areaDisc :=
    setLIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ by rw [hQg ζ hζ]
  rw [← htarget]
  have h := hpolar.trans harea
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

/-- **B4**. The sum of the values of the Green function of `D(z, r)` at the points of a uniformly
separated set where the averaging fails grows arbitrarily slowly in `r`. -/
theorem B4 {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s a η : ℝ}
    (hs : s < 1)
    (ha : 0 < a) (hη : 0 < η) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∑' l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) ≤
        ENNReal.ofReal (η * r + C) := by
  have hne : (Finset.univ : Finset (Fin S.numEnds)).Nonempty :=
    ⟨⟨0, S.numEnds_pos⟩, Finset.mem_univ _⟩
  obtain ⟨sN, hsN, h4⟩ := N4 S hH one_pos
  obtain ⟨s₀, h₀, h₀1⟩ := exists_between (max_lt hsN
    ((Finset.sup'_lt_iff hne).2 fun i _ ↦ (S.inner_mem i).2 : Finset.univ.sup' hne S.inner < 1))
  obtain ⟨hsN0, hsup⟩ := max_lt_iff.1 h₀
  have h₀i : ∀ i, S.inner i < s₀ := fun i ↦
    (Finset.le_sup' S.inner (Finset.mem_univ i)).trans_lt hsup
  have hs00 : 0 < s₀ := (S.inner_mem ⟨0, S.numEnds_pos⟩).1.trans (h₀i _)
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
  set a' := max a 2 with ha'
  have haa : a ≤ a' := le_max_left _ _
  have ha2 : 2 ≤ a' := le_max_right _ _
  obtain ⟨hcount, hsepc⟩ := A5 S hS hH hΛ hsep
  obtain ⟨δ, hδ0, hδ⟩ := hsepc s' hs'1 h'i
  obtain ⟨Na, hNa⟩ := hcount a'
  set δ' := min (δ / 2) (1 / 4) with hδ'
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by norm_num)
  have hδ'4 : δ' ≤ 1 / 4 := min_le_right _ _
  have hδ'2 : δ' ≤ δ / 2 := min_le_left _ _
  set t := Real.tanh (δ' / 2) with ht
  have ht0 : 0 < t := by
    rw [ht, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
  have ht1 : t < 1 := Real.tanh_lt_one _
  set c := t / (1 + t) with hc
  have hc0 : 0 < c := div_pos ht0 (by linarith)
  have hc2 : c ≤ 1 / 2 := by
    rw [hc, div_le_iff₀ (by linarith)]
    linarith
  have hct : c / (1 - c) = t := by
    have h1 : 1 + t ≠ 0 := by linarith
    have h2 : 1 - c = 1 / (1 + t) := by
      rw [hc]
      field_simp
      ring
    rw [h2, hc]
    field_simp
  set K := (1 + 2 * c) ^ 2 / (4 * Real.pi * c ^ 2) with hK
  have hK0 : 0 < K := by
    have := Real.pi_pos
    positivity
  obtain ⟨A, hA⟩ := S.exists_isHypArea hS
  obtain ⟨B, hB, hAB⟩ := N5 S hS hH hA h₀i h₀1
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  set k : ℝ := S.numEnds * (K * B) with hk
  have hk0 : 0 < k := by
    have : (0 : ℝ) < S.numEnds := by exact_mod_cast S.numEnds_pos
    have : (0 : ℝ) < B := hB0
    positivity
  obtain ⟨Csh, hCsh⟩ := shell_estimate S hS hH hA (a' + 1) (η / k) (by linarith) (div_pos hη hk0)
  set C₃ := max Csh 0 with hC₃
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
  obtain ⟨C₁, hC₁⟩ := G1_bound S hS hH (ε := 1 / 2) (by norm_num)
  set M := max C₁ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  set N₀ := hfin.toFinset.card + Na with hN₀
  refine ⟨N₀ * M + k * C₃, fun z hz r hr ↦ ?_⟩
  obtain ⟨hVo, hVS, -, hzV⟩ := disc_props S hS hH hz hr
  set V := hypDisc S.carrier z r with hVdef
  set Sh := {w ∈ V | ENNReal.ofReal (r - (a' + 1)) ≤ hypEDist S.carrier z w} with hShdef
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
    · rw [if_pos h1]
      exact le_add_right (le_add_right le_rfl)
    by_cases h2 : dS S z l < a'
    · rw [if_neg h1, if_pos (show l.val ∉ S.core s' ∧ dS S z l < a' from ⟨h1, h2⟩)]
      exact le_add_right (le_add_left le_rfl)
    by_cases h3 : l.val ∈ V
    · rw [if_pos (show l.val ∉ S.core s' ∧ ¬dS S z l < a' ∧ l.val ∈ V from ⟨h1, h2, h3⟩)]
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
    exact ⟨l.property.1.1, mem_hypDisc_of_dS_lt S hH hz (hΛ l.property.1.1) (Finset.mem_filter.1 hl).2.2⟩
  -- the points of the shell, end by end
  set F₄ := fun i ↦ F₃.filter (fun l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}) ↦
    l.val ∈ S.funnel i s') with hF₄
  have h34 : ∑ l ∈ F₃, f l ≤ ∑ i, ∑ l ∈ F₄ i, f l := by
    simp only [hF₄, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    obtain ⟨-, hlc, -, hlV⟩ := Finset.mem_filter.1 hl
    obtain ⟨i, hi⟩ : ∃ i, l.val ∈ S.funnel i s' := by
      by_contra h
      exact hlc ⟨hΛ l.property.1.1, fun h' ↦ h (mem_iUnion.1 h')⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    rw [if_pos hi]
  have hend : ∀ i, ∑ l ∈ F₄ i, f l ≤ ENNReal.ofReal (K * B * (η / k * r + C₃)) := by
    intro i
    set lam : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}) → ℂ := fun l ↦ S.collar i l with hlam
    set D : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}) → Set ℂ :=
      fun l ↦ ball (lam l) (c * (1 - ‖lam l‖ ^ 2)) with hD
    have hmem : ∀ l ∈ F₄ i, l.val ∈ S.funnel i s' ∧ a' ≤ dS S z l ∧ l.val ∈ V := by
      intro l hl
      obtain ⟨hl3, hlf⟩ := Finset.mem_filter.1 hl
      obtain ⟨-, -, h2, h3⟩ := Finset.mem_filter.1 hl3
      exact ⟨hlf, not_lt.1 h2, h3⟩
    -- the geometry of one ball
    have hball : ∀ l ∈ F₄ i, ∀ ζ ∈ D l, (s₀ < ‖ζ‖ ∧ ‖ζ‖ < 1) ∧ dd (lam l) ζ < δ' ∧
        (S.collar i).symm ζ ∈ S.funnel i s₀ ∧
        r - (a' + 1) ≤ dS S z ((S.collar i).symm ζ) ∧ (S.collar i).symm ζ ≠ z := by
      intro l hl ζ hζ
      obtain ⟨hlf, hla, -⟩ := hmem l hl
      have hlam1 : ‖lam l‖ < 1 := hlf.2.2
      have hlams : s' < ‖lam l‖ := hlf.2.1
      set q := 1 - ‖lam l‖ ^ 2 with hq
      have hq0 : 0 < q := by rw [hq]; nlinarith [norm_nonneg (lam l)]
      have hd : ‖ζ - lam l‖ < c * q := mem_ball_iff_norm.1 hζ
      have hcq : c * q ≤ q / 2 :=
        (mul_le_mul_of_nonneg_right hc2 hq0.le).trans_eq (by ring)
      have hζ0 : s₀ < ‖ζ‖ := by
        have h3 := norm_sub_norm_le (lam l) ζ
        rw [norm_sub_rev] at h3
        have h4 : s' ^ 2 ≤ ‖lam l‖ ^ 2 := pow_le_pow_left₀ (hs00.trans hs0').le hlams.le 2
        linarith
      have hζ1 : ‖ζ‖ < 1 := by
        have h3 := norm_sub_norm_le ζ (lam l)
        have h4 : 0 < (1 - ‖lam l‖) ^ 2 := pow_pos (by linarith) 2
        have e : 1 - (‖lam l‖ + q / 2) = (1 - ‖lam l‖) ^ 2 / 2 := by rw [hq]; ring
        linarith
      have hp : pseudoHyperbolicExpr ζ (lam l) < t := by
        have hw : q - ‖ζ - lam l‖ ≤ ‖1 - conj (lam l) * ζ‖ := by
          have h3 : 1 - conj (lam l) * ζ
              = (q : ℂ) - conj (lam l) * (ζ - lam l) := by
            rw [hq]
            push_cast
            rw [← Complex.conj_mul']
            ring
          have h4 := norm_sub_norm_le (q : ℂ) (conj (lam l) * (ζ - lam l))
          rw [← h3, Complex.norm_real, Real.norm_of_nonneg hq0.le, norm_mul,
            Complex.norm_conj] at h4
          have h5 := mul_le_of_le_one_left (norm_nonneg (ζ - lam l)) hlam1.le
          linarith
        have h1c : 0 < 1 - c := by linarith
        have hw0 : 0 < ‖1 - conj (lam l) * ζ‖ :=
          norm_pos_iff.2 (one_sub_conj_mul_ne_zero hlam1 hζ1)
        rw [pseudoHyperbolicExpr_def, norm_div, div_lt_iff₀ hw0, ← hct, div_mul_eq_mul_div,
          lt_div_iff₀ h1c]
        have h6 : (1 - c) * q ≤ ‖1 - conj (lam l) * ζ‖ := by linarith
        have h7 := mul_lt_mul_of_pos_right hd h1c
        have h8 := mul_le_mul_of_nonneg_left h6 hc0.le
        linarith
      have hdd : dd (lam l) ζ < δ' := (dd_lt_iff hlam1 hζ1 δ').2 hp
      obtain ⟨hw1, hw2⟩ := collar_symm_mem S i ((h₀i i).trans hζ0) hζ1.le
      set w := (S.collar i).symm ζ
      have hwf : w ∈ S.funnel i s₀ := ⟨hw1, by rwa [hw2], by rwa [hw2]⟩
      have hlf0 : l.val ∈ S.funnel i s₀ := ⟨hlf.1, hs0'.trans hlams, hlam1⟩
      have hlfN : l.val ∈ S.funnel i sN := ⟨hlf.1, hsN0.trans hlf0.2.1, hlam1⟩
      have hwfN : w ∈ S.funnel i sN := ⟨hw1, hsN0.trans hwf.2.1, hwf.2.2⟩
      have hdS := (h4 i l hlfN w hwfN (Or.inr (by rw [hw2]; change dd (lam l) ζ ≤ 1; linarith))).2
      rw [hw2] at hdS
      change dS S l w ≤ (1 + 1) * dd (lam l) ζ at hdS
      have hlS := hΛ l.property.1.1
      have hwS := funnel_subset_carrier S i s₀ hwf
      have hmet := dS_metric S hH
      have htri := hmet.2.2.2 z hz w hwS l hlS
      rw [hmet.2.1 w l] at htri
      have hfar : dS S z l - 1 / 2 ≤ dS S z w := by linarith
      -- the point `l` lies in the shell
      have hshell : r - a ≤ dS S z l := by
        rcases l.property.1.2.2 with h | h | h
        · have h5 : l.val ∈ S.core s' := ⟨h.1, fun h'' ↦ h.2 (by
            obtain ⟨j, hj⟩ := mem_iUnion.1 h''
            exact mem_iUnion.2 ⟨j, hj.1, hss'.trans hj.2.1, hj.2.2⟩)⟩
          exact absurd h5 (Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).2.1
        · exact absurd (h.trans_le haa) (not_lt.2 hla)
        · exact h.1
      refine ⟨⟨hζ0, hζ1⟩, hdd, hwf, by linarith, fun h ↦ ?_⟩
      rw [h, hmet.1] at hfar
      linarith
    have hDa : ∀ l ∈ F₄ i, D l ⊆ ann S i := fun l hl ζ hζ ↦
      ⟨(h₀i i).trans (hball l hl ζ hζ).1.1, (hball l hl ζ hζ).1.2⟩
    have hmv : ∀ l ∈ F₄ i, f l ≤ ENNReal.ofReal K *
        ∫⁻ ζ in D l, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc := by
      intro l hl
      obtain ⟨hlf, -, -⟩ := hmem l hl
      have h := B4_mean S hS hH hVo hVS hzV i (l := lam l) (c := c) hlf.2.2 hc0 (hDa l hl)
        fun ζ hζ ↦ (hball l hl ζ hζ).2.2.2.2
      have hback : (S.collar i).symm (lam l) = l := (S.collar i).left_inv hlf.1
      rw [hback] at h
      refine h.trans_eq (congrArg _ (setLIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_))
      have e : gcol S V z i ζ = green V z ((S.collar i).symm ζ) :=
        indicator_of_mem (hDa l hl hζ) _
      rw [e]
    have hdisj : (F₄ i : Set _).PairwiseDisjoint D := by
      intro l hl l₂ hl₂ hll
      refine disjoint_left.2 fun ζ hζ hζ₂ ↦ ?_
      obtain ⟨hlf, -, -⟩ := hmem l hl
      obtain ⟨hlf₂, -, -⟩ := hmem l₂ hl₂
      have h3 := hball l hl ζ hζ
      have h5 := (hball l₂ hl₂ ζ hζ₂).2.1
      have hne' : lam l ≠ lam l₂ := fun h ↦
        hll (Subtype.ext ((S.collar i).injOn hlf.1 hlf₂.1 h))
      have h6 := hδ i (lam l) ⟨l, ⟨l.property.1.1, hlf⟩, rfl⟩ (lam l₂) ⟨l₂, ⟨l₂.property.1.1, hlf₂⟩, rfl⟩ hne'
      have h7 := dD_triangle (a := lam l) (b := ζ) (c := lam l₂) hlf.2.2 h3.1.2 hlf₂.2.2
      rw [dD_comm ζ (lam l₂)] at h7
      linarith [h3.2.1]
    have hgm := measurable_gcol S hH hVo hVS hzV i
    set U := ⋃ l ∈ F₄ i, D l with hU
    have hUm : MeasurableSet U :=
      Finset.measurableSet_biUnion _ fun l _ ↦ measurableSet_ball
    have hUs : U ⊆ {ζ | s₀ < ‖ζ‖} := iUnion₂_subset fun l hl ζ hζ ↦ (hball l hl ζ hζ).1.1
    have hint : ∫⁻ x in S.funnel i s₀ ∩ S.collar i ⁻¹' U, ENNReal.ofReal (green V z x) ∂A
        ≤ ∫⁻ x in Sh, ENNReal.ofReal (green V z x) ∂A := by
      have hShm : MeasurableSet Sh := by
        have h : Sh = V \ hypDisc S.carrier z (r - (a' + 1)) := by
          ext w
          refine ⟨fun h ↦ ⟨h.1, fun h' ↦ not_lt.2 h.2 h'.2⟩, fun h ↦ ⟨h.1, ?_⟩⟩
          exact not_lt.1 fun h' ↦ h.2 ⟨hVS h.1, h'⟩
        rw [h]
        exact hVo.measurableSet.diff (isOpen_hypDisc S.isOpen_carrier hH z _).measurableSet
      rw [← lintegral_indicator hShm]
      refine (setLIntegral_mono' (measurableSet_funnel_preimage S i hUm) fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      by_cases hxV : x ∈ V
      swap
      · rw [green_eq_zero hxV, ENNReal.ofReal_zero]
        exact zero_le
      obtain ⟨l, hl, hxD⟩ := mem_iUnion₂.1 hx.2
      have h3 := (hball l hl _ hxD).2.2.2.1
      rw [(S.collar i).left_inv hx.1.1] at h3
      have hxS : x ∈ Sh :=
        ⟨hxV, (ENNReal.ofReal_le_ofReal h3).trans ENNReal.ofReal_toReal_le⟩
      rw [indicator_of_mem hxS]
    have hsum : ∑ l ∈ F₄ i, ∫⁻ ζ in D l, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc
        = ∫⁻ ζ in U, ENNReal.ofReal (gcol S V z i ζ) ∂areaDisc :=
      (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball) _).symm
    have htr := setLIntegral_gcol_le S i hgm (h₀i i) hB0 (hAB i).1 hUm hUs
    have hsh : ∫⁻ x in Sh, ENNReal.ofReal (green V z x) ∂A ≤ ENNReal.ofReal (η / k * r + C₃) :=
      (hCsh z hz r hr).trans (ENNReal.ofReal_le_ofReal
        (by have := le_max_left Csh 0; rw [hC₃]; linarith))
    refine (Finset.sum_le_sum hmv).trans ?_
    rw [← Finset.mul_sum, hsum]
    refine (mul_le_mul_right (htr.trans (mul_le_mul_right (hint.trans hsh) _)) _).trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul B.coe_nonneg,
      ← ENNReal.ofReal_mul hK0.le, mul_assoc]
  -- the sum of the three parts
  have hb : 0 ≤ η / k * r + C₃ :=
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
