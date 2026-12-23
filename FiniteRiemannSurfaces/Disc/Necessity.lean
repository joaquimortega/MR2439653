/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.NecessityLocal
public import FiniteRiemannSurfaces.Disc.NecessityJensen

/-!
# Interpolation in the disc: the density condition is necessary (blueprint M13, part D)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

/-- One step of the iteration of D3: data on the moved points are interpolated up to an error
with at most half of their norm. -/
private theorem exists_approx (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) : ∃ η₀ > (0 : ℝ),
    ∃ K' : ℝ≥0, η₀ ≤ δ / 4 ∧ η₀ ≤ 1 / 8 ∧
    ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ K →
      ∀ Λ₁ ⊆ Λ, ∀ e : ℂ → ℂ, (∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ η₀) → InjOn e Λ₁ →
        ∀ w : ℂ → ℂ, eLpNorm (wt φ w) p (cnt1 (e '' Λ₁)) < ∞ → ∃ f, MemP p φ f ∧
          eLpNorm (wt φ f) p dm1 ≤ K' * eLpNorm (wt φ w) p (cnt1 (e '' Λ₁)) ∧
          eLpNorm (wt φ (w - f)) p (cnt1 (e '' Λ₁)) ≤
            2⁻¹ * eLpNorm (wt φ w) p (cnt1 (e '' Λ₁)) := by
  obtain ⟨A, hA⟩ := exists_local_phase C 1
  obtain ⟨C_o, hosc⟩ := exists_osc_le_eLpNorm A
  set N₀ : ℝ := max 1 (pack δ (1 / 2))
  have : 1 ≤ N₀ := le_max_left _ _
  set C' : ℝ≥0 := (3 * Real.exp (2 * A)).toNNReal with hC'
  set D : ℝ≥0 := (3 * Real.exp A).toNNReal * N₀.toNNReal * C_o with hD
  set η₀ : ℝ := min (min (δ / 4) (1 / 8)) (1 / (2 * (D * (K * C') + 1)))
  have hη₀0 : 0 < η₀ := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
  have hη₀δ : η₀ ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀8 : η₀ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨η₀, hη₀0, K * C', hη₀δ, hη₀8, fun c φ μ h Λ hΛ p hp hi Λ₁ hΛ₁ e he hinj w hw ↦ ?_⟩
  set Γ := e '' Λ₁
  have hΛc : Λ.Countable := (hΛ.locFin hδ).countable
  have hΓ𝔻 : Γ ⊆ 𝔻 := image_subset_iff.2 fun l hl ↦ (he l hl).1
  have hΓc : Γ.Countable := (hΛc.mono hΛ₁).image e
  have hΛ𝔻 := hΛ.1
  have hH : ∀ a, ∃ H : ℂ → ℂ, a ∈ 𝔻 → DifferentiableOn ℂ H (𝔻 ∩ {z | dd z a < 1}) ∧
      ∀ z ∈ 𝔻, dd z a < 1 → |(H z).re - φ z| ≤ A := by
    intro a
    by_cases ha : a ∈ 𝔻
    · obtain ⟨H, hH⟩ := hA c φ μ h a ha
      exact ⟨H, fun _ ↦ hH⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose H hH using hH
  have hself : ∀ l ∈ 𝔻, dd l l < 1 := fun l _ ↦ by
    rw [dd_eq_artanh, discInvolution_self, norm_zero, Real.artanh_zero, mul_zero]
    exact one_pos
  have hdd : ∀ l ∈ Λ₁, dd (e l) l < 1 := fun l hl ↦
    (he l hl).2.trans_lt (hη₀8.trans_lt (by norm_num))
  have hcomp : ∀ l ∈ Λ₁, 1 - ‖l‖ ^ 2 ≤ 3 * (1 - ‖e l‖ ^ 2) ∧
      1 - ‖e l‖ ^ 2 ≤ 3 * (1 - ‖l‖ ^ 2) := by
    intro l hl
    have h1 := norm_discInvolution_le_dd (he l hl).1 (hΛ𝔻 (hΛ₁ hl))
    have h2 := (he l hl).2
    have h3 := one_sub_sq_le_three_mul (hΛ𝔻 (hΛ₁ hl)) (he l hl).1 (by linarith)
    exact ⟨h3.2, h3.1⟩
  -- the data on `Λ`
  set v : ℂ → ℂ := Λ₁.indicator fun l ↦ w (e l) * exp (H l l - H l (e l)) with hv
  have hvn : eLpNorm (wt φ v) p (cnt1 Λ) ≤ C' * eLpNorm (wt φ w) p (cnt1 Γ) := by
    have h1 := eLpNorm_cnt1_le_of_map hΛc hΓ𝔻 hΓc e (wt φ v) (wt φ w) (M := 3)
      (B := Real.exp (2 * A)) (by norm_num) (p := p) (fun x _ hx0 ↦ by
        have hx : x ∈ Λ₁ := by
          by_contra hx
          exact hx0 (by simp [wt, hv, indicator_of_notMem hx])
        refine ⟨mem_image_of_mem e hx, (hcomp x hx).1, ?_⟩
        have hx𝔻 := hΛ𝔻 (hΛ₁ hx)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), norm_wt,
          norm_wt, hv, indicator_of_mem hx]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := (abs_le.1 ((hH x hx𝔻).2 x hx𝔻 (hself x hx𝔻))).2
        have h3 := (abs_le.1 ((hH x hx𝔻).2 (e x) (he x hx).1 (hdd x hx))).1
        rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp _),
          ← Real.exp_add, Complex.sub_re]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _))
      (hinj.mono fun x hx ↦ by
        by_contra h
        exact hx.2 (by simp [wt, hv, indicator_of_notMem h])) hp
    refine h1.trans_eq ?_
    congr 1
    rw [← ENNReal.ofReal_mul (by norm_num), hC']
    rfl
  obtain ⟨f, hf, hfv, hfn⟩ := hi v (hvn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hw))
  have hfn' : eLpNorm (wt φ f) p dm1 ≤ (K * C' : ℝ≥0) * eLpNorm (wt φ w) p (cnt1 Γ) := by
    rw [ENNReal.coe_mul, mul_assoc]
    exact hfn.trans (mul_le_mul_right hvn _)
  refine ⟨f, hf, hfn', ?_⟩
  -- the error
  set a : ℂ → ℂ := Λ₁.indicator fun l ↦ f (e l) * exp (-H l (e l)) - f l * exp (-H l l) with ha
  have han : eLpNorm a p (cnt1 Λ) ≤ ENNReal.ofReal N₀ * (C_o * ENNReal.ofReal η₀) *
      eLpNorm (wt φ f) p dm1 := by
    have h1 := eLpNorm_cnt1_le_of_local hδ hΛ hp a (wt φ f) (C_o * ENNReal.ofReal η₀)
      fun l hl ↦ by
        by_cases hl1 : l ∈ Λ₁
        swap
        · simp [ha, indicator_of_notMem hl1]
        have hl𝔻 := hΛ𝔻 hl
        rw [ha, indicator_of_mem hl1]
        exact hosc φ l hl𝔻 (H l) (hH l hl𝔻).1 (hH l hl𝔻).2 p hp f
          (hf.1.mono inter_subset_left) η₀ hη₀8 (e l) (he l hl1).1 (he l hl1).2
    refine h1.trans (mul_le_mul_right ?_ _)
    have hU : MeasurableSet (𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2}) := by
      have e : 𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2} = ⋃ l ∈ Λ, 𝔻 ∩ {z | dd z l < 1 / 2} := by
        ext z
        simp
      rw [e]
      exact MeasurableSet.biUnion hΛc fun l hl ↦ measurableSet_disc_dd (hΛ𝔻 hl) _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  set g := Function.invFunOn e Λ₁
  have hgm : ∀ y ∈ Γ, g y ∈ Λ₁ ∧ e (g y) = y := fun y hy ↦
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hEn : eLpNorm (wt φ (w - f)) p (cnt1 Γ) ≤
      ((3 * Real.exp A).toNNReal : ℝ≥0∞) * eLpNorm a p (cnt1 Λ) := by
    have h1 := eLpNorm_cnt1_le_of_map hΓc hΛ𝔻 hΛc g (wt φ (w - f)) a (M := 3)
      (B := Real.exp A) (by norm_num) (p := p) (fun y hy _ ↦ by
        obtain ⟨hl, hle⟩ := hgm y hy
        set l := g y
        have hl𝔻 := hΛ𝔻 (hΛ₁ hl)
        refine ⟨hΛ₁ hl, hle ▸ (hcomp l hl).2, ?_⟩
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), norm_wt,
          ha, indicator_of_mem hl, ← hle]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := (abs_le.1 ((hH l hl𝔻).2 (e l) (he l hl).1 (hdd l hl))).2
        have hfl : f l = w (e l) * exp (H l l - H l (e l)) := by
          rw [hfv l (hΛ₁ hl), hv, indicator_of_mem hl]
        have e1 : f l * exp (-H l l) = w (e l) * exp (-H l (e l)) := by
          rw [hfl, mul_assoc, ← Complex.exp_add]
          ring_nf
        have e2 : ‖f (e l) * exp (-H l (e l)) - f l * exp (-H l l)‖ =
            ‖(w - f) (e l)‖ * Real.exp (-(H l (e l)).re) := by
          rw [e1, ← sub_mul, norm_mul, Complex.norm_exp, Complex.neg_re, Pi.sub_apply,
            norm_sub_rev]
        rw [e2, mul_left_comm, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _))
      (fun y hy z hz hyz ↦ by
        rw [← (hgm y hy.1).2, ← (hgm z hz.1).2, hyz]) hp
    refine h1.trans_eq ?_
    congr 1
    rw [← ENNReal.ofReal_mul (by norm_num)]
    rfl
  have hsmall : D * ENNReal.ofReal η₀ * (K * C' : ℝ≥0) ≤ (2⁻¹ : ℝ≥0∞) := by
    have h1 : (D : ℝ) * η₀ * (K * C' : ℝ≥0) ≤ 2⁻¹ := by
      have h2 : η₀ ≤ 1 / (2 * (D * (K * C') + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      push_cast
      nlinarith [hη₀0]
    have h3 := ENNReal.ofReal_le_ofReal h1
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul D.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat] at h3
  calc eLpNorm (wt φ (w - f)) p (cnt1 Γ)
      ≤ ((3 * Real.exp A).toNNReal : ℝ≥0∞) * (ENNReal.ofReal N₀ * (C_o * ENNReal.ofReal η₀) *
          ((K * C' : ℝ≥0) * eLpNorm (wt φ w) p (cnt1 Γ))) :=
        hEn.trans (mul_le_mul_right (han.trans (mul_le_mul_right hfn' _)) _)
    _ = D * ENNReal.ofReal η₀ * (K * C' : ℝ≥0) * eLpNorm (wt φ w) p (cnt1 Γ) := by
        rw [hD]
        simp only [ENNReal.coe_mul, ENNReal.ofReal]
        ring
    _ ≤ 2⁻¹ * eLpNorm (wt φ w) p (cnt1 Γ) := mul_le_mul_left hsmall _

/-- Stability of interpolation under a small motion of the points. -/
theorem exists_interpWith_of_dd_le (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) : ∃ η₀ > (0 : ℝ),
    ∃ K' : ℝ≥0, η₀ ≤ δ / 4 ∧
    η₀ ≤ 1 / 8 ∧
    ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ K →
      ∀ Λ₁ ⊆ Λ, ∀ e : ℂ → ℂ, (∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ η₀) →
        InjOn e Λ₁ ∧ IsInterpWith p φ (e '' Λ₁) K' := by
  obtain ⟨η₀, hη₀, K₁, hδ4, h8, hstep⟩ := exists_approx C hδ K
  obtain ⟨C_D, hD⟩ := exists_value_le_eLpNorm C
  refine ⟨η₀, hη₀, 2 * K₁, hδ4, h8, fun c φ μ h Λ hΛ p hp hi Λ₁ hΛ₁ e he ↦ ?_⟩
  have hinj : InjOn e Λ₁ := by
    intro a ha b hb hab
    by_contra hne
    have h1 := hΛ.2 a (hΛ₁ ha) b (hΛ₁ hb) hne
    have h2 := TauCeti.hyperbolicDist_triangle (hΛ.1 (hΛ₁ ha)) (hΛ.1 (hΛ₁ hb))
      (he a ha).1
    have h3 := (he a ha).2
    have h4 := (he b hb).2
    rw [dd, TauCeti.hyperbolicDist_comm] at h3
    rw [← hab, dd] at h4
    rw [dd] at h1
    linarith
  refine ⟨hinj, fun v hv ↦ ?_⟩
  set Γ := e '' Λ₁
  have hΓ𝔻 : Γ ⊆ 𝔻 := image_subset_iff.2 fun l hl ↦ (he l hl).1
  have hΓc : Γ.Countable := (((hΛ.locFin hδ).countable).mono hΛ₁).image e
  have hφ := h.weight.continuousOn
  set N : (ℂ → ℂ) → ℝ≥0∞ := fun w ↦ eLpNorm (wt φ w) p (cnt1 Γ) with hN
  change N v < ∞ at hv
  have hF : ∀ w, ∃ f, N w < ∞ → MemP p φ f ∧ eLpNorm (wt φ f) p dm1 ≤ K₁ * N w ∧
      N (w - f) ≤ 2⁻¹ * N w := by
    intro w
    by_cases hw : N w < ∞
    · obtain ⟨f, hf⟩ := hstep c φ μ h Λ hΛ p hp hi Λ₁ hΛ₁ e he hinj w hw
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose F hF using hF
  set w : ℕ → ℂ → ℂ := fun n ↦ (fun u ↦ u - F u)^[n] v
  have hw0 : w 0 = v := rfl
  have hws : ∀ n, w (n + 1) = w n - F (w n) := fun n ↦
    Function.iterate_succ_apply' (fun u ↦ u - F u) n v
  have hwn : ∀ n, N (w n) ≤ 2⁻¹ ^ n * N v := by
    intro n
    induction n with
    | zero => simp [hw0]
    | succ n ih =>
      have h1 : N (w n) < ∞ := ih.trans_lt (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top (by norm_num)) hv)
      rw [hws, pow_succ', mul_assoc]
      exact (hF (w n) h1).2.2.trans (mul_le_mul_right ih _)
  have hwfin : ∀ n, N (w n) < ∞ := fun n ↦
    (hwn n).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) hv)
  set f : ℕ → ℂ → ℂ := fun n ↦ F (w n) with hf
  have hfm : ∀ n, MemP p φ (f n) := fun n ↦ (hF (w n) (hwfin n)).1
  have hfn : ∀ n, eLpNorm (wt φ (f n)) p dm1 ≤ (K₁ * N v) * 2⁻¹ ^ n := by
    intro n
    refine (hF (w n) (hwfin n)).2.1.trans ?_
    rw [mul_assoc, mul_comm (N v)]
    exact mul_le_mul_right (hwn n) _
  have hsum : ∑' n, (K₁ * N v) * (2⁻¹ : ℝ≥0∞) ^ n = (2 * K₁ : ℝ≥0) * N v := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.coe_mul, ENNReal.coe_ofNat]
    ring
  have htot : ((2 * K₁ : ℝ≥0) : ℝ≥0∞) * N v ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hv).ne
  -- the series converges, uniformly on the smaller discs
  set b : ℕ → ℝ := fun n ↦ ((K₁ * N v) * 2⁻¹ ^ n).toReal with hb
  have hbfin : ∀ n, (K₁ * N v) * (2⁻¹ : ℝ≥0∞) ^ n ≠ ∞ := fun n ↦
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hv)
      (ENNReal.pow_lt_top (by norm_num))).ne
  have hbs : Summable b := ENNReal.summable_toReal (hsum ▸ htot)
  have hbound : ∀ r < (1 : ℝ), ∃ M : ℝ, ∀ n, ∀ z ∈ ball (0 : ℂ) r, ‖f n z‖ ≤ M * b n := by
    intro r hr
    rcases le_or_gt r 0 with hr0 | hr0
    · exact ⟨0, fun n z hz ↦ absurd hz (by simp [ball_eq_empty.2 hr0])⟩
    have hsub : closedBall (0 : ℂ) r ⊆ 𝔻 := closedBall_subset_ball hr
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).bddAbove_image
      (Real.continuous_exp.comp_continuousOn (hφ.mono hsub))
    have hr2 : 0 < 1 - r ^ 2 := by nlinarith
    refine ⟨M * (1 - r ^ 2)⁻¹ * C_D, fun n z hz ↦ ?_⟩
    have hzr := mem_ball_zero_iff.1 hz
    have hz𝔻 : z ∈ 𝔻 := hsub (ball_subset_closedBall hz)
    have hzpos := one_sub_sq_pos hz𝔻
    have h1 := hD c φ μ h z hz𝔻 p hp (f n) ((hfm n).1.mono inter_subset_left)
    have h2 := h1.trans (mul_le_mul_right ((eLpNorm_mono_measure (ν :=
      dm1.restrict (𝔻 ∩ {v | dd v z < 1 / 2})) _ Measure.restrict_le_self
      |> (eLpNorm_indicator_eq_eLpNorm_restrict
        (measurableSet_disc_dd hz𝔻 _).nullMeasurableSet).trans_le).trans
      (hfn n)) _)
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hbfin n)) h2
    have hs : 0 < (1 - ‖z‖ ^ 2) ^ (p.toReal)⁻¹ := Real.rpow_pos_of_pos hzpos _
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, toReal_eNorm,
      norm_wt, ENNReal.coe_toReal] at h3
    have h4 : 1 - r ^ 2 ≤ (1 - ‖z‖ ^ 2) ^ (p.toReal)⁻¹ := by
      have h5 : 1 - r ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg z) hzr.le 2
        linarith
      have h6 : (p.toReal)⁻¹ ≤ 1 := by
        rcases eq_or_ne p ∞ with rfl | hpt
        · simp
        exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
      refine h5.trans ?_
      conv_lhs => rw [← Real.rpow_one (1 - ‖z‖ ^ 2)]
      exact Real.rpow_le_rpow_of_exponent_ge hzpos (sub_le_self _ (sq_nonneg _)) h6
    have h7 : Real.exp (φ z) ≤ M := hM ⟨z, ball_subset_closedBall hz, rfl⟩
    have hM0 : 0 ≤ M := (Real.exp_pos _).le.trans h7
    have h8 : (1 - r ^ 2) * (‖f n z‖ * Real.exp (-φ z)) ≤ C_D * b n :=
      (mul_le_mul_of_nonneg_right h4 (by positivity)).trans h3
    have e : ‖f n z‖ = Real.exp (φ z) * (1 - r ^ 2)⁻¹ *
        ((1 - r ^ 2) * (‖f n z‖ * Real.exp (-φ z))) := by
      rw [Real.exp_neg]
      field_simp
    rw [e]
    calc Real.exp (φ z) * (1 - r ^ 2)⁻¹ * ((1 - r ^ 2) * (‖f n z‖ * Real.exp (-φ z)))
        ≤ M * (1 - r ^ 2)⁻¹ * (C_D * b n) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h7 (inv_nonneg.2 hr2.le)) h8
            (mul_nonneg hr2.le (by positivity)) (mul_nonneg hM0 (inv_nonneg.2 hr2.le))
      _ = M * (1 - r ^ 2)⁻¹ * C_D * b n := by ring
  have hsz : ∀ z ∈ 𝔻, Summable fun n ↦ f n z := by
    intro z hz
    obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_zero_iff.1 hz)
    obtain ⟨M, hM⟩ := hbound r hr2
    exact Summable.of_norm_bounded (hbs.mul_left M) fun n ↦ hM n z (mem_ball_zero_iff.2 hr1)
  set g : ℂ → ℂ := fun z ↦ ∑' n, f n z
  have hgd : DifferentiableOn ℂ g 𝔻 := by
    intro z hz
    obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_zero_iff.1 hz)
    obtain ⟨M, hM⟩ := hbound r hr2
    have h1 := differentiableOn_tsum_of_summable_norm (hbs.mul_left M)
      (fun n ↦ (hfm n).1.mono (ball_subset_ball hr2.le)) isOpen_ball hM
    exact (h1.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hr1))).differentiableWithinAt
  -- the norm
  have hm : ∀ u : ℂ → ℂ, ContinuousOn u 𝔻 → AEStronglyMeasurable (wt φ u) dm1 := fun u hu ↦
    ((continuousOn_wt hφ hu).aestronglyMeasurable measurableSet_ball).mono_ac
      dm1_absolutelyContinuous
  have hgn : eLpNorm (wt φ g) p dm1 ≤ (2 * K₁ : ℝ≥0) * N v := by
    set S : ℕ → ℂ → ℂ := fun n ↦ ∑ k ∈ Finset.range n, wt φ (f k) with hS
    have hSm : ∀ n, AEStronglyMeasurable (S n) dm1 := fun n ↦
      Finset.aestronglyMeasurable_sum _ fun k _ ↦ hm _ (hfm k).1.continuousOn
    have hlim : ∀ᵐ z ∂dm1, Tendsto (fun n ↦ S n z) atTop (𝓝 (wt φ g z)) := by
      refine Eventually.mono (dm1_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_ball))
        fun z hz ↦ ?_
      have h1 := ((hsz z hz).hasSum.mul_right (Real.exp (-φ z) : ℂ)).tendsto_sum_nat
      simpa only [hS, Finset.sum_apply, wt] using h1
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hSm _ (hm _ hgd.continuousOn) hlim).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_))
    rw [← hsum]
    refine (eLpNorm_sum_le hp).trans ?_
    exact (Finset.sum_le_sum fun k _ ↦ hfn k).trans (sum_le_tsum _)
  refine ⟨g, ⟨hgd, hgn.trans_lt (lt_top_iff_ne_top.2 htot)⟩, fun γ hγ ↦ ?_, hgn⟩
  -- the values
  have hγ𝔻 := hΓ𝔻 hγ
  have hpart : ∀ n, ∑ k ∈ Finset.range n, f k γ = v γ - w n γ := by
    intro n
    induction n with
    | zero => simp [hw0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hws, Pi.sub_apply]
      simp only [hf]
      ring
  have hwγ : Tendsto (fun n ↦ w n γ) atTop (𝓝 0) := by
    set s : ℝ := (1 - ‖γ‖ ^ 2) ^ (p.toReal)⁻¹ with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos (one_sub_sq_pos hγ𝔻) _
    have h1 : ∀ n, ‖w n γ‖ ≤ (2⁻¹ : ℝ) ^ n * (N v).toReal * (s⁻¹ * Real.exp (φ γ)) := by
      intro n
      have h2 := (enorm_le_eLpNorm_cnt1 hΓ𝔻 hΓc (wt φ (w n)) hp hγ).trans (hwn n)
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (by norm_num)) hv.ne) h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← hs, ENNReal.toReal_ofReal hs0.le,
        toReal_eNorm, norm_wt, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h3
      have e : ‖w n γ‖ = s * (‖w n γ‖ * Real.exp (-φ γ)) * (s⁻¹ * Real.exp (φ γ)) := by
        rw [Real.exp_neg]
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    refine squeeze_zero_norm h1 ?_
    have h4 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
    simpa using (h4.mul_const (N v).toReal).mul_const (s⁻¹ * Real.exp (φ γ))
  have h1 := (hsz γ hγ𝔻).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, f k γ) atTop (𝓝 (v γ)) := by
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub hwγ
  exact tendsto_nhds_unique h1 h2

/-- Jensen with an `L^p` bound. -/
theorem tsum_gR_le_of_zeros {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p)
    {f : ℂ → ℂ}
    (hf : MemP p φ f) (h0 : f 0 = (Real.exp (φ 0) : ℝ)) {K₂ : ℝ≥0} (hK : 1 ≤ K₂)
    (hn : eLpNorm (wt φ f) p dm1 ≤ K₂) {Z : Set ℂ} (hZ : LocFin Z) (hz : ∀ a ∈ Z, f a = 0) {R : ℝ}
    (hR : 1 ≤ R) : ∑' a : Z, ENNReal.ofReal (gR R (dd 0 a)) ≤ ENNReal.ofReal (Real.log K₂) +
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR (R + 1) (dd 0 w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) := by
  have hφ := h.weight.continuousOn
  have h00 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hf0 : f 0 ≠ 0 := by
    rw [h0]
    exact_mod_cast (Real.exp_pos _).ne'
  have hK1 : (1 : ℝ) ≤ K₂ := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K₂ := one_pos.trans_le hK1
  obtain ⟨s, hs, hs0, hs1, hmean⟩ := exists_radius hφ hp hf.1 hf0 hK0 hR
    (by rwa [ENNReal.ofReal_coe_nnreal])
  set tR := Real.tanh (R / 2) with htR
  set tR' := Real.tanh ((R + 1) / 2) with htR'
  have htR0 : 0 < tR := by
    rw [htR, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
  have hg : ∀ (r : ℝ) (a : ℂ), a ∈ 𝔻 →
      gR r (dd 0 a) = max 0 (Real.log (Real.tanh (r / 2)) - Real.log ‖a‖) := by
    intro r a ha
    have h1 := norm_discInvolution_eq_tanh h00 ha
    rw [discInvolution_eq_neg, norm_neg, zero_sub, mul_zero, sub_zero, div_one, norm_neg] at h1
    rw [gR, ← h1]
  have hsub : closedBall (0 : ℂ) s ⊆ 𝔻 := closedBall_subset_ball hs1
  set J : ℝ := (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ with hJ
  have hjw : Real.circleAverage φ 0 s - φ 0 = J :=
    jensen_weight h.weight h.upper ⟨hs0, hs1⟩
  have hfin : ∀ S : Finset Z, ∑ a ∈ S, gR R (dd 0 (a : ℂ)) ≤ Real.log K₂ + J := by
    intro S
    set S₀ : Finset ℂ := (S.image Subtype.val).filter fun a ↦ ‖a‖ < tR with hS₀
    have hmem : ∀ a ∈ S₀, a ∈ Z ∧ ‖a‖ < tR := by
      intro a ha
      rw [hS₀, Finset.mem_filter, Finset.mem_image] at ha
      obtain ⟨⟨x, _, rfl⟩, h2⟩ := ha
      exact ⟨x.property, h2⟩
    have ha0 : ∀ a ∈ Z, 0 < ‖a‖ := fun a ha ↦
      norm_pos_iff.2 fun h' ↦ hf0 (h' ▸ hz a ha)
    have e1 : ∑ a ∈ S, gR R (dd 0 (a : ℂ)) = ∑ a ∈ S₀, Real.log (tR / ‖a‖) := by
      have e2 : ∑ a ∈ S, gR R (dd 0 (a : ℂ)) =
          ∑ a ∈ S.image Subtype.val, max 0 (Real.log tR - Real.log ‖a‖) := by
        rw [Finset.sum_image Subtype.val_injective.injOn]
        exact Finset.sum_congr rfl fun a _ ↦ hg R a (hZ.1 a.property)
      rw [e2, hS₀, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ha
      have h1 := ha0 _ x.property
      split_ifs with h2
      · rw [Real.log_div htR0.ne' h1.ne', max_eq_right]
        exact sub_nonneg.2 (Real.log_le_log h1 h2.le)
      · exact max_eq_left (sub_nonpos.2 (Real.log_le_log htR0 (not_lt.1 h2)))
    have h3 := jensen_fun hs0 ((hf.1.analyticOnNhd isOpen_ball).mono hsub) hf0 S₀ fun a ha ↦
      ⟨mem_ball_zero_iff.2 ((hmem a ha).2.trans_le hs.1), hz a (hmem a ha).1⟩
    have h4 : ∑ a ∈ S₀, Real.log (tR / ‖a‖) ≤ ∑ a ∈ S₀, Real.log (s / ‖a‖) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have h1 := ha0 a (hmem a ha).1
      exact Real.log_le_log (div_pos htR0 h1) (div_le_div_of_nonneg_right hs.1 h1.le)
    have h5 : Real.log ‖f 0‖ = φ 0 := by
      rw [h0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.log_exp]
    rw [e1]
    linarith
  have hint : ENNReal.ofReal J ≤
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR (R + 1) (dd 0 w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) := by
    have h1 : ENNReal.ofReal (∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ) ≤
        ∫⁻ w in 𝔻, ENNReal.ofReal (gR (R + 1) (dd 0 w)) ∂μ := by
      have h2 : ∀ w ∈ ball (0 : ℂ) s, ENNReal.ofReal (Real.log (s / ‖w‖)) ≤
          ENNReal.ofReal (gR (R + 1) (dd 0 w)) := by
        intro w hw
        have hw𝔻 : w ∈ 𝔻 := hsub (ball_subset_closedBall hw)
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hg _ w hw𝔻]
        rcases eq_or_ne w 0 with rfl | hw0
        · simp
        have h3 : 0 < ‖w‖ := norm_pos_iff.2 hw0
        rw [Real.log_div hs0.ne' h3.ne', ← htR']
        exact le_max_of_le_right (sub_le_sub_right (Real.log_le_log hs0 hs.2) _)
      have h4 : ∀ w ∈ ball (0 : ℂ) s, 0 ≤ Real.log (s / ‖w‖) := by
        intro w hw
        rcases eq_or_ne w 0 with rfl | hw0
        · simp
        exact Real.log_nonneg ((one_le_div (norm_pos_iff.2 hw0)).2 (mem_ball_zero_iff.1 hw).le)
      by_cases hi : Integrable (fun w ↦ Real.log (s / ‖w‖)) (μ.restrict (ball 0 s))
      swap
      · rw [integral_undef hi, ENNReal.ofReal_zero]
        exact zero_le
      rw [ofReal_integral_eq_lintegral_ofReal hi
        ((ae_restrict_mem measurableSet_ball).mono h4)]
      exact (setLIntegral_mono' measurableSet_ball h2).trans
        (lintegral_mono_set (ball_subset_closedBall.trans hsub))
    have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    rw [hJ, ENNReal.ofReal_mul (inv_nonneg.2 hπ.le), ENNReal.ofReal_inv_of_pos hπ, mul_comm,
      ← div_eq_mul_inv]
    exact ENNReal.div_le_div_right h1 _
  refine CompleteLattice.summable.tsum_le_of_sum_le fun S ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun a : Z ↦ gR R (dd 0 (a : ℂ)))
    fun a _ ↦ le_max_left _ _]
  exact (ENNReal.ofReal_le_ofReal (hfin S)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add le_rfl hint))

/-- D6: interpolation implies the upper bound of the density. -/
theorem discSum_le_of_interp (c C : ℝ≥0) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) :
    ∃ η B : ℝ, 0 < η ∧ ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p →
      IsInterpWith p φ Λ K → ∀ z ∈ 𝔻, ∀ R > 1,
        ENNReal.ofReal (1 + η) * discSum R Λ z ≤ discMass R μ z + ENNReal.ofReal B := by
  obtain ⟨η₀, hη₀, K', hδ4, h8, hD3⟩ := exists_interpWith_of_dd_le C hδ K
  obtain ⟨K₂, hD4⟩ := exists_vanishing_test_function c C hc (half_pos hδ) K'
  set K₃ : ℝ≥0 := max 1 K₂
  refine ⟨η₀ / 2, Real.log K₃ + 2 * C + C / Real.pi, by positivity,
    fun φ μ h Λ hΛ p hp hi z hz R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hz1 := mem_ball_zero_iff.1 hz
  have h00 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  set ψ := discInvolution z with hψ
  have hψm : MapsTo ψ 𝔻 𝔻 := mapsTo_discInvolution hz1
  have hψψ : ∀ w ∈ 𝔻, ψ (ψ w) = w := fun w hw ↦
    discInvolution_discInvolution hz1 (mem_ball_zero_iff.1 hw).le
  have hψ0 : ψ 0 = z := discInvolution_zero_right z
  have hψd : ∀ a ∈ 𝔻, ∀ b ∈ 𝔻, dd (ψ a) (ψ b) = dd a b := fun a ha b hb ↦ by
    rw [dd, dd, hψ, hyperbolicDist_discInvolution hz1 (mem_ball_zero_iff.1 ha)
      (mem_ball_zero_iff.1 hb)]
  have hdz : ∀ w ∈ 𝔻, dd z w = dd 0 (ψ w) := fun w hw ↦ by
    rw [← hψd 0 h00 (ψ w) (hψm hw), hψ0, hψψ w hw]
  have hd0 : ∀ w ∈ 𝔻, dd 0 w = 2 * Real.artanh ‖w‖ := fun w _ ↦ by
    rw [dd, TauCeti.hyperbolicDist_comm, ← dd, dd_eq_artanh, discInvolution_zero_left, norm_neg]
  -- the points moved towards `z`
  set Λ₁ : Set ℂ := {l | l ∈ Λ ∧ 1 / 2 < dd z l}
  set e : ℂ → ℂ := fun l ↦
    ψ ((Real.tanh ((dd z l - η₀) / 2) / Real.tanh (dd z l / 2) : ℝ) * ψ l) with he
  have hmove : ∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ η₀ ∧ dd z (e l) = dd z l - η₀ := by
    intro l hl
    have hl𝔻 := hΛ.1 hl.1
    set d := dd z l with hd
    have hd2 : 1 / 2 < d := hl.2
    have hψl : ‖ψ l‖ = Real.tanh (d / 2) := by
      rw [hψ, norm_discInvolution_eq_tanh hl𝔻 hz, hd, dd, dd, TauCeti.hyperbolicDist_comm]
    have htpos : ∀ x : ℝ, 0 < x → 0 < Real.tanh x := fun x hx ↦ by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos _)
    have ha : 0 < Real.tanh ((d - η₀) / 2) := htpos _ (by linarith)
    have hb : 0 < Real.tanh (d / 2) := htpos _ (by linarith)
    set u : ℂ := ψ l / (Real.tanh (d / 2) : ℂ) with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le, hψl, div_self hb.ne']
    have hψlu : ψ l = (Real.tanh (d / 2) : ℂ) * u := by
      rw [hu, mul_div_cancel₀]
      exact_mod_cast hb.ne'
    have hew : ((Real.tanh ((d - η₀) / 2) / Real.tanh (d / 2) : ℝ) : ℂ) * ψ l =
        (Real.tanh ((d - η₀) / 2) : ℂ) * u := by
      rw [hu]
      push_cast
      ring
    set v : ℂ := (Real.tanh ((d - η₀) / 2) : ℂ) * u with hv
    have hvn : ‖v‖ = Real.tanh ((d - η₀) / 2) := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, hu1, mul_one]
    have hv𝔻 : v ∈ 𝔻 := mem_ball_zero_iff.2 (hvn ▸ Real.tanh_lt_one _)
    have hev : e l = ψ v := by
      simp only [he, ← hd, hew]
    have hle : Real.tanh ((d - η₀) / 2) ≤ Real.tanh (d / 2) := by
      by_contra hlt
      rw [not_le] at hlt
      have := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) (Real.tanh_lt_one _) hlt.le
      rw [Real.artanh_tanh, Real.artanh_tanh] at this
      linarith
    refine ⟨hev ▸ hψm hv𝔻, ?_, ?_⟩
    · have h1 : dd (e l) l = dd v (ψ l) := by
        rw [hev, ← hψd v hv𝔻 (ψ l) (hψm hl𝔻), hψψ l hl𝔻]
      rw [h1, dd, hψlu, hv, hyperbolicDist_radial ha.le hle (Real.tanh_lt_one _) hu1,
        Real.artanh_tanh, Real.artanh_tanh]
      linarith
    · rw [hdz _ (hev ▸ hψm hv𝔻), hev, hψψ v hv𝔻, hd0 v hv𝔻, hvn, Real.artanh_tanh]
      ring
  obtain ⟨hinj, hiΓ⟩ := hD3 c φ μ h Λ hΛ p hp hi Λ₁ (fun l hl ↦ hl.1) e
    fun l hl ↦ ⟨(hmove l hl).1, (hmove l hl).2.1⟩
  set Γ := e '' Λ₁ with hΓ
  have hΓ𝔻 : Γ ⊆ 𝔻 := image_subset_iff.2 fun l hl ↦ (hmove l hl).1
  have hΓsep : Sep (δ / 2) Γ := by
    refine ⟨hΓ𝔻, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have hne : a ≠ b := fun h' ↦ hab (h' ▸ rfl)
    have h1 := hΛ.2 a ha.1 b hb.1 hne
    have ha' := hΛ.1 ha.1
    have hb' := hΛ.1 hb.1
    have hea := (hmove a ha).1
    have heb := (hmove b hb).1
    have h2 := TauCeti.hyperbolicDist_triangle ha' hb' hea
    have h3 := TauCeti.hyperbolicDist_triangle hea hb' heb
    have h4 := (hmove a ha).2.1
    have h5 := (hmove b hb).2.1
    rw [dd, TauCeti.hyperbolicDist_comm] at h4
    rw [dd] at h1 h5 ⊢
    linarith
  obtain ⟨f, hfm, hf0, hfz, hfn⟩ := hD4 φ μ h Γ hΓsep p hp hiΓ z hz fun γ hγ ↦ by
    obtain ⟨l, hl, rfl⟩ := hγ
    rw [(hmove l hl).2.2]
    linarith [hl.2]
  -- the point `z` is moved to `0`
  set t : ℝ := (p.toReal)⁻¹
  set φ' := shiftW φ z t with hφ'
  set μ' := (μ.restrict 𝔻).map ψ with hμ'
  have h' : IsDW c C φ' μ' := isDW_shiftW h hz t
  set g := f ∘ ψ with hg
  have hgn : eLpNorm (wt φ' g) p dm1 = eLpNorm (wt φ f) p dm1 :=
    eLpNorm_shiftW h.weight.continuousOn hfm.1 hz hp
  have hgm : MemP p φ' g :=
    ⟨hfm.1.comp (differentiableOn_discInvolution hz1) hψm, hgn ▸ hfm.2⟩
  have hg0 : g 0 = (Real.exp (φ' 0) : ℝ) := by
    have hpos := one_sub_sq_pos hz
    have e1 : φ' 0 = φ z - t * Real.log (1 - ‖z‖ ^ 2) := by
      simp [hφ', shiftW, sub_eq_add_neg]
    rw [hg, Function.comp_apply, hψ0, hfz, e1, Real.rpow_def_of_pos hpos, ← Real.exp_add]
    congr 2
    ring
  set Z : Set ℂ := ψ '' Γ with hZ
  have hZsep : Sep (δ / 2) Z := by
    refine ⟨image_subset_iff.2 fun γ hγ ↦ hψm (hΓ𝔻 hγ), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hψd a (hΓ𝔻 ha) b (hΓ𝔻 hb)]
    exact hΓsep.2 a ha b hb fun h' ↦ hab (h' ▸ rfl)
  have hgZ : ∀ a ∈ Z, g a = 0 := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [hg, Function.comp_apply, hψψ γ (hΓ𝔻 hγ), hf0 γ hγ]
  have hJ := tsum_gR_le_of_zeros h' hp hgm hg0 (K₂ := K₃) (le_max_left _ _)
    (hgn ▸ hfn.trans (by exact_mod_cast le_max_right _ _))
    (hZsep.locFin (half_pos hδ)) hgZ hR.le
  -- the mass
  have hmass : ∫⁻ w in 𝔻, ENNReal.ofReal (gR (R + 1) (dd 0 w)) ∂μ' =
      ∫⁻ w in 𝔻, ENNReal.ofReal (gR (R + 1) (dd z w)) ∂μ := by
    have hψmeas : Measurable ψ := by rw [hψ]; unfold discInvolution; fun_prop
    have hF : Measurable fun w ↦ ENNReal.ofReal (gR (R + 1) (dd 0 w)) := by
      have h1 : Measurable fun w ↦ dd 0 w := by
        have e1 : (fun w ↦ dd 0 w) =
            fun w ↦ 2 * Real.artanh ‖discInvolution w 0‖ := by
          funext w
          exact dd_eq_artanh 0 w
        have e2 : (fun w : ℂ ↦ ‖discInvolution w 0‖) = fun w ↦ ‖w‖ := by
          funext w
          rw [discInvolution_zero_right]
        rw [e1]
        have h2 : Measurable Real.artanh := by
          unfold Real.artanh
          fun_prop
        exact (h2.comp (e2 ▸ measurable_norm)).const_mul 2
      unfold gR
      exact ENNReal.measurable_ofReal.comp (measurable_const.max (measurable_const.sub
        (Real.measurable_log.comp ((by
          have h3 : Continuous Real.tanh := by
            have e3 : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
              funext Real.tanh_eq_sinh_div_cosh
            rw [e3]
            exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
          exact h3.measurable : Measurable Real.tanh).comp (h1.div_const 2)))))
    rw [hμ', setLIntegral_map measurableSet_ball hF hψmeas,
      Measure.restrict_restrict (hψmeas measurableSet_ball),
      inter_eq_self_of_subset_right (s := ψ ⁻¹' 𝔻) hψm]
    exact setLIntegral_congr_fun measurableSet_ball fun w hw ↦ by
      simp only [hdz w hw]
  have hA5 := discMass_bounds h (R := R + 1) (by linarith) hz
  have hA5' := discMass_bounds h (R := R) hR.le hz
  rw [hmass] at hJ
  have hright : ∑' a : Z, ENNReal.ofReal (gR R (dd 0 a)) ≤ discMass R μ z +
      ENNReal.ofReal (Real.log K₃ + 2 * C + C / Real.pi) := by
    refine hJ.trans ?_
    have h1 := hA5.2.2.1.trans (add_le_add hA5'.2.2.2 le_rfl)
    refine (add_le_add le_rfl h1).trans_eq ?_
    have hlog : 0 ≤ Real.log K₃ := Real.log_nonneg (by exact_mod_cast le_max_left 1 K₂)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hlog (by positivity)]
    ring
  -- the sum
  have hkap : ∀ l, ENNReal.ofReal (kap R z l) =
      {l | 1 / 2 < dd z l}.indicator (fun l ↦ ENNReal.ofReal (gR R (dd z l))) l := by
    intro l
    by_cases hl : 1 / 2 < dd z l
    · rw [kap, ite_eq_left hl, indicator_of_mem (show l ∈ {l | 1 / 2 < dd z l} from hl)]
    · rw [kap, ite_eq_right hl, indicator_of_notMem (show l ∉ {l | 1 / 2 < dd z l} from hl),
        ENNReal.ofReal_zero]
  have hsum : discSum R Λ z = ∑' l : Λ₁, ENNReal.ofReal (gR R (dd z l)) := by
    rw [discSum, tsum_congr fun l : Λ ↦ hkap l, tsum_subtype Λ
      ({l | 1 / 2 < dd z l}.indicator fun l ↦ ENNReal.ofReal (gR R (dd z l))),
      indicator_indicator, ← tsum_subtype]
    rfl
  have hZinj : InjOn (fun l ↦ ψ (e l)) Λ₁ := fun a ha b hb hab ↦ by
    refine hinj ha hb ?_
    have := congrArg ψ hab
    rwa [hψψ _ (hmove a ha).1, hψψ _ (hmove b hb).1] at this
  have hZim : Z = (fun l ↦ ψ (e l)) '' Λ₁ := by rw [hZ, hΓ, image_image]
  have hleft : ENNReal.ofReal (1 + η₀ / 2) * discSum R Λ z ≤
      ∑' a : Z, ENNReal.ofReal (gR R (dd 0 a)) := by
    rw [hZim, tsum_image (fun a ↦ ENNReal.ofReal (gR R (dd 0 a))) hZinj, hsum,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun l ↦ ?_
    have h1 := hmove l l.property
    rw [← hdz _ h1.1, h1.2.2, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_gR_sub hR0 l.property.2 hη₀ (h8.trans (by norm_num)))
  exact hleft.trans hright

end FRS.Disc
