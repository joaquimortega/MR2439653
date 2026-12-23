/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Dbar.Defs

/-!
# The solutions near the ends and in the core (blueprint M10, D1)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}


omit [T2Space X] in
/-- A function on the disc with smooth coefficient has a smooth solution with the norm estimate. -/
private theorem exists_disc_solution {N' : (ℂ → ℂ) → ℝ≥0∞} {C : ℝ≥0}
    (hN' : IsWeightedNorm (ball 0 1) N') (hC : HasDbarN (ball 0 1) N' C) {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 1)) {F : ℂ → ℂ}
    (hwF : ∀ ζ ∈ ball (0 : ℂ) 1, ‖w ζ‖ * (1 - ‖ζ‖ ^ 2) / 2 ≤ ‖F ζ‖) (hFt : N' F < ⊤) :
    ∃ u : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1) ∧ (∀ ζ ∈ ball (0 : ℂ) 1, dbar u ζ = w ζ) ∧
      N' u ≤ C * N' F := by
  set η := discForm w
  have hlen : ∀ ζ ∈ ball (0 : ℂ) 1,
      η.lengthC (ball 0 1) ζ = ((‖w ζ‖ * (1 - ‖ζ‖ ^ 2) / 2 : ℝ) : ℂ) ∧
        0 ≤ ‖w ζ‖ * (1 - ‖ζ‖ ^ 2) / 2 := fun ζ hζ ↦ by
    have h1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
    have h0 : 0 ≤ ‖w ζ‖ * (1 - ‖ζ‖ ^ 2) / 2 := by
      have : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
      positivity
    refine ⟨?_, h0⟩
    rw [Form01.lengthC, length_ball η h1, discForm_coeff_refl, ENNReal.toReal_ofReal h0]
  have hm : MeasOn (ball 0 1) (η.lengthC (ball 0 1)) := by
    have hc : ContinuousOn (fun ζ ↦ ((‖w ζ‖ * (1 - ‖ζ‖ ^ 2) / 2 : ℝ) : ℂ)) (ball 0 1) := by
      refine Complex.continuous_ofReal.comp_continuousOn ((hw.continuousOn.norm.mul ?_).div_const 2)
      exact (continuous_const.sub (continuous_norm.pow 2)).continuousOn
    have h := measOn_of_continuousOn isOpen_ball hc
    have e : (ball (0 : ℂ) 1).indicator (η.lengthC (ball 0 1)) = (ball 0 1).indicator
        fun ζ ↦ ((‖w ζ‖ * (1 - ‖ζ‖ ^ 2) / 2 : ℝ) : ℂ) :=
      indicator_congr fun ζ hζ ↦ (hlen ζ hζ).1
    rwa [MeasOn, e]
  have hle : N' (η.lengthC (ball 0 1)) ≤ N' F := by
    refine hN'.mono _ _ hm fun ζ hζ ↦ ?_
    rw [(hlen ζ hζ).1, Complex.norm_real, Real.norm_of_nonneg (hlen ζ hζ).2]
    exact hwF ζ hζ
  obtain ⟨u, hu, hsol, hb⟩ := hC η (isSmoothOn_discForm hw) (hle.trans_lt hFt)
  refine ⟨u, contMDiffOn_iff_contDiffOn.1 hu, fun ζ hζ ↦ ?_, hb.trans (by gcongr)⟩
  have := (hsol _ refl_mem_charts ζ ⟨mem_univ _, hζ⟩).2
  rwa [discForm_coeff_refl] at this

omit [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The density of the metric of `S` is finite and positive. -/
private theorem hypDensity_bounds_at (hf : HasFunction (closure S.carrier)) {x : X}
    (hx : x ∈ S.carrier) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) (hxe : x ∈ e.source) :
    hypDensity S.carrier e x ≠ 0 ∧ hypDensity S.carrier e x ≠ ⊤ := by
  obtain ⟨a, ha, A, -, h⟩ := exists_hypDensity_bounds S.isOpen_carrier hf he
    (isCompact_singleton (x := x)) (singleton_subset_iff.2 ⟨hx, hxe⟩)
  obtain ⟨h1, h2⟩ := h x rfl
  exact ⟨((ENNReal.ofReal_pos.2 ha).trans_le h1).ne', ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- The length of a form is finite on `S`. -/
theorem length_ne_top (hf : HasFunction (closure S.carrier)) (η : Form01 X) {x : X}
    (hx : x ∈ S.carrier) : η.length S.carrier x ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofReal_ne_top (hypDensity_bounds_at hf hx
    (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)).1

omit [MeasurableSpace X] [BorelSpace X] in
/-- Where the length of a form vanishes, so do its coefficients. -/
theorem Form01.coeff_eq_zero_of_length_eq_zero {V : Set X} (hV : IsOpen V)
    (hf : HasFunction (closure V))
    {η : Form01 X} {e : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X) {x : X} (hxV : x ∈ V)
    (hxe : x ∈ e.source) (h : η.length V x = 0) : η.coeff e x = 0 := by
  obtain ⟨d, -, D, -, hdens⟩ := exists_hypDensity_bounds hV hf he (isCompact_singleton (x := x))
    (singleton_subset_iff.2 ⟨hxV, hxe⟩)
  have ht : hypDensity V e x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdens x rfl).2
  rw [Form01.length_eq he hxe, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · rwa [ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h
  · exact (ht h).elim

omit [T2Space X] in
/-- The length of a smooth form is measurable. -/
theorem measOn_lengthC_of_isOpen
    {V : Set X} (hV : IsOpen V) (hc : IsCompact (closure V)) {η : Form01 X}
    (hη : η.IsSmoothOn V) : MeasOn V (η.lengthC V) := by
  have e : V.indicator (η.lengthC V)
      = fun x ↦ (((V.indicator (η.length V) x).toReal : ℝ) : ℂ) := by
    funext x
    by_cases hx : x ∈ V <;> simp [hx, Form01.lengthC]
  unfold MeasOn
  rw [e]
  exact Complex.measurable_ofReal.comp (hη.measurable_length hV hc).ennreal_toReal

omit [T2Space X] in
/-- The length of a smooth form is measurable on `S`. -/
theorem measOn_lengthC (hc : IsCompact (closure S.carrier)) {η : Form01 X}
    (hη : η.IsSmoothOn S.carrier) : MeasOn S.carrier (η.lengthC S.carrier) :=
  measOn_lengthC_of_isOpen S.isOpen_carrier hc hη

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- An annulus beyond the inner radius, read back in the surface by the collar chart. -/
private theorem collar_symm_mem (i : Fin S.numEnds) {s : ℝ} (hs : S.inner i ≤ s) {ζ : ℂ}
    (hζ : s < ‖ζ‖ ∧ ‖ζ‖ < 1) : ζ ∈ (S.collar i).target ∧
      (S.collar i).symm ζ ∈ S.funnel i s ∧ S.collar i ((S.collar i).symm ζ) = ζ := by
  have ht := FiniteSurface.mem_collar_target (hs.trans_lt hζ.1) hζ.2
  have h := (S.collar i).right_inv ht
  exact ⟨ht, ⟨(S.collar i).map_target ht, by rw [h]; exact hζ⟩, h⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- In the collar coordinate, the coefficient of a form is bounded by its length if the density of
the metric is bounded by a multiple of the density of the disc. -/
private theorem norm_coeff_collar_le (hf : HasFunction (closure S.carrier)) (η : Form01 X)
    {i : Fin S.numEnds} {t k : ℝ} (hk0 : 0 ≤ k) {x : X} (hx : x ∈ S.funnel i t)
    (hk : hypDensity S.carrier (S.collar i) x
      ≤ ENNReal.ofReal (k * (2 / (1 - ‖S.collar i x‖ ^ 2)))) :
    ‖η.coeff (S.collar i) x‖ * (1 - ‖S.collar i x‖ ^ 2) / 2
      ≤ k * (η.length S.carrier x).toReal := by
  have hxS := FiniteSurface.funnel_subset_carrier t hx
  have h1 : 0 < 1 - ‖S.collar i x‖ ^ 2 := by nlinarith [norm_nonneg (S.collar i x), hx.2.2]
  have hd := hypDensity_bounds_at hf hxS (S.collar_mem i) hx.1
  have h3 : ENNReal.ofReal ‖η.coeff (S.collar i) x‖
      = η.length S.carrier x * hypDensity S.carrier (S.collar i) x := by
    rw [Form01.length_eq (S.collar_mem i) hx.1, ENNReal.div_mul_cancel hd.1 hd.2]
  have h4 := h3.le.trans (mul_le_mul' le_rfl hk)
  rw [← ENNReal.ofReal_toReal (length_ne_top hf η hxS),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg hk0 (div_nonneg two_pos.le h1.le)))] at h4
  calc ‖η.coeff (S.collar i) x‖ * (1 - ‖S.collar i x‖ ^ 2) / 2
      ≤ (η.length S.carrier x).toReal * (k * (2 / (1 - ‖S.collar i x‖ ^ 2)))
          * (1 - ‖S.collar i x‖ ^ 2) / 2 := by gcongr
    _ = k * (η.length S.carrier x).toReal := by field_simp

/-- The data near the end `i`, cut off and moved to the disc, have a solution there with a bound
of its norm. -/
private theorem exists_end_disc_solution (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {N : (X → ℂ) → ℝ≥0∞} {N' : (ℂ → ℂ) → ℝ≥0∞}
    (hN : IsWeightedNorm S.carrier N) (hN' : IsWeightedNorm (ball 0 1) N') (i : Fin S.numEnds)
    {ρ₀ ρ₁ ρ₂ k : ℝ} (h0r : S.inner i < ρ₀) (h01 : ρ₀ < ρ₁) (h12 : ρ₁ < ρ₂) (hk0 : 0 < k)
    (hk : ∀ x ∈ S.funnel i ρ₀, hypDensity S.carrier (S.collar i) x
      ≤ ENNReal.ofReal (k * (2 / (1 - ‖S.collar i x‖ ^ 2))))
    {k' C : ℝ≥0} (hk' : ∀ f : X → ℂ, MeasOn S.carrier f →
      (∀ x ∈ S.carrier, x ∉ S.funnel i ρ₀ → f x = 0) →
      N' ({ζ : ℂ | ρ₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}.indicator (f ∘ (S.collar i).symm)) ≤ k' * N f)
    (hC : HasDbarN (ball 0 1) N' C) {η : Form01 X} (hη : η.IsSmoothOn S.carrier)
    (hfin : N (η.lengthC S.carrier) < ⊤) :
    ∃ u : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1,
        dbar u ζ = radCut ρ₁ ρ₂ ζ * η.coeff (S.collar i) ((S.collar i).symm ζ)) ∧
      N' u ≤ C * (ENNReal.ofReal k * (k' * N (η.lengthC S.carrier))) := by
  classical
  set ψ := S.collar i
  set r := S.inner i
  have hρ1 : 0 ≤ ρ₁ := by linarith [(S.inner_mem i).1]
  set B := N (η.lengthC S.carrier)
  have hopenA : ∀ s : ℝ, IsOpen {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} := fun s ↦
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hfo : IsOpen (S.funnel i ρ₀) := FiniteSurface.isOpen_funnel ρ₀
  have hfS : S.funnel i ρ₀ ⊆ S.carrier := FiniteSurface.funnel_subset_carrier ρ₀
  have hAS : ∀ s : ℝ, r ≤ s → MapsTo ψ.symm {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} S.carrier :=
    fun s hs ζ hζ ↦ FiniteSurface.symm_mem_carrier (hs.trans_lt hζ.1) hζ.2
  have hAt : ∀ s : ℝ, r ≤ s → {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ⊆ ψ.target :=
    fun s hs ζ hζ ↦ (collar_symm_mem i hs hζ).1
  set A := {ζ : ℂ | ρ₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
  have hAD : A ⊆ ball (0 : ℂ) 1 := fun ζ hζ ↦ mem_ball_zero_iff.2 hζ.2
  -- transfer of the data
  set w : ℂ → ℂ := fun ζ ↦ (radCut ρ₁ ρ₂ ζ : ℂ) * η.coeff ψ (ψ.symm ζ) with hw
  have hwd : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 1) := fun ζ hζ ↦ by
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge ‖ζ‖ ρ₁ with h | h
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const h] with z hz
      simp [hw, radCut_eq_zero hρ1 h12 hz.le]
    have hζr : ζ ∈ {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
      ⟨(h0r.trans h01).trans_le h, mem_ball_zero_iff.1 hζ⟩
    have hco := hη ψ (S.collar_mem i)
    refine (contDiff_radCut ρ₁ ρ₂).contDiffAt.mul (hco.contDiffAt ?_)
    refine Filter.mem_of_superset ((hopenA r).mem_nhds hζr) fun z hz ↦
      ⟨hAt r le_rfl hz, hAS r le_rfl hz⟩
  set g : X → ℂ := (S.funnel i ρ₀).indicator (η.lengthC S.carrier) with hg
  have hgm : MeasOn S.carrier g := by
    have h := measOn_lengthC hc hη
    rw [MeasOn, hg, indicator_indicator, inter_eq_right.2 (hfS),
      ← inter_eq_left.2 (hfS), ← indicator_indicator]
    exact Measurable.indicator h hfo.measurableSet
  have hgB : N g ≤ B := hN.mono _ _ hgm fun x _ ↦ norm_indicator_le_norm_self _ _
  have hDA : ∀ f : ℂ → ℂ, Measurable (A.indicator f) → MeasOn (ball 0 1) (A.indicator f) :=
    fun f hfm ↦ by rwa [MeasOn, indicator_indicator, inter_eq_right.2 hAD]
  set F : ℂ → ℂ := (k : ℂ) • A.indicator (g ∘ ψ.symm) with hF
  have hFm' : MeasOn (ball 0 1) (A.indicator (g ∘ ψ.symm)) :=
    hDA _ (measurable_indicator_comp_symm ψ (hopenA ρ₀) (hAt ρ₀ h0r.le) (hAS ρ₀ h0r.le) hgm)
  have hFle : N' F ≤ ENNReal.ofReal k * (k' * B) := by
    have h1 := hk' g hgm fun x _ hx ↦ indicator_of_notMem hx _
    refine (hN'.smul_le _ _ hFm').trans ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    exact mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl hgB))
  have hwF : ∀ ζ ∈ ball (0 : ℂ) 1, ‖w ζ‖ * (1 - ‖ζ‖ ^ 2) / 2 ≤ ‖F ζ‖ := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
    have h1 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    rcases le_or_gt ‖ζ‖ ρ₀ with h | h
    · have : w ζ = 0 := by simp [hw, radCut_eq_zero hρ1 h12 (h.trans h01.le)]
      rw [this, norm_zero, zero_mul, zero_div]
      exact norm_nonneg _
    have hζA : ζ ∈ A := ⟨h, hζ1⟩
    obtain ⟨-, hx, hψx⟩ := collar_symm_mem i h0r.le hζA
    set x := ψ.symm ζ with hxdef
    have hFζ : F ζ = k * ((η.length S.carrier x).toReal : ℂ) := by
      rw [hF, Pi.smul_apply, indicator_of_mem hζA, Function.comp_apply, ← hxdef, hg,
        indicator_of_mem hx, smul_eq_mul, Form01.lengthC]
    have hco := norm_coeff_collar_le hf η hk0.le hx (hk x hx)
    rw [hψx] at hco
    have hwle : ‖w ζ‖ ≤ ‖η.coeff ψ x‖ := by
      rw [hw, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_radCut_le _ _ _)
    rw [hFζ, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hk0.le ENNReal.toReal_nonneg)]
    exact le_trans (by gcongr) hco
  obtain ⟨u, hud, hsol, huN⟩ := exists_disc_solution hN' hC hwd (F := F) hwF
    (hFle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)))
  exact ⟨u, hud, hsol, huN.trans (mul_le_mul' le_rfl hFle)⟩

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
/-- The length of the error near the end: the data and a multiple of the solution on the disc. -/
private theorem length_end_error_le (i : Fin S.numEnds)
    {ρ₀ ρ₁ ρ₂ ρ₃ k M : ℝ} (h01 : ρ₀ < ρ₁) (h12 : ρ₁ < ρ₂) (h23 : ρ₂ < ρ₃) (hρ2 : 0 ≤ ρ₂)
    (hk0 : 0 < k)
    (hk : ∀ y ∈ S.funnel i ρ₀, ENNReal.ofReal (k⁻¹ * (2 / (1 - ‖S.collar i y‖ ^ 2)))
      ≤ hypDensity S.carrier (S.collar i) y)
    (hM0 : 0 ≤ M) (hM : ∀ ζ : ℂ, ‖dbar (fun z ↦ (radCut ρ₂ ρ₃ z : ℂ)) ζ‖ ≤ M)
    {η ξ : Form01 X} {u : ℂ → ℂ} {x : X} (hx : x ∈ S.funnel i (S.inner i))
    (hcoeff : ξ.coeff (S.collar i) x
      = (1 - (radCut ρ₂ ρ₃ (S.collar i x) : ℂ)) * η.coeff (S.collar i) x
        - dbar (fun z ↦ (radCut ρ₂ ρ₃ z : ℂ)) (S.collar i x) * u (S.collar i x)) :
    ξ.length S.carrier x ≤ η.length S.carrier x
      + ENNReal.ofReal ‖(((M * k / 2 : ℝ) : ℂ) • (S.funnel i ρ₀).indicator
        (u ∘ S.collar i)) x‖ := by
  classical
  set ψ := S.collar i with hψ
  set χ : ℂ → ℂ := fun ζ ↦ (radCut ρ₂ ρ₃ ζ : ℂ) with hχ
  have hm0 : 0 ≤ M * k / 2 := by positivity
  rw [Form01.length_eq (S.collar_mem i) hx.1, Form01.length_eq (S.collar_mem i) hx.1,
    ← hψ]
  rw [show ξ.coeff ψ x = (1 - χ (ψ x)) * η.coeff ψ x - dbar χ (ψ x) * u (ψ x) from hcoeff]
  set t : ℝ := ‖dbar χ (ψ x)‖ * ‖u (ψ x)‖ with ht
  have hnorm : ‖(1 - χ (ψ x)) * η.coeff ψ x - dbar χ (ψ x) * u (ψ x)‖
      ≤ ‖η.coeff ψ x‖ + t := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [hχ]
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, radCut]
    rw [abs_le]
    constructor <;> linarith [Real.smoothTransition.nonneg
      ((‖ψ x‖ ^ 2 - ρ₂ ^ 2) / (ρ₃ ^ 2 - ρ₂ ^ 2)), Real.smoothTransition.le_one
      ((‖ψ x‖ ^ 2 - ρ₂ ^ 2) / (ρ₃ ^ 2 - ρ₂ ^ 2))]
  refine (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hnorm) _).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.add_div]
  refine add_le_add le_rfl ?_
  rcases le_or_gt ‖ψ x‖ ρ₀ with h | h
  · have e : χ =ᶠ[𝓝 (ψ x)] fun _ ↦ 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const
        (h.trans_lt (h01.trans h12))] with z hz
      simp [hχ, radCut_eq_zero hρ2 h23 hz.le]
    rw [ht, show dbar χ (ψ x) = 0 by rw [dbar_congr e, dbar_const], norm_zero, zero_mul,
      ENNReal.ofReal_zero,
      ENNReal.zero_div]
    exact zero_le
  have hx₀ : x ∈ S.funnel i ρ₀ := ⟨hx.1, h, hx.2.2⟩
  have hden : ENNReal.ofReal (2 / k) ≤ hypDensity S.carrier ψ x := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hk x hx₀)
    rw [inv_mul_eq_div]
    have h1 : 0 < 1 - ‖ψ x‖ ^ 2 := by nlinarith [norm_nonneg (ψ x), hx.2.2]
    have h2 : 2 ≤ 2 / (1 - ‖ψ x‖ ^ 2) := by
      rw [le_div_iff₀ h1]
      nlinarith [sq_nonneg ‖ψ x‖]
    gcongr
  have hHx : ‖(((M * k / 2 : ℝ) : ℂ) • (S.funnel i ρ₀).indicator (u ∘ ψ)) x‖
      = M * k / 2 * ‖u (ψ x)‖ := by
    rw [Pi.smul_apply, indicator_of_mem hx₀, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hm0, Function.comp_apply]
  refine (ENNReal.div_le_div_left hden _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (div_pos two_pos hk0), hHx]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_div_eq_mul_div]
  have h1 : t ≤ M * ‖u (ψ x)‖ := mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right h1 hk0.le
  linarith

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A function supported in the funnel of the end `i` and bounded there by `u`, in the collar
coordinate, has norm at most a multiple of the norm of `u`. -/
private theorem norm_le_of_le_funnel {N : (X → ℂ) → ℝ≥0∞} {N' : (ℂ → ℂ) → ℝ≥0∞}
    (hN' : IsWeightedNorm (ball 0 1) N') {i : Fin S.numEnds} {t : ℝ} (ht : S.inner i < t)
    {k' : ℝ≥0} (hk' : ∀ f : X → ℂ, MeasOn S.carrier f →
      (∀ x ∈ S.carrier, x ∉ S.funnel i t → f x = 0) →
      N f ≤ k' * N' ({ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1}.indicator (f ∘ (S.collar i).symm)))
    {f : X → ℂ} (hfm : MeasOn S.carrier f) (h0 : ∀ x ∈ S.carrier, x ∉ S.funnel i t → f x = 0)
    {u : ℂ → ℂ} (hu : ∀ ζ : ℂ, t < ‖ζ‖ ∧ ‖ζ‖ < 1 → ‖f ((S.collar i).symm ζ)‖ ≤ ‖u ζ‖) :
    N f ≤ k' * N' u := by
  refine (hk' f hfm h0).trans (mul_le_mul' le_rfl (hN'.mono _ _ ?_ fun ζ _ ↦ ?_))
  · have hA : IsOpen {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hAD : {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} ⊆ ball (0 : ℂ) 1 :=
      fun ζ hζ ↦ mem_ball_zero_iff.2 hζ.2
    rw [MeasOn, indicator_indicator, inter_eq_right.2 hAD]
    exact measurable_indicator_comp_symm (S.collar i) hA
      (fun ζ hζ ↦ FiniteSurface.mem_collar_target (ht.trans hζ.1) hζ.2)
      (fun ζ hζ ↦ FiniteSurface.symm_mem_carrier (ht.trans hζ.1) hζ.2) hfm
  · by_cases hζ : ζ ∈ {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1}
    · rw [indicator_of_mem hζ]
      exact hu ζ hζ
    · rw [indicator_of_notMem hζ, norm_zero]
      exact norm_nonneg _

omit [MeasurableSpace X] [BorelSpace X] in
/-- A smooth function on the disc, cut off inside the radius `ρ₂` and read in the collar of the
end `i`, is a smooth function on the surface. -/
private theorem exists_cutoff_lift (i : Fin S.numEnds) {ρ₂ ρ₃ : ℝ} (hr : S.inner i < ρ₂)
    (h23 : ρ₂ < ρ₃) {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1)) :
    ∃ v : X → ℂ, IsSmoothOn S.carrier v ∧
      (∀ x ∈ S.funnel i (S.inner i), v x = radCut ρ₂ ρ₃ (S.collar i x) * u (S.collar i x)) ∧
      (∀ x ∈ S.carrier, x ∉ S.funnel i ρ₂ → v x = 0) ∧
      ∀ x ∈ S.carrier, x ∉ S.funnel i (S.inner i) → ∀ e ∈ charts X, x ∈ e.source →
        (Form01.dbar v).coeff e x = 0 := by
  classical
  set ψ := S.collar i with hψ
  set r := S.inner i
  have hρ2 : 0 ≤ ρ₂ := (FiniteSurface.inner_pos S i).le.trans hr.le
  set χ : ℂ → ℂ := fun ζ ↦ (radCut ρ₂ ρ₃ ζ : ℂ) with hχ
  set v : X → ℂ := (S.funnel i r).indicator (fun x ↦ χ (ψ x) * u (ψ x))
  have hvf : ∀ x ∈ S.funnel i r, v x = χ (ψ x) * u (ψ x) := fun x hx ↦ indicator_of_mem hx _
  -- `v` vanishes off the compact image of `ρ₂ ≤ |ζ| ≤ 1`
  set Q : Set X := ψ.symm '' {ζ | ρ₂ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1}
  have hann : {ζ : ℂ | ρ₂ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} ⊆ ψ.target := fun ζ hζ ↦ by
    rw [hψ, S.collar_target i]
    exact ⟨hr.trans_le hζ.1, hζ.2.trans_lt (FiniteSurface.one_lt_inv_inner S i)⟩
  have hQc : IsClosed Q := by
    refine (IsCompact.image_of_continuousOn ?_ (ψ.continuousOn_symm.mono hann)).isClosed
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz ↦ by simpa using hz.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hvρ : ∀ y ∈ S.funnel i r, ‖ψ y‖ ≤ ρ₂ → v y = 0 := fun y hy h ↦ by
    rw [hvf y hy]
    simp [hχ, radCut_eq_zero hρ2 h23 h]
  have hvQ : ∀ y ∉ Q, v y = 0 := fun y hy ↦ by
    by_cases h : y ∈ S.funnel i r
    · exact hvρ y h (le_of_not_ge fun h' ↦ hy ⟨ψ y, ⟨h', h.2.2.le⟩, ψ.left_inv h.1⟩)
    · exact indicator_of_notMem h _
  have hQf : ∀ x ∈ S.carrier, x ∉ S.funnel i r → x ∉ Q := by
    rintro x hxS hx ⟨ζ, hζ, rfl⟩
    have h1 := ψ.map_target (hann hζ)
    refine hx ⟨h1, ?_, (S.mem_carrier_iff i _ h1).1 hxS⟩
    rw [← hψ, ψ.right_inv (hann hζ)]
    exact hr.trans_le hζ.1
  refine ⟨v, fun x hx ↦ ContMDiffAt.contMDiffWithinAt ?_, hvf, fun x _ hx ↦ ?_,
    fun x hxS hx e _ hxe ↦ ?_⟩
  · by_cases h : x ∈ S.funnel i r
    · have hψm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ ψ.source :=
        (contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn one_ne_zero
      have hψs := (MDifferentiableOn.isSmoothOn ψ.open_source hψm).contMDiffAt
        (ψ.open_source.mem_nhds h.1)
      have hχu : ContDiffAt ℝ (⊤ : ℕ∞) (fun z ↦ χ z * u z) (ψ x) :=
        (contDiff_radCut ρ₂ ρ₃).contDiffAt.mul
          (hu.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h.2.2)))
      refine (hχu.contMDiffAt.comp x hψs).congr_of_eventuallyEq ?_
      filter_upwards [(FiniteSurface.isOpen_funnel r).mem_nhds h] with y hy using hvf y hy
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hQc.isOpen_compl.mem_nhds (hQf x hx h)] with y hy using hvQ y hy
  · by_cases h : x ∈ S.funnel i r
    · exact hvρ x h (le_of_not_gt fun h' ↦ hx ⟨h.1, h', h.2.2⟩)
    · exact indicator_of_notMem h _
  · have h0 : v ∘ e.symm =ᶠ[𝓝 (e x)] fun _ ↦ 0 := by
      have hc' : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hxe)
      filter_upwards [hc'.preimage_mem_nhds (hQc.isOpen_compl.mem_nhds
        (by rw [e.left_inv hxe]; exact hQf x hxS hx))] with z hz using hvQ _ hz
    change dbar (v ∘ e.symm) (e x) = 0
    rw [dbar_congr h0, dbar_const]

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The coefficient of the error `η - ∂̄v` in the collar coordinate, where `v` is the cut off of a
solution on the disc of the cut off data. -/
private theorem coeff_sub_dbar_cutoff {i : Fin S.numEnds} {ρ₁ ρ₂ ρ₃ : ℝ} (hρ1 : 0 ≤ ρ₁)
    (h12 : ρ₁ < ρ₂) (h23 : ρ₂ < ρ₃) {η : Form01 X} {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (ball 0 1))
    (hsol : ∀ ζ ∈ ball (0 : ℂ) 1,
      dbar u ζ = radCut ρ₁ ρ₂ ζ * η.coeff (S.collar i) ((S.collar i).symm ζ))
    {v : X → ℂ}
    (hv : ∀ x ∈ S.funnel i (S.inner i), v x = radCut ρ₂ ρ₃ (S.collar i x) * u (S.collar i x))
    {x : X} (hx : x ∈ S.funnel i (S.inner i)) :
    (η - Form01.dbar v).coeff (S.collar i) x
      = (1 - (radCut ρ₂ ρ₃ (S.collar i x) : ℂ)) * η.coeff (S.collar i) x
        - dbar (fun z ↦ (radCut ρ₂ ρ₃ z : ℂ)) (S.collar i x) * u (S.collar i x) := by
  set ψ := S.collar i with hψ
  set r := S.inner i
  set χ : ℂ → ℂ := fun ζ ↦ (radCut ρ₂ ρ₃ ζ : ℂ) with hχ
  have hρ2 : 0 ≤ ρ₂ := hρ1.trans h12.le
  have hζD : ψ x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hx.2.2
  have hχd : DifferentiableAt ℝ χ (ψ x) :=
    (contDiff_radCut ρ₂ ρ₃).contDiffAt.differentiableAt (by simp)
  have e : v ∘ ψ.symm =ᶠ[𝓝 (ψ x)] fun z ↦ χ z * u z := by
    have hA : IsOpen {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hA.mem_nhds hx.2] with z hz
    obtain ⟨-, hz1, hz2⟩ := collar_symm_mem i le_rfl hz
    rw [← hψ] at hz2
    rw [Function.comp_apply, hv _ hz1, hz2]
  have hdv : (Form01.dbar v).coeff ψ x = dbar χ (ψ x) * u (ψ x)
      + χ (ψ x) * (radCut ρ₁ ρ₂ (ψ x) * η.coeff ψ (ψ.symm (ψ x))) := by
    change dbar (v ∘ ψ.symm) (ψ x) = _
    rw [dbar_congr e, dbar_mul hχd
      ((hu.contDiffAt (isOpen_ball.mem_nhds hζD)).differentiableAt (by simp)), hsol _ hζD]
  have hχw : χ (ψ x) * (radCut ρ₁ ρ₂ (ψ x) * η.coeff ψ (ψ.symm (ψ x)))
      = χ (ψ x) * η.coeff ψ x := by
    rcases lt_or_ge ‖ψ x‖ ρ₂ with h | h
    · have h0 : χ (ψ x) = 0 := by simp [hχ, radCut_eq_zero hρ2 h23 h.le]
      rw [h0, zero_mul, zero_mul]
    · simp [radCut_eq_one hρ1 h12 h, ψ.left_inv hx.1]
  change η.coeff ψ x - (Form01.dbar v).coeff ψ x = _
  rw [hdv, hχw]
  ring

/-- The solution near the end `i`: a solution on the disc, cut off. -/
theorem exists_end_solution (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {N : (X → ℂ) → ℝ≥0∞} {N' : (ℂ → ℂ) → ℝ≥0∞}
    (hN : IsWeightedNorm S.carrier N) (hN' : IsWeightedNorm (ball 0 1) N') (i : Fin S.numEnds)
    (hcmp : CompareNorm S i N N') (hdisc : ∃ C, HasDbarN (ball 0 1) N' C) :
    ∃ ρ : ℝ, S.inner i < ρ ∧ ρ < 1 ∧ ∃ a b : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn S.carrier →
      N (η.lengthC S.carrier) < ⊤ → ∃ v h : X → ℂ, IsSmoothOn S.carrier v ∧
        MeasOn S.carrier h ∧ N v ≤ a * N (η.lengthC S.carrier) ∧
        N h ≤ b * N (η.lengthC S.carrier) ∧
        (∀ x ∈ S.carrier, x ∉ S.funnel i (S.inner i) → ∀ e ∈ charts X, x ∈ e.source →
          (Form01.dbar v).coeff e x = 0) ∧
        (∀ x ∈ S.funnel i (S.inner i), (η - Form01.dbar v).length S.carrier x
          ≤ η.length S.carrier x + ENNReal.ofReal ‖h x‖) ∧
        ∀ x ∈ S.funnel i ρ, (η - Form01.dbar v).coeff (S.collar i) x = 0 := by
  classical
  set ψ := S.collar i with hψ
  have hin := S.inner_mem i
  set r := S.inner i
  set ρ₀ := r + (1 - r) / 5 with h₀
  set ρ₁ := r + 2 * (1 - r) / 5 with h₁
  set ρ₂ := r + 3 * (1 - r) / 5 with h₂
  set ρ₃ := r + 4 * (1 - r) / 5 with h₃
  have hr0 : 0 < r := hin.1
  have hr1 : r < 1 := hin.2
  have h0r : r < ρ₀ := by linarith
  have h01 : ρ₀ < ρ₁ := by linarith
  have h12 : ρ₁ < ρ₂ := by linarith
  have h23 : ρ₂ < ρ₃ := by linarith
  have h31 : ρ₃ < 1 := by linarith
  have hρ1 : 0 ≤ ρ₁ := by linarith
  have hρ2 : 0 ≤ ρ₂ := by linarith
  obtain ⟨k, hk1, hk⟩ := S.hypDensity_collar_global hf i (t := ρ₀) ⟨h0r, by linarith⟩
  obtain ⟨k', hk'⟩ := hcmp ρ₀ ⟨h0r, by linarith⟩
  obtain ⟨C, hC⟩ := hdisc
  obtain ⟨M, hM0, hM⟩ := exists_norm_dbar_radCut_le hρ2 h23
  have hk0 : 0 < k := one_pos.trans_le hk1
  set m : ℝ := M * k / 2
  have hm0 : 0 ≤ m := by positivity
  refine ⟨ρ₃, h0r.trans (h01.trans (h12.trans h23)), h31, k' * (C * (k.toNNReal * k')),
    m.toNNReal * (k' * (C * (k.toNNReal * k'))), fun η hη hfin ↦ ?_⟩
  set B := N (η.lengthC S.carrier)
  -- the solution on the disc
  obtain ⟨u, hud, hsol, huN⟩ := exists_end_disc_solution hc hf hN hN' i h0r h01 h12 hk0
    (fun x hx ↦ (hk x hx).2) (fun f hfm h0 ↦ (hk' f hfm h0).1) hC hη hfin
  -- the cut off
  obtain ⟨v, hvs, hvf, hv2, hvd⟩ := exists_cutoff_lift i (h0r.trans (h01.trans h12)) h23 hud
  have hvm : MeasOn S.carrier v := measOn_of_continuousOn S.isOpen_carrier hvs.continuousOn
  have hv0 : ∀ x ∈ S.carrier, x ∉ S.funnel i ρ₀ → v x = 0 := fun x hxS hx ↦
    hv2 x hxS fun h ↦ hx (FiniteSurface.funnel_anti (h01.trans h12).le h)
  have hmem : ∀ ζ : ℂ, ρ₀ < ‖ζ‖ ∧ ‖ζ‖ < 1 →
      ψ.symm ζ ∈ S.funnel i ρ₀ ∧ ψ (ψ.symm ζ) = ζ := fun ζ hζ ↦
    (collar_symm_mem i h0r.le hζ).2
  have hvN : N v ≤ k' * N' u := by
    refine norm_le_of_le_funnel hN' h0r (fun f hfm h0 ↦ (hk' f hfm h0).2) hvm hv0 fun ζ hζ ↦ ?_
    obtain ⟨hx, hψx⟩ := hmem ζ hζ
    rw [← hψ] at hvf
    rw [hvf _ (FiniteSurface.funnel_anti h0r.le hx), hψx, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_radCut_le _ _ _)
  -- the error term
  set H : X → ℂ := (S.funnel i ρ₀).indicator (u ∘ ψ) with hH
  have hHm : MeasOn S.carrier H :=
    measOn_indicator (FiniteSurface.isOpen_funnel ρ₀) (FiniteSurface.funnel_subset_carrier ρ₀)
      (hud.continuousOn.comp (ψ.continuousOn.mono fun x hx ↦ hx.1)
        fun x hx ↦ mem_ball_zero_iff.2 hx.2.2)
  have hHN : N H ≤ k' * N' u := by
    refine norm_le_of_le_funnel hN' h0r (fun f hfm h0 ↦ (hk' f hfm h0).2) hHm
      (fun x _ hx ↦ indicator_of_notMem hx _) fun ζ hζ ↦ ?_
    obtain ⟨hx, hψx⟩ := hmem ζ hζ
    rw [hH, indicator_of_mem hx, Function.comp_apply, hψx]
  have hcu : (k' : ℝ≥0∞) * N' u ≤ (k' * (C * (k.toNNReal * k')) : ℝ≥0) * B := by
    refine (mul_le_mul' le_rfl huN).trans_eq ?_
    rw [ENNReal.ofReal]
    push_cast
    ring
  have hcoeff := fun x (hx : x ∈ S.funnel i r) ↦
    coeff_sub_dbar_cutoff (i := i) hρ1 h12 h23 hud hsol hvf hx
  refine ⟨v, (m : ℂ) • H, hvs, hHm.const_smul _, hvN.trans hcu, ?_, hvd, ?_, ?_⟩
  · refine (hN.smul_le _ _ hHm).trans ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hm0, ENNReal.ofReal,
      ENNReal.coe_mul m.toNNReal, mul_assoc]
    exact mul_le_mul' le_rfl (hHN.trans hcu)
  · intro x hx
    exact length_end_error_le i h01 h12 h23 hρ2 hk0 (fun y hy ↦ (hk y hy).1) hM0 hM hx
      (hcoeff x hx)
  · intro x hx
    have hxr : x ∈ S.funnel i r :=
      ⟨hx.1, (h0r.trans (h01.trans (h12.trans h23))).trans hx.2.1, hx.2.2⟩
    set χ : ℂ → ℂ := fun ζ ↦ (radCut ρ₂ ρ₃ ζ : ℂ) with hχ
    have e : χ =ᶠ[𝓝 (ψ x)] fun _ ↦ 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt hx.2.1] with z hz
      simp [hχ, radCut_eq_one hρ2 h23 hz.le]
    have h1 : (radCut ρ₂ ρ₃ (S.collar i x) : ℂ) = 1 := e.self_of_nhds
    refine (hcoeff x hxr).trans ?_
    rw [← hψ] at h1 ⊢
    rw [h1, dbar_congr e, dbar_const]
    ring

/-- The solution of `∂̄u = η` for data with support in a compact set: the core. -/
theorem exists_core_solution (hf : HasFunction (closure S.carrier))
    (hd : HasCompactDbar S.carrier) {N : (X → ℂ) → ℝ≥0∞} (hN : IsWeightedNorm S.carrier N)
    (hcore : CoreReduction S.carrier N) (hm : HasFiniteMultiplier S.carrier N) {K : Set X}
    (hKS : K ⊆ S.carrier) (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn S.carrier →
      (∀ x ∈ S.carrier, x ∉ K → η.length S.carrier x = 0) → N (η.lengthC S.carrier) < ⊤ →
      ∃ u : X → ℂ, IsSmoothOn S.carrier u ∧ IsDbarSol S.carrier u η ∧
        N u ≤ C * N (η.lengthC S.carrier) := by
  classical
  obtain ⟨K', hK'S, hK', Cr, hred⟩ := hcore K hKS hK
  obtain ⟨f, hfd, hfN, hf0⟩ := hm K' hK'S hK'
  obtain ⟨CK, hCK0, hCK⟩ := hd K' hK'S hK'
  have hfc : ContinuousOn f S.carrier := hfd.continuousOn
  obtain ⟨c, hc0, hcf⟩ := hK'.exists_forall_le' (a := (0 : ℝ)) (f := fun x ↦ ‖f x‖)
    ((hfc.mono hK'S).norm) fun x hx ↦ norm_pos_iff.2 (hf0 x hx)
  refine ⟨Cr + (CK / c).toNNReal * Cr * (N f).toNNReal, fun η hη h0 hfin ↦ ?_⟩
  obtain ⟨v, η', hv, hη', hvN, hdec, h0', hlen⟩ := hred η hη h0 hfin
  set B := N (η.lengthC S.carrier)
  set b : ℝ := ((Cr : ℝ≥0∞) * B).toReal
  have hbt : (Cr : ℝ≥0∞) * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hfin.ne
  have hbe : ENNReal.ofReal b = Cr * B := ENNReal.ofReal_toReal hbt
  have h00 : ∀ e ∈ charts X, ∀ x ∈ e.source ∩ S.carrier, x ∉ K' → η'.coeff e x = 0 :=
    fun e he x hx hxK ↦ Form01.coeff_eq_zero_of_length_eq_zero
      S.isOpen_carrier hf he hx.2 hx.1 (h0' x hx.2 hxK)
  set η'' := η'.mulFun fun x ↦ (f x)⁻¹ with hη''
  have hsm : η''.IsSmoothOn S.carrier := by
    refine Form01.isSmoothOn_mulFun_of_locally S.isOpen_carrier fun x hx ↦ ?_
    by_cases hxK : x ∈ K'
    · have hO : IsOpen (S.carrier ∩ f ⁻¹' {0}ᶜ) :=
        hfc.isOpen_inter_preimage S.isOpen_carrier isClosed_singleton.isOpen_compl
      refine ⟨_, hO, ⟨hx, hf0 x hxK⟩, Or.inl ⟨?_, hη'.mono inter_subset_left⟩⟩
      refine MDifferentiableOn.isSmoothOn hO fun y hy ↦ ?_
      have h1 := hfd.mdifferentiableAt (S.isOpen_carrier.mem_nhds hy.1)
      have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) (f y) := differentiableAt_inv hy.2
      exact (h2.mdifferentiableAt.comp y h1).mdifferentiableWithinAt
    · refine ⟨_, S.isOpen_carrier.inter hK'.isClosed.isOpen_compl, ⟨hx, hxK⟩,
        Or.inr fun y hy e he hye ↦ ?_⟩
      rw [h00 e he y ⟨hye, hy.1⟩ hy.2, mul_zero]
  obtain ⟨v₀, hv₀, hsol₀, hv₀b⟩ := hCK η'' hsm
    (fun e he x hx hxK ↦ by
      change (f x)⁻¹ * η'.coeff e x = 0
      rw [h00 e he x hx hxK, mul_zero])
    (b / c) (div_nonneg ENNReal.toReal_nonneg hc0.le) (fun x hx ↦ by
      rw [hη'', Form01.length_mulFun]
      by_cases hxK : x ∈ K'
      · have h1 : ENNReal.ofReal ‖(f x)⁻¹‖ ≤ ENNReal.ofReal c⁻¹ := by
          rw [norm_inv]
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ hc0 (hcf x hxK))
        refine (mul_le_mul' h1 ((hlen x hx).trans hbe.ge)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc0.le), inv_mul_eq_div]
      · rw [h0' x hx hxK, mul_zero]
        exact zero_le)
  have hfv : IsSmoothOn S.carrier (f * v₀) :=
    (contDiff_mul : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun p : ℂ × ℂ ↦ p.1 * p.2).contMDiff.comp_contMDiffOn
      ((hfd.isSmoothOn S.isOpen_carrier).prodMk_space hv₀)
  refine ⟨v + f * v₀, ContMDiffOn.add hv hfv, fun e he x hx ↦ ?_, ?_⟩
  · have h1 := (hv.isDbarSol S.isOpen_carrier) e he x hx
    have h2 := (hsol₀.holo_mul S.isOpen_carrier hfd) e he x hx
    obtain ⟨h3, h4⟩ := IsDbarSol.add (U := {x}) (u := v) (v := f * v₀) (ω := Form01.dbar v)
      (η := η''.mulFun f) (fun e' he' y hy ↦ by
        obtain rfl : y = x := hy.2
        exact (hv.isDbarSol S.isOpen_carrier) e' he' y ⟨hy.1, hx.2⟩)
      (fun e' he' y hy ↦ by
        obtain rfl : y = x := hy.2
        exact (hsol₀.holo_mul S.isOpen_carrier hfd) e' he' y ⟨hy.1, hx.2⟩) e he x ⟨hx.1, rfl⟩
    refine ⟨h3, h4.trans ?_⟩
    have h5 : f x * ((f x)⁻¹ * η'.coeff e x) = η'.coeff e x := by
      by_cases hxK : x ∈ K'
      · rw [mul_inv_cancel_left₀ (hf0 x hxK)]
      · rw [h00 e he x hx hxK, mul_zero, mul_zero]
    change dbar (v ∘ e.symm) (e x) + f x * ((f x)⁻¹ * η'.coeff e x) = η.coeff e x
    rw [h5]
    exact (hdec e he x hx).symm
  · have hvm : MeasOn S.carrier v := measOn_of_continuousOn S.isOpen_carrier hv.continuousOn
    have hfvm : MeasOn S.carrier (f * v₀) :=
      measOn_of_continuousOn S.isOpen_carrier hfv.continuousOn
    have hfm : MeasOn S.carrier f := measOn_of_continuousOn S.isOpen_carrier hfc
    have h1 : N (f * v₀) ≤ ENNReal.ofReal (CK * (b / c)) * N f := by
      refine hN.le_mul (mul_nonneg hCK0 (div_nonneg ENNReal.toReal_nonneg hc0.le)) hfvm hfm
        fun x hx ↦ ?_
      rw [Pi.mul_apply, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hv₀b x hx) (norm_nonneg _)
    have h2 : ENNReal.ofReal (CK * (b / c)) = (CK / c).toNNReal * (Cr * B) := by
      rw [show CK * (b / c) = CK / c * b by ring,
        ENNReal.ofReal_mul (div_nonneg hCK0 hc0.le), hbe]
      rfl
    refine (hN.add_le _ _ hvm hfvm).trans ((add_le_add hvN h1).trans_eq ?_)
    rw [h2, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_toNNReal hfN.ne]
    ring

end FRS
