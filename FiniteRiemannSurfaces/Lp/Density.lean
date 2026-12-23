/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Lp.Tools

/-!
# Tools for Theorem 16: the densities (blueprint M16)

The behaviour of the upper density under a multiple of the measure, and the transfer of the local
condition near the boundary of the disc between two measures that are close there.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS

open Disc Density

/-- Multiplying the measure of the weight by `c` divides the upper density by `c`. -/
theorem upperDensity_const_mul {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [MeasurableSpace X] (S : Set X) (μ : Measure X) (Λ : Set X) {c : ℝ≥0} (hc : c ≠ 0) :
    upperDensity S (c • μ) Λ = (c : ℝ≥0∞)⁻¹ * upperDensity S μ Λ := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc
  have h : ∀ r z, densityRatio S (c • μ) Λ r z = (c : ℝ≥0∞)⁻¹ * densityRatio S μ Λ r z := by
    intro r z
    unfold densityRatio
    rw [show c • μ = (c : ℝ≥0∞) • μ from rfl, Measure.restrict_smul, lintegral_smul_measure,
      smul_eq_mul, mul_div_assoc, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top), mul_assoc]
    exact congrArg ((c : ℝ≥0∞)⁻¹ * ·) ENNReal.div_eq_inv_mul.symm
  unfold upperDensity
  simp only [h, ← ENNReal.mul_iSup]
  exact ENNReal.limsup_const_mul_of_ne_top (ENNReal.inv_ne_top.2 hc0)

/-! ### Measures -/

/-- A sigma-finite measure can be cancelled in an inequality of measures. -/
theorem le_of_add_le_add_sigmaFinite {α : Type*} [MeasurableSpace α] {μ ν κ : Measure α}
    [SigmaFinite κ] (h : μ + κ ≤ ν + κ) : μ ≤ ν := by
  refine Measure.le_iff.2 fun s _ ↦ ?_
  have hmono : Monotone fun n ↦ s ∩ spanningSets κ n := fun _ _ hmn ↦
    inter_subset_inter_right _ (monotone_spanningSets κ hmn)
  have hU : ⋃ n, s ∩ spanningSets κ n = s := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  rw [← hU, hmono.measure_iUnion, hmono.measure_iUnion]
  refine iSup_mono fun n ↦ ?_
  have h1 := h (s ∩ spanningSets κ n)
  rw [add_apply, add_apply] at h1
  exact (ENNReal.add_le_add_iff_right
    ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top κ n)).ne).1 h1

/-- A multiple of measures respects the order. -/
theorem nnreal_smul_measure_le {α : Type*} [MeasurableSpace α] (c : ℝ≥0) {μ ν : Measure α}
    (h : μ ≤ ν) : c • μ ≤ c • ν :=
  Measure.le_iff'.2 fun s ↦ by
    change (c : ℝ≥0∞) * μ s ≤ c * ν s
    exact mul_le_mul_right (h s) _

/-- The area of the disc is sigma-finite. -/
theorem sigmaFinite_areaDisc : SigmaFinite areaDisc := by
  have : SigmaFinite AnalysisToolkit.hyperbolicArea :=
    SigmaFinite.withDensity_of_ne_top (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  unfold areaDisc
  infer_instance

/-- If `p M + H = Q + N` and `Q` is close to `H`, then `M` and `N / p` are close. -/
theorem measure_close_of_add_eq {α : Type*} [MeasurableSpace α] {M H Q N : Measure α}
    [SigmaFinite H] {p θ : ℝ≥0} (hp : p ≠ 0) (heq : p • M + H = Q + N)
    (hQ : Q ≤ (1 + θ) • H) (hH : (1 + θ)⁻¹ • H ≤ Q) :
    M ≤ p⁻¹ • N + (p⁻¹ * (θ * (1 + θ))) • H ∧ p⁻¹ • N ≤ M + (p⁻¹ * (θ * (1 + θ))) • H := by
  have h1θ : (1 + θ) ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have hQsf : SigmaFinite Q := by
    have : SigmaFinite ((1 + θ) • H) := inferInstance
    exact Measure.sigmaFinite_of_le _ hQ
  have hHQ : H ≤ (1 + θ) • Q := by
    have := nnreal_smul_measure_le (1 + θ) hH
    rwa [smul_smul, mul_inv_cancel₀ h1θ, one_smul] at this
  have key : ∀ x : Measure α, p⁻¹ • (p • x) = x := fun x ↦ by
    rw [smul_smul, inv_mul_cancel₀ hp, one_smul]
  have a : p • M ≤ N + (θ * (1 + θ)) • H := by
    have h1 : p • M + H ≤ (N + θ • H) + H := by
      rw [heq]
      refine (add_le_add_left hQ N).trans_eq ?_
      rw [add_smul, one_smul]
      abel
    refine (le_of_add_le_add_sigmaFinite h1).trans (add_le_add_right ?_ _)
    refine Measure.le_iff'.2 fun s ↦ ?_
    change (θ : ℝ≥0∞) * H s ≤ ((θ * (1 + θ) : ℝ≥0) : ℝ≥0∞) * H s
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_mul_of_one_le_right zero_le le_self_add)) _
  have b : N ≤ p • M + (θ * (1 + θ)) • H := by
    have h1 : N + Q ≤ (p • M + (θ * (1 + θ)) • H) + Q := by
      rw [add_comm N, ← heq]
      have h2 : H ≤ Q + (θ * (1 + θ)) • H := by
        refine hHQ.trans ?_
        rw [add_smul, one_smul, mul_smul]
        exact add_le_add_right (nnreal_smul_measure_le θ hQ) _
      refine (add_le_add_right h2 _).trans_eq ?_
      abel
    exact le_of_add_le_add_sigmaFinite h1
  constructor
  · have := nnreal_smul_measure_le p⁻¹ a
    rwa [key, smul_add, smul_smul p⁻¹ (θ * (1 + θ))] at this
  · have := nnreal_smul_measure_le p⁻¹ b
    rwa [smul_add, key, smul_smul p⁻¹ (θ * (1 + θ))] at this

/-! ### The local condition near the boundary -/

/-- The local condition near the boundary for the upper density, for all large radii. -/
def EventuallyLCp (Λ : Set ℂ) (μ : Measure ℂ) : Prop :=
  ∃ ε > (0 : ℝ), ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ s < (1 : ℝ), LCp R ε s Λ μ

/-- The local condition is monotone in the two parameters `ε` and `s`. -/
theorem LCp.mono {R ε ε' s s' : ℝ} {Λ : Set ℂ} {μ : Measure ℂ} (h : LCp R ε s Λ μ)
    (hε : ε' ≤ ε) (hs : s ≤ s') : LCp R ε' s' Λ μ := fun ζ h1 h2 ↦
  (h ζ (hs.trans_lt h1) h2).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)

/-- The local condition passes to a measure that is close near the boundary. -/
theorem EventuallyLCp.of_close {Λ : Set ℂ} {μ μ' : Measure ℂ} {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ θ : ℝ≥0, 0 < θ → ∃ s₁ < (1 : ℝ), c • areaDisc.restrict {ζ | s₁ < ‖ζ‖} ≤ μ' ∧
      μ.restrict {ζ | s₁ < ‖ζ‖} ≤ μ' + θ • areaDisc)
    (hμ : EventuallyLCp Λ μ) : EventuallyLCp Λ μ' := by
  obtain ⟨ε, hε, R₁, hR⟩ := hμ
  set ε₀ := min ε (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min hε one_half_pos
  have hε₁ : ε₀ < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  set θ : ℝ≥0 := ε₀.toNNReal * c / 4
  have hθ0 : 0 < θ := div_pos (mul_pos (Real.toNNReal_pos.2 hε₀) hc) four_pos
  have hθ : (θ : ℝ) ≤ ε₀ * c / 4 := by
    simp only [θ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal ε₀ hε₀.le, le_refl]
  obtain ⟨s₁, hs₁, h₁, h₂⟩ := h θ hθ0
  refine ⟨ε₀ / 2, half_pos hε₀, max R₁ 3, fun R hR3 ↦ ?_⟩
  obtain ⟨s, hs, hL⟩ := hR R ((le_max_left _ _).trans hR3)
  exact LCp_of_measure_close ((le_max_right _ _).trans hR3) hε₀ hε₁ hs hθ hs₁ h₁ h₂
    (LCp.mono hL (min_le_left _ _) le_rfl)

/-- The kernel vanishes beyond the radius. -/
private theorem dd_lt_of_kap_ne_zero {R : ℝ} (hR : 0 < R) {z w : ℂ} (h : kap R z w ≠ 0) :
    dd z w < R := by
  by_contra hd
  rw [not_lt] at hd
  refine h ?_
  rw [kap]
  split_ifs
  swap
  · rfl
  have ht : 0 < Real.tanh (R / 2) := by
    have := Real.tanh_strictMono (half_pos hR)
    rwa [Real.tanh_zero] at this
  refine max_eq_left (sub_nonpos.2 (Real.log_le_log ht ?_))
  exact Real.tanh_strictMono.monotone (by linarith)

/-- Near the boundary the local condition only sees what is near the boundary. -/
theorem exists_local_eq {R t : ℝ} (hR : 0 < R) (ht : t ∈ Ico (0 : ℝ) 1) {Λ : Set ℂ}
    (hΛ : Λ ⊆ ball 0 1) (μ : Measure ℂ) :
    ∃ s₂ < (1 : ℝ), ∀ ζ : ℂ, s₂ < ‖ζ‖ → ‖ζ‖ < 1 →
      discSum R (Λ ∩ {w | t < ‖w‖ ∧ ‖w‖ < 1}) ζ = discSum R Λ ζ ∧
      discMass R (μ.restrict {w | t < ‖w‖ ∧ ‖w‖ < 1}) ζ = discMass R μ ζ := by
  set A := {w : ℂ | t < ‖w‖ ∧ ‖w‖ < 1}
  refine ⟨Real.tanh (Real.artanh t + R / 2), Real.tanh_lt_one _, fun ζ h1 h2 ↦ ?_⟩
  have hζ : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h2
  have htI : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hfar : ∀ w ∈ ball (0 : ℂ) 1, kap R ζ w ≠ 0 → w ∈ A := by
    intro w hw hk
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    refine ⟨?_, hw1⟩
    by_contra hwt
    rw [not_lt] at hwt
    have hd := dd_lt_of_kap_ne_zero hR hk
    have h3 := dd_triangle (z := 0) (w := ζ) (u := w) (mem_ball_self one_pos) hζ hw
    rw [dd_zero_left, dd_zero_left, dd_symm w ζ] at h3
    have h4 : Real.artanh ‖w‖ ≤ Real.artanh t := Real.strictMonoOn_artanh.monotoneOn
      ⟨lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _), hw1⟩ htI hwt
    have h5 := Real.strictMonoOn_artanh ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      ⟨lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _), h2⟩ h1
    rw [Real.artanh_tanh] at h5
    linarith
  constructor
  · unfold discSum
    rw [tsum_subtype (Λ ∩ A) fun w ↦ ENNReal.ofReal (kap R ζ w),
      tsum_subtype Λ fun w ↦ ENNReal.ofReal (kap R ζ w)]
    refine tsum_congr fun w ↦ ?_
    by_cases hw : w ∈ Λ
    swap
    · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ Λ ∩ A from fun h ↦ hw h.1)]
    rw [indicator_of_mem hw]
    by_cases hwA : w ∈ A
    · exact indicator_of_mem (mem_inter hw hwA) _
    · have h0 : kap R ζ w = 0 := by_contra fun h ↦ hwA (hfar w (hΛ hw) h)
      rw [indicator_of_notMem (show w ∉ Λ ∩ A from fun h ↦ hwA h.2), h0, ENNReal.ofReal_zero]
  · unfold discMass
    have hAm : MeasurableSet A := ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
    have hAD : A ⊆ 𝔻 := fun w hw ↦ mem_ball_zero_iff.2 hw.2
    have hres : (μ.restrict A).restrict 𝔻 = μ.restrict A := by
      rw [Measure.restrict_restrict (show MeasurableSet 𝔻 from measurableSet_ball),
        inter_eq_right.2 hAD]
    rw [hres]
    congr 1
    refine (setLIntegral_eq_of_vanish (show MeasurableSet 𝔻 from measurableSet_ball) hAm hAD
      fun w hw hwA ↦ ?_).symm
    have h0 : kap R ζ w = 0 := by_contra fun h ↦ hwA (hfar w hw h)
    rw [h0, ENNReal.ofReal_zero]

/-- The local condition for the part of the set and of the measure near the boundary. -/
theorem eventuallyLCp_restrict_iff {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {Λ : Set ℂ}
    (hΛ : Λ ⊆ ball 0 1) (μ : Measure ℂ) :
    EventuallyLCp (Λ ∩ {w | t < ‖w‖ ∧ ‖w‖ < 1}) (μ.restrict {w | t < ‖w‖ ∧ ‖w‖ < 1}) ↔
      EventuallyLCp Λ μ := by
  have key : ∀ ε R : ℝ, 0 < R →
      ((∃ s < (1 : ℝ), LCp R ε s (Λ ∩ {w | t < ‖w‖ ∧ ‖w‖ < 1})
        (μ.restrict {w | t < ‖w‖ ∧ ‖w‖ < 1})) ↔ ∃ s < (1 : ℝ), LCp R ε s Λ μ) := by
    intro ε R hR
    obtain ⟨s₂, hs₂, h⟩ := exists_local_eq hR ht hΛ μ
    constructor
    · rintro ⟨s, hs, hL⟩
      refine ⟨max s s₂, max_lt hs hs₂, fun ζ h1 h2 ↦ ?_⟩
      obtain ⟨e1, e2⟩ := h ζ ((le_max_right _ _).trans_lt h1) h2
      rw [← e1, ← e2]
      exact hL ζ ((le_max_left _ _).trans_lt h1) h2
    · rintro ⟨s, hs, hL⟩
      refine ⟨max s s₂, max_lt hs hs₂, fun ζ h1 h2 ↦ ?_⟩
      obtain ⟨e1, e2⟩ := h ζ ((le_max_right _ _).trans_lt h1) h2
      rw [e1, e2]
      exact hL ζ ((le_max_left _ _).trans_lt h1) h2
  have hpos : ∀ R₁ R : ℝ, max R₁ 1 ≤ R → 0 < R := fun _ _ h ↦
    one_pos.trans_le ((le_max_right _ _).trans h)
  constructor
  · rintro ⟨ε, hε, R₁, h⟩
    exact ⟨ε, hε, max R₁ 1, fun R hR ↦
      (key ε R (hpos _ _ hR)).1 (h R ((le_max_left _ _).trans hR))⟩
  · rintro ⟨ε, hε, R₁, h⟩
    exact ⟨ε, hε, max R₁ 1, fun R hR ↦
      (key ε R (hpos _ _ hR)).2 (h R ((le_max_left _ _).trans hR))⟩

/-- In the disc, the upper density is less than one if and only if the local condition near the
boundary holds. -/
theorem upperDensity_disc_lt_one_iff {Φ : ℂ → ℝ} {m : Measure ℂ} (h : IsDiscWeight Φ m)
    {Λ : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hΛ : Sep δ Λ) :
    upperDensity (ball (0 : ℂ) 1) m Λ < 1 ↔ EventuallyLCp Λ m := by
  have hρ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  set t : ℝ := 3 / 4 with ht
  have hg := isGoodPair_unitDisc hρ h
  have key := upperDensity_lt_one_iff (unitDisc (1 / 2) hρ) hg.isCompact_closure hg.hasFunction
    (μ := m) (Λ := Λ) hΛ.1 hg.bounded (isUniformlySeparated_of_sep hδ hΛ) t
    (fun _ ↦ show (1 / 2 : ℝ) < t by norm_num [ht]) (by norm_num [ht])
  have hfun : ∀ j, (unitDisc (1 / 2) hρ).funnel j t = {w : ℂ | t < ‖w‖ ∧ ‖w‖ < 1} := by
    intro j
    ext w
    refine ⟨fun hw ↦ hw.2, fun hw ↦ ⟨?_, hw⟩⟩
    refine ⟨lt_trans (by norm_num [ht]) hw.1, hw.2.trans (by norm_num)⟩
  have hpts : ∀ j, (unitDisc (1 / 2) hρ).pts j t Λ = Λ ∩ {w | t < ‖w‖ ∧ ‖w‖ < 1} := by
    intro j
    rw [FiniteSurface.pts, hfun]
    exact image_id _
  have hpush : ∀ j, (unitDisc (1 / 2) hρ).push j t m
      = m.restrict {w | t < ‖w‖ ∧ ‖w‖ < 1} := by
    intro j
    rw [FiniteSurface.push, hfun]
    exact Measure.map_id
  simp only [hpts, hpush] at key
  refine key.trans (Iff.trans ?_ (eventuallyLCp_restrict_iff (t := t)
    (by constructor <;> norm_num [ht]) hΛ.1 m))
  have : Nonempty (Fin (unitDisc (1 / 2) hρ).numEnds) := ⟨⟨0, (unitDisc (1 / 2) hρ).numEnds_pos⟩⟩
  simp only [forall_const, EventuallyLCp]

end FRS
