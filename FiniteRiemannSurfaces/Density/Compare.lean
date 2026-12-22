/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.Green
public import FiniteRiemannSurfaces.Density.GlobalToLocal

/-!
# The densities of the surface and of the discs (blueprint M14, parts C-E)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

theorem C1 {R : ℝ} (hR : 1 ≤ R) {l : ℂ} (hl : l ∈ 𝔻) {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ w ∈ 𝔻, dd w l ≤ R → w ∈ U) (hu : InnerProductSpace.HarmonicOnNhd u U) :
    ∫ w, u w * kap R w l ∂areaDisc = (∫ w, kap R 0 w ∂areaDisc) * u l := sorry

/-- The mass of the kernel only sees the measure on a set which contains the disc of radius `R`
around the point. -/
private theorem discMass_eq_restrict {R : ℝ} (hR : 0 < R) {ζ : ℂ} {U : Set ℂ} (hU : MeasurableSet U)
    (hsub : ∀ w ∈ 𝔻, dd ζ w < R → w ∈ U) (μ : Measure ℂ) :
    discMass R μ ζ = discMass R (μ.restrict U) ζ := by
  have h0 : ∀ w ∈ 𝔻, ENNReal.ofReal (kap R ζ w) =
      U.indicator (fun w ↦ ENNReal.ofReal (kap R ζ w)) w := fun w hw ↦ by
    by_cases hwU : w ∈ U
    · rw [indicator_of_mem hwU]
    have hd : R ≤ dd ζ w := not_lt.1 fun h ↦ hwU (hsub w hw h)
    have hT : 0 < Real.tanh (R / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    have hg : gR R (dd ζ w) = 0 := max_eq_left (sub_nonpos.2 (Real.log_le_log hT
      (Real.tanh_strictMono.monotone (by linarith))))
    rw [indicator_of_notMem hwU, kap, hg, ite_self, ENNReal.ofReal_zero]
  unfold discMass
  rw [setLIntegral_congr_fun measurableSet_ball h0, lintegral_indicator hU,
    Measure.restrict_restrict hU, Measure.restrict_restrict measurableSet_ball, inter_comm]

/-- The mass of the kernel increases with the measure. -/
private theorem discMass_mono_measure {μ ν : Measure ℂ} (h : μ ≤ ν) (R : ℝ) (ζ : ℂ) :
    discMass R μ ζ ≤ discMass R ν ζ :=
  ENNReal.div_le_div_right (lintegral_mono' (Measure.restrict_mono subset_rfl h) le_rfl) _

/-- The mass of the kernel is additive in the measure. -/
private theorem discMass_add (μ ν : Measure ℂ) (R : ℝ) (ζ : ℂ) :
    discMass R (μ + ν) ζ = discMass R μ ζ + discMass R ν ζ := by
  unfold discMass
  rw [Measure.restrict_add, lintegral_add_measure, ENNReal.add_div]

/-- The mass of the kernel is homogeneous in the measure. -/
private theorem discMass_smul (c : ℝ≥0) (μ : Measure ℂ) (R : ℝ) (ζ : ℂ) :
    discMass R (c • μ) ζ = c * discMass R μ ζ := by
  unfold discMass
  rw [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, mul_div_assoc]

/-- E3: `LCp` is stable under a small change of the measure. -/
theorem LCp_of_measure_close {R ε s : ℝ} (hR : 3 ≤ R) (hε : 0 < ε) (hε' : ε < 1) (hs : s < 1)
    {c θ : ℝ≥0} (hc : 0 < c)
    (hθ : (θ : ℝ) ≤ ε * c / 4) {μ μ' : Measure ℂ} {s₁ : ℝ} (hs₁ : s₁ < 1)
    (h₁ : c • areaDisc.restrict {ζ | s₁ < ‖ζ‖} ≤ μ') (h₂ : μ.restrict {ζ | s₁ < ‖ζ‖} ≤ μ' +
    θ • areaDisc)
    {Λ : Set ℂ} (h : LCp R ε s Λ μ) : ∃ s' < (1 : ℝ), LCp R (ε / 2) s' Λ μ' := by
  obtain ⟨s₂, hs₂, hnear⟩ := exists_norm_lt_of_dd hs₁ R
  refine ⟨max s s₂, max_lt hs hs₂, fun ζ hζ hζ1 ↦ ?_⟩
  obtain ⟨hζs, hζs₂⟩ := max_lt_iff.1 hζ
  have hR0 : 0 < R := by linarith
  have hU : MeasurableSet {w : ℂ | s₁ < ‖w‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hres := discMass_eq_restrict hR0 hU (ζ := ζ) fun w hw hd ↦
    hnear ζ w hζs₂ hζ1 (mem_ball_zero_iff.1 hw) hd
  have hlow : (c : ℝ≥0∞) * discMass R areaDisc ζ ≤ discMass R μ' ζ := by
    rw [hres areaDisc, ← discMass_smul]
    exact discMass_mono_measure h₁ _ _
  have hθ' : (θ : ℝ≥0∞) ≤ ENNReal.ofReal (ε / 4) * c := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := c),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hup : discMass R μ ζ ≤ ENNReal.ofReal (1 + ε / 4) * discMass R μ' ζ := by
    have h3 : discMass R μ ζ ≤ discMass R μ' ζ + θ * discMass R areaDisc ζ := by
      rw [hres μ, ← discMass_smul, ← discMass_add]
      exact discMass_mono_measure h₂ _ _
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
    refine h3.trans (add_le_add le_rfl ((mul_le_mul_left hθ' _).trans ?_))
    rw [mul_assoc]
    exact mul_le_mul_right hlow _
  refine (h ζ hζs hζ1).trans ((mul_le_mul_right hup _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by nlinarith)) _

/-- A property which holds, for all large radii, near the unit circle. -/
private def Eventual (Q : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ s < 1, Q R ε s

/-- Two eventual properties which agree near the unit circle are equivalent. -/
private theorem eventual_congr {Q Q' : ℝ → ℝ → ℝ → Prop}
    (hQ : ∀ R ε s s', s ≤ s' → Q R ε s → Q R ε s')
    (hQ' : ∀ R ε s s', s ≤ s' → Q' R ε s → Q' R ε s')
    (h : ∀ R > 0, ∃ s₂ < (1 : ℝ), ∀ ε s, s₂ ≤ s → (Q R ε s ↔ Q' R ε s)) :
    Eventual Q ↔ Eventual Q' := by
  have key : ∀ A B : ℝ → ℝ → ℝ → Prop, (∀ R ε s s', s ≤ s' → A R ε s → A R ε s') →
      (∀ R > 0, ∃ s₂ < (1 : ℝ), ∀ ε s, s₂ ≤ s → (A R ε s → B R ε s)) →
      Eventual A → Eventual B := by
    rintro A B hA hAB ⟨ε, hε, R₁, hR⟩
    refine ⟨ε, hε, max R₁ 1, fun R hR' ↦ ?_⟩
    obtain ⟨s, hs, hAs⟩ := hR R ((le_max_left _ _).trans hR')
    obtain ⟨s₂, hs₂, h₂⟩ := hAB R (one_pos.trans_le ((le_max_right _ _).trans hR'))
    exact ⟨max s s₂, max_lt hs hs₂,
      h₂ ε _ (le_max_right _ _) (hA R ε s _ (le_max_left _ _) hAs)⟩
  refine ⟨key Q Q' hQ fun R hR ↦ ?_, key Q' Q hQ' fun R hR ↦ ?_⟩
  · obtain ⟨s₂, hs₂, h₂⟩ := h R hR
    exact ⟨s₂, hs₂, fun ε s hs ↦ (h₂ ε s hs).1⟩
  · obtain ⟨s₂, hs₂, h₂⟩ := h R hR
    exact ⟨s₂, hs₂, fun ε s hs ↦ (h₂ ε s hs).2⟩

/-- Finitely many eventual properties hold with common constants. -/
private theorem eventual_forall {n : ℕ} (hn : 0 < n) {Q : Fin n → ℝ → ℝ → ℝ → Prop}
    (hε : ∀ i R ε ε' s, ε' ≤ ε → Q i R ε s → Q i R ε' s)
    (hs : ∀ i R ε s s', s ≤ s' → Q i R ε s → Q i R ε s') :
    Eventual (fun R ε s ↦ ∀ i, Q i R ε s) ↔ ∀ i, Eventual (Q i) := by
  constructor
  · rintro ⟨ε, hε0, R₁, hR⟩ i
    refine ⟨ε, hε0, R₁, fun R hR' ↦ ?_⟩
    obtain ⟨s, hs1, h⟩ := hR R hR'
    exact ⟨s, hs1, h i⟩
  intro h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  choose ε hε0 R₁ hR using h
  refine ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff hne).2 fun i _ ↦ hε0 i,
    Finset.univ.sup' hne R₁, fun R hR' ↦ ?_⟩
  choose t ht h using fun i ↦ hR i R ((Finset.le_sup' R₁ (Finset.mem_univ i)).trans hR')
  exact ⟨Finset.univ.sup' hne t, (Finset.sup'_lt_iff hne).2 fun i _ ↦ ht i, fun i ↦
    hs i _ _ _ _ (Finset.le_sup' t (Finset.mem_univ i))
      (hε i _ _ _ _ (Finset.inf'_le ε (Finset.mem_univ i)) (h i))⟩

/-- `LCp` persists when the collar shrinks. -/
private theorem LCp_mono {R ε s s' : ℝ} {Λ : Set ℂ} {μ : Measure ℂ} (h : s ≤ s')
    (hl : LCp R ε s Λ μ) : LCp R ε s' Λ μ := fun ζ hζ ↦ hl ζ (h.trans_lt hζ)

/-- `LCm` persists when the collar shrinks. -/
private theorem LCm_mono {R ε s s' : ℝ} {Λ : Set ℂ} {μ : Measure ℂ} (h : s ≤ s')
    (hl : LCm R ε s Λ μ) : LCm R ε s' Λ μ := fun ζ hζ ↦ hl ζ (h.trans_lt hζ)

/-- `LCp` persists when the margin decreases. -/
private theorem LCp_anti {R ε ε' s : ℝ} {Λ : Set ℂ} {μ : Measure ℂ} (h : ε' ≤ ε)
    (hl : LCp R ε s Λ μ) : LCp R ε' s Λ μ := fun ζ hζ hζ1 ↦
  (hl ζ hζ hζ1).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)

/-- `LCm` persists when the margin decreases. -/
private theorem LCm_anti {R ε ε' s : ℝ} {Λ : Set ℂ} {μ : Measure ℂ} (h : ε' ≤ ε)
    (hl : LCm R ε s Λ μ) : LCm R ε' s Λ μ := fun ζ hζ hζ1 ↦
  (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _).trans (hl ζ hζ hζ1)

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

include hS hH

theorem C3 {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ R ε s η : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε < 1) (hs : s < 1)
    (hη : 0 < η)
    (h : ∀ i, LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) ≤
        ENNReal.ofReal (1 - ε) * ((∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 *
        Real.pi)) +
          ENNReal.ofReal (η * r + C) := sorry

theorem C4 {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ R ε s η : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (hR : 1 ≤ R) (hε : 0 < ε) (hs : s < 1) (hη : 0 < η)
    (h : ∀ i, LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ENNReal.ofReal (1 + ε) * ((∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 *
      Real.pi)) ≤
        ∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) + ENNReal.ofReal (η *
        r + C) := sorry

theorem upperDensity_lt_one_of_LCp {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1)
    (h : ∃ ε > 0, ∃ R ≥ 1, ∃ s < 1, ∀ i, LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    upperDensity S.carrier μ Λ < 1 := sorry

theorem one_lt_lowerDensity_of_LCm {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1)
    (h : ∃ ε > 0, ∃ R ≥ 1, ∃ s < 1, ∀ i, LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    1 < lowerDensity S.carrier μ Λ := sorry

/-- **E1.** The upper density is less than one if and only if `LCp` holds near every end for all
large radii. -/
theorem upperDensity_lt_one_iff {μ : Measure X} {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hb : HasBoundedLaplacian S.carrier μ)
    (hs : IsUniformlySeparated S.carrier Λ) (s₀ : ℝ) (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) :
    upperDensity S.carrier μ Λ < 1 ↔ ∃ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ s < 1, ∀ i,
      LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ) := by
  refine ⟨LCp_of_upperDensity_lt_one S hS hH hb hΛ hs h₀ h₁, fun ⟨ε, hε, R₁, h⟩ ↦ ?_⟩
  obtain ⟨t, ht, hLC⟩ := h (max R₁ 1) (le_max_left _ _)
  exact upperDensity_lt_one_of_LCp S hS hH hb hΛ hs h₀ h₁
    ⟨ε, hε, max R₁ 1, le_max_right _ _, t, ht, hLC⟩

/-- **E1.** The lower density is larger than one if and only if `LCm` holds near every end for all
large radii. -/
theorem one_lt_lowerDensity_iff {μ : Measure X} {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hb : HasBoundedLaplacian S.carrier μ)
    (hs : IsUniformlySeparated S.carrier Λ) (s₀ : ℝ) (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) :
    1 < lowerDensity S.carrier μ Λ ↔ ∃ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ s < 1, ∀ i,
      LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ) := by
  refine ⟨LCm_of_one_lt_lowerDensity S hS hH hb hΛ hs h₀ h₁, fun ⟨ε, hε, R₁, h⟩ ↦ ?_⟩
  obtain ⟨t, ht, hLC⟩ := h (max R₁ 1) (le_max_left _ _)
  exact one_lt_lowerDensity_of_LCm S hS hH hb hΛ hs h₀ h₁
    ⟨ε, hε, max R₁ 1, le_max_right _ _, t, ht, hLC⟩

/-- **E2.** The conditions on the densities of the surface are those on the densities of the discs
of its ends. -/
theorem density_iff_disc {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ s₁ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ :
    s₀ < 1) (hs₁ : s₁ < 1)
    (μ' : Fin S.numEnds → Measure ℂ)
    (hb' : ∀ i, HasBoundedLaplacian 𝔻 (μ' i))
    (he : ∀ i, (μ' i).restrict {ζ | s₁ < ‖ζ‖} = (S.push i s₀ μ).restrict {ζ | s₁ < ‖ζ‖}) :
    (upperDensity S.carrier μ Λ < 1 ↔ ∀ i, upperDensity 𝔻 (μ' i) (S.pts i s₀ Λ) < 1) ∧
    (1 < lowerDensity S.carrier μ Λ ↔ ∀ i, 1 < lowerDensity 𝔻 (μ' i) (S.pts i s₀ Λ)) := by
  -- the disc as a surface
  have hs₀ : 0 < s₀ := (S.inner_mem ⟨0, S.numEnds_pos⟩).1.trans (h₀ _)
  have hρ : s₀ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hs₀, by linarith⟩
  set D := unitDisc (s₀ / 2) hρ
  have hDS : IsCompact (closure D.carrier) := (isBounded_ball (x := (0 : ℂ))).isCompact_closure
  have hDH : HasFunction (closure D.carrier) := by
    change HasFunction (closure (ball (0 : ℂ) 1))
    rw [closure_ball _ one_ne_zero]
    exact hasFunction_closedBall
  have hD₀ : ∀ j, D.inner j < s₀ := fun _ ↦ half_lt_self hs₀
  set F : Set ℂ := {w | s₀ < ‖w‖ ∧ ‖w‖ < 1}
  have hfun : ∀ j, D.funnel j s₀ = F := fun j ↦ by
    ext x
    change ((s₀ / 2 < ‖x‖ ∧ ‖x‖ < (s₀ / 2)⁻¹) ∧ s₀ < ‖x‖ ∧ ‖x‖ < 1) ↔ s₀ < ‖x‖ ∧ ‖x‖ < 1
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(half_lt_self hs₀).trans h.1, h.2.trans ?_⟩, h⟩⟩
    exact (one_lt_inv₀ hρ.1).2 hρ.2
  -- the points of the collars
  have hpts : ∀ i, S.pts i s₀ Λ ⊆ F := by
    rintro i _ ⟨x, hx, rfl⟩
    exact hx.2.2
  have hptsD : ∀ i j, D.pts j s₀ (S.pts i s₀ Λ) = S.pts i s₀ Λ := fun i j ↦ by
    change id '' (S.pts i s₀ Λ ∩ D.funnel j s₀) = S.pts i s₀ Λ
    rw [image_id, hfun, inter_eq_left.2 (hpts i)]
  have hpushD : ∀ i j, D.push j s₀ (μ' i) = (μ' i).restrict F := fun i j ↦ by
    change ((μ' i).restrict (D.funnel j s₀)).map id = (μ' i).restrict F
    rw [Measure.map_id, hfun]
  have hsub : ∀ i, S.pts i s₀ Λ ⊆ 𝔻 := fun i w hw ↦ mem_ball_zero_iff.2 (hpts i hw).2
  have hsep' : ∀ i, IsUniformlySeparated 𝔻 (S.pts i s₀ Λ) := fun i ↦ by
    obtain ⟨δ, hδ, h⟩ := (A5 S hS hH hΛ hsep).2 s₀ h₁ h₀
    refine ⟨δ / 2, half_pos hδ, fun a ha b hb hab ↦ disjoint_left.2 fun w hwa hwb ↦ ?_⟩
    have ha1 := hsub i ha
    have hb1 := hsub i hb
    have hdist : ∀ l ∈ 𝔻, w ∈ hypDisc 𝔻 l (δ / 2) → dd l w < δ / 2 := fun l hl hwl ↦ by
      have h2 := hwl.2
      rwa [hypEDist_ball_zero_one (mem_ball_zero_iff.1 hl) (mem_ball_zero_iff.1 hwl.1),
        ENNReal.ofReal_lt_ofReal_iff (half_pos hδ)] at h2
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hwa.1
    have htri := dD_triangle (mem_ball_zero_iff.1 ha1) hw1 (mem_ball_zero_iff.1 hb1)
    rw [dD_comm w b] at htri
    linarith [h i a ha b hb hab, hdist a ha1 hwa, hdist b hb1 hwb]
  -- near the unit circle the two measures give the same masses
  have hmass : ∀ i, ∀ R > 0, ∃ s₂ < (1 : ℝ), ∀ ζ : ℂ, s₂ < ‖ζ‖ → ‖ζ‖ < 1 →
      discMass R ((μ' i).restrict F) ζ = discMass R (S.push i s₀ μ) ζ := by
    intro i R hR
    obtain ⟨s₂, hs₂, hnear⟩ := exists_norm_lt_of_dd (max_lt h₁ hs₁) R
    refine ⟨s₂, hs₂, fun ζ hζ hζ1 ↦ ?_⟩
    set U : Set ℂ := {w | max s₀ s₁ < ‖w‖ ∧ ‖w‖ < 1}
    have hUm : MeasurableSet U := ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
    have hres := discMass_eq_restrict hR hUm (ζ := ζ) fun w hw hd ↦
      ⟨hnear ζ w hζ hζ1 (mem_ball_zero_iff.1 hw) hd, mem_ball_zero_iff.1 hw⟩
    have hUF : U ⊆ F := fun w hw ↦ ⟨(le_max_left _ _).trans_lt hw.1, hw.2⟩
    have hU₁ : U ⊆ {w | s₁ < ‖w‖} := fun w hw ↦ (le_max_right s₀ s₁).trans_lt hw.1
    rw [hres ((μ' i).restrict F), hres (S.push i s₀ μ),
      Measure.restrict_restrict_of_subset hUF, ← Measure.restrict_restrict_of_subset hU₁, he i,
      Measure.restrict_restrict_of_subset hU₁]
  refine ⟨?_, ?_⟩
  · have hdisc : ∀ i, upperDensity 𝔻 (μ' i) (S.pts i s₀ Λ) < 1 ↔
        Eventual fun R ε s ↦ LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ) := fun i ↦ by
      have h := upperDensity_lt_one_iff D hDS hDH (μ := μ' i) (hsub i) (hb' i) (hsep' i) s₀ hD₀ h₁
      have : Nonempty (Fin D.numEnds) := ⟨⟨0, D.numEnds_pos⟩⟩
      simp only [hptsD, hpushD, forall_const] at h
      refine h.trans (eventual_congr (fun _ _ _ _ ↦ LCp_mono) (fun _ _ _ _ ↦ LCp_mono)
        fun R hR ↦ ?_)
      obtain ⟨s₂, hs₂, h₂⟩ := hmass i R hR
      refine ⟨s₂, hs₂, fun ε s hs ↦ forall_congr' fun ζ ↦ forall_congr' fun hζ ↦
        forall_congr' fun hζ1 ↦ ?_⟩
      rw [h₂ ζ (hs.trans_lt hζ) hζ1]
    rw [upperDensity_lt_one_iff S hS hH hΛ hb hsep s₀ h₀ h₁, forall_congr' hdisc]
    exact eventual_forall S.numEnds_pos (fun _ _ _ _ _ ↦ LCp_anti) fun _ _ _ _ _ ↦ LCp_mono
  · have hdisc : ∀ i, 1 < lowerDensity 𝔻 (μ' i) (S.pts i s₀ Λ) ↔
        Eventual fun R ε s ↦ LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ) := fun i ↦ by
      have h := one_lt_lowerDensity_iff D hDS hDH (μ := μ' i) (hsub i) (hb' i) (hsep' i) s₀ hD₀ h₁
      have : Nonempty (Fin D.numEnds) := ⟨⟨0, D.numEnds_pos⟩⟩
      simp only [hptsD, hpushD, forall_const] at h
      refine h.trans (eventual_congr (fun _ _ _ _ ↦ LCm_mono) (fun _ _ _ _ ↦ LCm_mono)
        fun R hR ↦ ?_)
      obtain ⟨s₂, hs₂, h₂⟩ := hmass i R hR
      refine ⟨s₂, hs₂, fun ε s hs ↦ forall_congr' fun ζ ↦ forall_congr' fun hζ ↦
        forall_congr' fun hζ1 ↦ ?_⟩
      rw [h₂ ζ (hs.trans_lt hζ) hζ1]
    rw [one_lt_lowerDensity_iff S hS hH hΛ hb hsep s₀ h₀ h₁, forall_congr' hdisc]
    exact eventual_forall S.numEnds_pos (fun _ _ _ _ _ ↦ LCm_anti) fun _ _ _ _ _ ↦ LCm_mono

end FRS.Density
