/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.LocalTools

/-!
# From the local conditions near the ends to the densities of the surface (blueprint M14, C3-C5)

The Green function `P` of a large hyperbolic disc of the surface is averaged, in the collar of
each end, with the kernel of a fixed radius. This does not change it except in the bad set, whose
contribution is small by part B. So the local conditions `LCp`, `LCm` give the inequalities between
the sum of `P` over the sequence and its integral, and hence the densities.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex AnalysisToolkit
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

include hS hH

/-! ### Steps common to C3 and C4 -/

omit hS hH [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- A good point of the collar `i` whose coordinate is beyond `s₀` has coordinate beyond `s₁`. -/
private theorem lt_norm_of_mem_goodSet {s₀ s₁ D r : ℝ} (h₀ : ∀ i, S.inner i < s₀) {z : X}
    {i : Fin S.numEnds} {w : ℂ} (hw : s₀ < ‖w‖) (hw1 : ‖w‖ < 1)
    (hg : (S.collar i).symm w ∈ goodSet S s₁ D r z) : s₁ < ‖w‖ := by
  have ht := (collar_coord S h₀ i hw hw1).1
  obtain ⟨j, hj⟩ := mem_iUnion.1 hg.1
  rcases eq_or_ne j i with rfl | hne
  · have := hj.2.1
    rwa [(S.collar j).right_inv ht] at this
  · exact ((S.disjoint_collar hne).le_bot ⟨hj.1, (S.collar i).map_target ht⟩).elim

omit hS hH [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
/-- The integral of the kernel against the push-forward of `μ` to a collar is `2π` times the
mass of the disc. -/
private theorem lintegral_ek_push (μ : Measure X) (i : Fin S.numEnds) (s₀ R : ℝ) (ζ : ℂ) :
    ∫⁻ w, ek R ζ w ∂S.push i s₀ μ =
      ENNReal.ofReal (2 * Real.pi) * discMass R (S.push i s₀ μ) ζ := by
  have hres : (S.push i s₀ μ).restrict 𝔻 = S.push i s₀ μ :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_push_mem S i s₀ μ).mono fun w hw ↦ mem_ball_zero_iff.2 hw.2)
  rw [discMass, hres, ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
    ENNReal.ofReal_ne_top]
  rfl

omit hS hH [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The integral of a function times the counting sum of `Γ` is the sum over `Γ` of its
integrals against the kernel. -/
private theorem lintegral_mul_discSum {ν : Measure ℂ} {Γ : Set ℂ} (hΓ : Γ.Countable)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) (R : ℝ) :
    ∫⁻ ζ, f ζ * discSum R Γ ζ ∂ν = ∑' w : Γ, ∫⁻ ζ, f ζ * ek R ζ w ∂ν := by
  have : Countable Γ := hΓ.to_subtype
  unfold discSum
  simp_rw [← ENNReal.tsum_mul_left]
  exact lintegral_tsum fun w ↦ (hf.mul ((measurable_ek_uncurry R).comp
    (measurable_id.prodMk measurable_const))).aemeasurable

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- At the good centres the average of `P` with the kernel is at least `P` itself. -/
private theorem mul_indicator_le_lintegral_collarP {s₀ s₁ R s D r : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (hs₀₁ : s₀ ≤ s₁) (hR : 1 ≤ R) {z : X} (hz : z ∈ S.carrier)
    (hr : 0 < r) {i : Fin S.numEnds} {w : ℂ} (hw : s₀ < ‖w‖) (hw1 : ‖w‖ < 1)
    (hnear : s₁ < ‖w‖ → ∀ ζ ∈ 𝔻, dd ζ w ≤ R → s < ‖ζ‖ ∧ s₀ < ‖ζ‖ ∧
      dS S ((S.collar i).symm w) ((S.collar i).symm ζ) < D) :
    ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc) *
        (collarPt S i z ⁻¹' goodSet S s₁ D r z).indicator (collarP S r z i) w ≤
      ∫⁻ ζ in {ζ | s < ‖ζ‖}, collarP S r z i ζ * ek R ζ w ∂areaDisc := by
  by_cases hg : w ∈ collarPt S i z ⁻¹' goodSet S s₁ D r z
  swap
  · rw [indicator_of_notMem hg, mul_zero]
    exact zero_le
  have hg' : (S.collar i).symm w ∈ goodSet S s₁ D r z := by
    rwa [mem_preimage, collarPt_of_mem S (collar_coord S h₀ i hw hw1).1] at hg
  have hws := lt_norm_of_mem_goodSet S h₀ hw hw1 hg'
  rw [indicator_of_mem hg]
  exact (lintegral_collarP_mul_ek S hH h₀ hs₀₁ hR hz hr hws hw1 (hnear hws) hg').ge

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- At every centre of the collar the average of `P` with the kernel is at most `P` at the good
centres, plus the average of `P` over the bad set. -/
private theorem lintegral_collarP_mul_ek_le_add {s₀ s₁ s₂ R s D r : ℝ} (h₀ : ∀ i, S.inner i < s₀)
    (hs₀₁ : s₀ ≤ s₁) (hs₀s : s₀ ≤ s) (hR : 1 ≤ R) {z : X} (hz : z ∈ S.carrier) (hr : 0 < r)
    {i : Fin S.numEnds} {w : ℂ} (hw : s₀ < ‖w‖) (hw1 : ‖w‖ < 1)
    (hnear : s₁ < ‖w‖ → ∀ ζ ∈ 𝔻, dd ζ w ≤ R → s < ‖ζ‖ ∧ s₀ < ‖ζ‖ ∧
      dS S ((S.collar i).symm w) ((S.collar i).symm ζ) < D)
    (hbad : ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 → dd ζ w < R →
      (S.collar i).symm ζ ∈ hypDisc S.carrier z r →
      (S.collar i).symm w ∉ goodSet S s₁ D r z → (S.collar i).symm ζ ∈ bad S s₂ (2 * D) r z) :
    ∫⁻ ζ in {ζ | s < ‖ζ‖}, collarP S r z i ζ * ek R ζ w ∂areaDisc ≤
      ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc) *
          (collarPt S i z ⁻¹' goodSet S s₁ D r z).indicator (collarP S r z i) w +
        ∫⁻ ζ, ({ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩ collarPt S i z ⁻¹' bad S s₂ (2 * D) r z).indicator
          (collarP S r z i) ζ * ek R ζ w ∂areaDisc := by
  have ht := (collar_coord S h₀ i hw hw1).1
  by_cases hg : (S.collar i).symm w ∈ goodSet S s₁ D r z
  · have hws := lt_norm_of_mem_goodSet S h₀ hw hw1 hg
    have hgi : w ∈ collarPt S i z ⁻¹' goodSet S s₁ D r z := by
      rwa [mem_preimage, collarPt_of_mem S ht]
    rw [indicator_of_mem hgi]
    exact le_add_right (lintegral_collarP_mul_ek S hH h₀ hs₀₁ hR hz hr hws hw1
      (hnear hws) hg).le
  · exact le_add_left (lintegral_collarP_mul_ek_le S hH h₀ hs₀s (zero_lt_one.trans_le hR) hz hr
      hbad hg)

omit hS in
/-- The integral of `P` over the bad points of a collar is controlled by its integral over the
bad set of the surface. -/
private theorem lintegral_collarP_bad_le {A : Measure X} {s₀ s₂ s D r : ℝ} (hs₀s : s₀ ≤ s)
    {z : X} (hz : z ∈ S.carrier) (hr : 0 < r) (i : Fin S.numEnds) {B : ℝ≥0} (hB0 : B ≠ 0)
    (hlow : B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A) :
    Measurable (({ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩
        collarPt S i z ⁻¹' bad S s₂ (2 * D) r z).indicator (collarP S r z i)) ∧
      ∫⁻ ζ, ({ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩
          collarPt S i z ⁻¹' bad S s₂ (2 * D) r z).indicator (collarP S r z i) ζ ∂areaDisc
        ≤ B * ∫⁻ x in bad S s₂ (2 * D) r z, ENNReal.ofReal (P S r z x) ∂A := by
  have hYm := measurableSet_bad S hH s₂ (2 * D) r hz
  have hNm : MeasurableSet ({ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩
      collarPt S i z ⁻¹' bad S s₂ (2 * D) r z) :=
    ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)).inter
      (hYm.preimage (measurable_collarPt S i z))
  exact ⟨(measurable_collarP S hH hz hr i).indicator hNm,
    lintegral_collarP_indicator_le S hH hB0 hz hr hlow hNm hYm
      (fun ζ hζ ↦ hs₀s.trans_lt hζ.1.1) fun ζ hζ ↦ hζ.2⟩

/-! ### C3 and C4 -/

omit hS in
/-- Under the upper local condition, the kernel mass times the sum of `P` over the good points of
one end is at most `(1 - ε) / 2π` times the integral of the averages of `P` against the measure. -/
private theorem mul_tsum_collarP_le_of_LCp {μ : Measure X} {Λ : Set X} (hΛc : Λ.Countable)
    {s₀ s₁ R ε s' D r : ℝ} (h₀ : ∀ i, S.inner i < s₀) (hs₀₁ : s₀ ≤ s₁)
    (hR : 1 ≤ R) {z : X} (hz : z ∈ S.carrier) (hr : 0 < r) (i : Fin S.numEnds)
    [SigmaFinite (S.push i s₀ μ)]
    (hnear : ∀ w : ℂ, s₁ < ‖w‖ → ‖w‖ < 1 → ∀ ζ ∈ 𝔻, dd ζ w ≤ R → s' < ‖ζ‖ ∧ s₀ < ‖ζ‖ ∧
      dS S ((S.collar i).symm w) ((S.collar i).symm ζ) < D)
    (hlc : LCp R ε s' (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc) *
        ∑' w : S.pts i s₀ Λ,
          (collarPt S i z ⁻¹' goodSet S s₁ D r z).indicator (collarP S r z i) w ≤
      ENNReal.ofReal (1 - ε) *
        ((∫⁻ w, ∫⁻ ζ in {ζ | s' < ‖ζ‖}, collarP S r z i ζ * ek R ζ w ∂areaDisc ∂S.push i s₀ μ) /
          ENNReal.ofReal (2 * Real.pi)) := by
  set p := ENNReal.ofReal (2 * Real.pi) with hp
  set ν := S.push i s₀ μ with hν
  set Φi := collarP S r z i with hΦi
  have hΦim : Measurable Φi := measurable_collarP S hH hz hr i
  set W := {ζ : ℂ | s' < ‖ζ‖}
  have : SigmaFinite areaDisc := by
    unfold areaDisc
    infer_instance
  have hjoint : Measurable (Function.uncurry fun ζ w ↦ Φi ζ * ek R ζ w) :=
    (hΦim.comp measurable_fst).mul (measurable_ek_uncurry R)
  have hcount : (S.pts i s₀ Λ).Countable := (hΛc.mono inter_subset_left).image _
  -- the sum of the integrals is controlled by the local condition
  have h1 : ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc) * ∑' w : S.pts i s₀ Λ,
        (collarPt S i z ⁻¹' goodSet S s₁ D r z).indicator Φi w ≤
      ∫⁻ ζ in W, Φi ζ * discSum R (S.pts i s₀ Λ) ζ ∂areaDisc := by
    rw [lintegral_mul_discSum hcount hΦim, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ⟨w, x, hx, hxw⟩ ↦ ?_
    have hw0 : s₀ < ‖w‖ := hxw ▸ hx.2.2.1
    have hw1 : ‖w‖ < 1 := hxw ▸ hx.2.2.2
    exact mul_indicator_le_lintegral_collarP S hH h₀ hs₀₁ hR hz hr hw0 hw1
      fun hws ↦ hnear w hws hw1
  have h4 : ∫⁻ ζ in W, Φi ζ * discSum R (S.pts i s₀ Λ) ζ ∂areaDisc ≤
      ∫⁻ ζ in W, ENNReal.ofReal (1 - ε) * p⁻¹ * ∫⁻ w, Φi ζ * ek R ζ w ∂ν ∂areaDisc := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae ae_mem_areaDisc,
      ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with ζ hζ hζs
    have hlc := hlc ζ hζs (mem_ball_zero_iff.1 hζ)
    have hek' : Measurable fun w ↦ ek R ζ w :=
      (measurable_ek_uncurry R).comp (measurable_const.prodMk measurable_id)
    have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
    have hmass : discMass R ν ζ = p⁻¹ * ∫⁻ w, ek R ζ w ∂ν := by
      rw [hν, lintegral_ek_push, ← hp, ← mul_assoc,
        ENNReal.inv_mul_cancel hp0 ENNReal.ofReal_ne_top, one_mul]
    refine (mul_le_mul_right hlc _).trans_eq ?_
    rw [hmass, lintegral_const_mul _ hek']
    ring
  have h5 : Measurable fun ζ ↦ ∫⁻ w, Φi ζ * ek R ζ w ∂ν := hjoint.lintegral_prod_right'
  refine h1.trans (h4.trans_eq ?_)
  rw [lintegral_const_mul _ h5, lintegral_lintegral_swap hjoint.aemeasurable, div_eq_mul_inv]
  ring

omit hS in
/-- The integral of the averages of `P` against the measure of one end is at most the kernel mass
times the integral of `P` over the good points, plus a multiple of its integral over the bad
set. -/
private theorem lintegral_average_le {μ A : Measure X} {s₀ s₁ s₂ R s' D r : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (hs₀₁ : s₀ ≤ s₁) (hs₀s' : s₀ ≤ s')
    (hR : 1 ≤ R) {z : X} (hz : z ∈ S.carrier) (hr : 0 < r) (i : Fin S.numEnds)
    [SigmaFinite (S.push i s₀ μ)] {B Cμ : ℝ≥0} (hB0 : B ≠ 0)
    (hlow : B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A)
    (hνle : S.push i s₀ μ ≤ Cμ • areaDisc)
    (hnear : ∀ w : ℂ, s₁ < ‖w‖ → ‖w‖ < 1 → ∀ ζ ∈ 𝔻, dd ζ w ≤ R → s' < ‖ζ‖ ∧ s₀ < ‖ζ‖ ∧
      dS S ((S.collar i).symm w) ((S.collar i).symm ζ) < D)
    (hbad : ∀ w : ℂ, s₀ < ‖w‖ → ‖w‖ < 1 → ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 → dd ζ w < R →
      (S.collar i).symm ζ ∈ hypDisc S.carrier z r →
      (S.collar i).symm w ∉ goodSet S s₁ D r z → (S.collar i).symm ζ ∈ bad S s₂ (2 * D) r z) :
    ∫⁻ w, ∫⁻ ζ in {ζ | s' < ‖ζ‖}, collarP S r z i ζ * ek R ζ w ∂areaDisc ∂S.push i s₀ μ ≤
      ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc) *
          (∫⁻ w, (collarPt S i z ⁻¹' goodSet S s₁ D r z).indicator (collarP S r z i) w
            ∂S.push i s₀ μ) +
        ENNReal.ofReal (Cμ * R) * ENNReal.ofReal (2 * Real.pi) *
          (B * ∫⁻ x in bad S s₂ (2 * D) r z, ENNReal.ofReal (P S r z x) ∂A) := by
  set a := ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc)
  set p := ENNReal.ofReal (2 * Real.pi) with hp
  set M := ENNReal.ofReal (Cμ * R)
  set ν := S.push i s₀ μ with hν
  have : SigmaFinite areaDisc := by
    unfold areaDisc
    infer_instance
  have hGim : MeasurableSet (collarPt S i z ⁻¹' goodSet S s₁ D r z) :=
    (measurableSet_goodSet S hH _ _ _ hz).preimage (measurable_collarPt S i z)
  set Gi := collarPt S i z ⁻¹' goodSet S s₁ D r z
  set Φi := collarP S r z i with hΦi
  have hΦim : Measurable Φi := measurable_collarP S hH hz hr i
  obtain ⟨hNm, hNle⟩ := lintegral_collarP_bad_le S hH (s := s') (s₂ := s₂) (D := D)
    hs₀s' hz hr i hB0 hlow
  set N := {ζ : ℂ | s' < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩ collarPt S i z ⁻¹' bad S s₂ (2 * D) r z
  set Jb : ℂ → ℝ≥0∞ := fun w ↦ ∫⁻ ζ, N.indicator Φi ζ * ek R ζ w ∂areaDisc with hJb
  have hjoint : Measurable (Function.uncurry fun ζ w ↦ N.indicator Φi ζ * ek R ζ w) :=
    (hNm.comp measurable_fst).mul (measurable_ek_uncurry R)
  have hJbm : Measurable Jb := hjoint.lintegral_prod_left'
  have h7 : ∫⁻ w, ∫⁻ ζ in {ζ | s' < ‖ζ‖}, Φi ζ * ek R ζ w ∂areaDisc ∂ν ≤
      ∫⁻ w, (a * Gi.indicator Φi w + Jb w) ∂ν :=
    lintegral_mono_ae ((ae_push_mem S i s₀ μ).mono fun w hw ↦
      lintegral_collarP_mul_ek_le_add S hH h₀ hs₀₁ hs₀s' hR hz hr hw.1 hw.2
        (fun hws ↦ hnear w hws hw.2) (hbad w hw.1 hw.2))
  have h8 : ∫⁻ w, Jb w ∂ν ≤ M * p * (B * ∫⁻ x in bad S s₂ (2 * D) r z,
      ENNReal.ofReal (P S r z x) ∂A) := by
    have h9 : ∫⁻ w, Jb w ∂ν
        = ∫⁻ ζ, ∫⁻ w, N.indicator Φi ζ * ek R ζ w ∂ν ∂areaDisc :=
      (lintegral_lintegral_swap hjoint.aemeasurable).symm
    have h10 : ∀ᵐ ζ ∂areaDisc, ∫⁻ w, N.indicator Φi ζ * ek R ζ w ∂ν ≤
        M * p * N.indicator Φi ζ := by
      refine ae_mem_areaDisc.mono fun ζ hζ ↦ ?_
      have hek' : Measurable fun w ↦ ek R ζ w :=
        (measurable_ek_uncurry R).comp (measurable_const.prodMk measurable_id)
      have hF := (discMass_upper_bounds hνle hR hζ).1
      have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
      rw [lintegral_const_mul _ hek', mul_comm, hν, lintegral_ek_push, ← hp, ← hν, mul_comm M]
      exact mul_le_mul_left (mul_le_mul_right hF _) _
    rw [h9]
    refine (lintegral_mono_ae h10).trans ?_
    rw [lintegral_const_mul _ hNm]
    exact mul_le_mul_right hNle _
  refine h7.trans ?_
  rw [lintegral_add_right _ hJbm, lintegral_const_mul _ (hΦim.indicator hGim)]
  exact add_le_add le_rfl h8

omit hS in
/-- The sum of `P` over the good points of one end, under the upper local condition. -/
private theorem tsum_collarP_le_of_LCp {μ A : Measure X} {Λ : Set X} (hΛc : Λ.Countable)
    {s₀ s₁ s₂ R ε s' D r : ℝ} (h₀ : ∀ i, S.inner i < s₀) (hs₀₁ : s₀ ≤ s₁) (hs₀s' : s₀ ≤ s')
    (hR : 1 ≤ R) (hε : 0 < ε) {z : X} (hz : z ∈ S.carrier) (hr : 0 < r) (i : Fin S.numEnds)
    {B Cμ : ℝ≥0} (hB0 : B ≠ 0)
    (hlow : B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A)
    (hνle : S.push i s₀ μ ≤ Cμ • areaDisc)
    (hnear : ∀ w : ℂ, s₁ < ‖w‖ → ‖w‖ < 1 → ∀ ζ ∈ 𝔻, dd ζ w ≤ R → s' < ‖ζ‖ ∧ s₀ < ‖ζ‖ ∧
      dS S ((S.collar i).symm w) ((S.collar i).symm ζ) < D)
    (hbad : ∀ w : ℂ, s₀ < ‖w‖ → ‖w‖ < 1 → ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 → dd ζ w < R →
      (S.collar i).symm ζ ∈ hypDisc S.carrier z r →
      (S.collar i).symm w ∉ goodSet S s₁ D r z → (S.collar i).symm ζ ∈ bad S s₂ (2 * D) r z)
    (hlc : LCp R ε s' (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    ∑' w : S.pts i s₀ Λ,
        (collarPt S i z ⁻¹' goodSet S s₁ D r z).indicator (collarP S r z i) w ≤
      ENNReal.ofReal (1 - ε) * ((∫⁻ x in S.funnel i s₀, ENNReal.ofReal (P S r z x) ∂μ) /
          ENNReal.ofReal (2 * Real.pi)) +
        (ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc))⁻¹ * (ENNReal.ofReal (Cμ * R) * B) *
          ∫⁻ x in bad S s₂ (2 * D) r z, ENNReal.ofReal (P S r z x) ∂A := by
  set a := ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (integral_kap_pos hR)).ne'
  have hat : a ≠ ∞ := ENNReal.ofReal_ne_top
  set p := ENNReal.ofReal (2 * Real.pi)
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
  have hpt : p ≠ ∞ := ENNReal.ofReal_ne_top
  set M := ENNReal.ofReal (Cμ * R)
  set E := ∫⁻ x in bad S s₂ (2 * D) r z, ENNReal.ofReal (P S r z x) ∂A
  set x := ∫⁻ x in S.funnel i s₀, ENNReal.ofReal (P S r z x) ∂μ with hx
  have : SigmaFinite areaDisc := by
    unfold areaDisc
    infer_instance
  have : SigmaFinite (S.push i s₀ μ) := Measure.sigmaFinite_of_le _ hνle
  -- the local condition, and the averages against the measure
  have h1 := mul_tsum_collarP_le_of_LCp S hH hΛc h₀ hs₀₁ hR hz hr i hnear hlc
  have h6 := lintegral_average_le S hH (μ := μ) (A := A) h₀ hs₀₁ hs₀s' hR hz hr i hB0 hlow hνle
    hnear hbad
  -- back to the surface
  have h11 : ∫⁻ w, (collarPt S i z ⁻¹' goodSet S s₁ D r z).indicator (collarP S r z i) w
      ∂S.push i s₀ μ ≤ x := by
    rw [← setLIntegral_funnel_inter S hH μ s₀ hz hr i (measurableSet_goodSet S hH _ _ _ hz)]
    exact lintegral_mono_set inter_subset_left
  refine (ENNReal.mul_le_mul_iff_right ha0 hat).1 ?_
  have hq : ENNReal.ofReal (1 - ε) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  set q := ENNReal.ofReal (1 - ε)
  refine h1.trans ?_
  calc _ ≤ q * ((a * x + M * p * (B * E)) / p) := by
        gcongr
        exact h6.trans (add_le_add (mul_le_mul_right h11 _) le_rfl)
    _ = a * (q * (x / p)) + q * (M * (B * E)) := by
        rw [ENNReal.add_div, show M * p * (B * E) = M * (B * E) * p by ring,
          ENNReal.mul_div_cancel_right hp0 hpt, mul_add, mul_div_assoc]
        ring
    _ ≤ a * (q * (x / p)) + M * (B * E) := add_le_add le_rfl (mul_le_of_le_one_left' hq)
    _ = a * (q * (x / p) + a⁻¹ * (M * B) * E) := by
        rw [mul_add, show a * (a⁻¹ * (M * ↑B) * E) = a * a⁻¹ * (M * (B * E)) by ring,
          ENNReal.mul_inv_cancel ha0 hat, one_mul]

/-- The upper local condition at every end bounds the sum of `P` over the sequence by its
integral, up to a small error. -/
theorem exists_tsum_P_le_of_LCp {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X}
    (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ R ε s η : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε < 1) (hs : s < 1)
    (hη : 0 < η) (h : ∀ i, LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) ≤
        ENNReal.ofReal (1 - ε) * ((∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 *
        Real.pi)) +
          ENNReal.ofReal (η * r + C) := by
  -- the radii, the areas and the constants
  obtain ⟨s₁, s₂, D, hs₀₁, hss₁, hs₁₂, hs₂, hD, hnear, hbad⟩ :=
    exists_averaging_setting S hH h₀ h₁ hR (max_lt hs h₁ : max s s₀ < 1)
  set s' := max s s₀
  have hss' : s ≤ s' := le_max_left _ _
  have hs₀s' : s₀ ≤ s' := le_max_right _ _
  obtain ⟨A, hA⟩ := S.exists_isHypArea hS
  obtain ⟨B, hB1, hB⟩ := exists_push_area_comparison S hS hH hA h₀ h₁
  have hB0 : B ≠ 0 := (zero_lt_one.trans_le hB1).ne'
  obtain ⟨c, Cμ, -, hμ⟩ := exists_push_laplacian_comparison S hS hH hb h₀ h₁
  set a := ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (integral_kap_pos hR)).ne'
  set p := ENNReal.ofReal (2 * Real.pi)
  set M := ENNReal.ofReal (Cμ * R)
  set K : ℝ≥0∞ := Fintype.card (Fin S.numEnds) * (a⁻¹ * (M * B)) with hK
  have hKt : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ha0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top))
  set κ := K.toReal with hκ
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  have hη' : 0 < η / (κ + 1) := div_pos hη (by linarith)
  have ha' : 0 < 2 * D := by linarith
  obtain ⟨C₃, hC₃⟩ := exists_lintegral_P_bad_le S hS hH hA hs₂ ha' hη'
  obtain ⟨C₄, hC₄⟩ := exists_tsum_P_bad_le S hS hH hΛ hsep hs₂ hη' (a := 2 * D)
  refine ⟨κ * max C₃ 0 + max C₄ 0, fun z hz r hr ↦ ?_⟩
  have hΛc : Λ.Countable := countable_of_separated S hS hH hΛ hsep
  set Φ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (P S r z x)
  set Y := bad S s₂ (2 * D) r z
  set G := goodSet S s₁ D r z
  set E := ∫⁻ x in Y, Φ x ∂A
  set T := ∫⁻ x, Φ x ∂μ
  -- the good points of one end
  have hend : ∀ i, ∑' w : S.pts i s₀ Λ, (collarPt S i z ⁻¹' G).indicator (collarP S r z i) w ≤
      ENNReal.ofReal (1 - ε) * ((∫⁻ x in S.funnel i s₀, Φ x ∂μ) / p) + a⁻¹ * (M * B) * E :=
    fun i ↦ tsum_collarP_le_of_LCp S hH hΛc h₀ hs₀₁ hs₀s' hR hε hz hr i hB0 (hB i).1
      ((hμ i).2.trans (Measure.le_iff'.2 fun t ↦ by
        simp only [smul_apply]
        exact smul_le_smul_of_nonneg_left (Measure.restrict_apply_le _ _) zero_le))
      (hnear i) (fun w h1 h2 ζ h3 h4 h5 h6 h7 ↦ hbad i w h1 h2 ζ h3 h4 h5 z hz r h6 h7)
      (fun ζ h1 h2 ↦ h i ζ (hss'.trans_lt h1) h2)
  -- the splitting of the sum
  set L := Λ ∩ {w | 1 / 2 < dS S z w}
  have hsplit : ∑' l : L, Φ l ≤ (∑' l : ↥(Λ ∩ Y ∩ {w | 1 / 2 < dS S z w}), Φ l) +
      ∑ i, ∑' w : S.pts i s₀ Λ, (collarPt S i z ⁻¹' G).indicator (collarP S r z i) w :=
    tsum_P_le_split S hH hs₀₁ hs₁₂ hD hz hr
  -- conclusion
  have h2 : ∑ i, ∑' w : S.pts i s₀ Λ, (collarPt S i z ⁻¹' G).indicator (collarP S r z i) w ≤
      ENNReal.ofReal (1 - ε) * (T / p) + K * E := by
    refine (Finset.sum_le_sum fun i _ ↦ hend i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ← hK, ← Finset.mul_sum]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact add_le_add (mul_le_mul_right (mul_le_mul_left (sum_setLIntegral_le S μ s₀ Φ) _) _)
      le_rfl
  have h3 : K * E + ∑' l : ↥(Λ ∩ Y ∩ {w | 1 / 2 < dS S z w}), Φ l ≤
      ENNReal.ofReal (η * r + (κ * max C₃ 0 + max C₄ 0)) := by
    have h4 : 0 ≤ η / (κ + 1) * r := (mul_pos hη' hr).le
    have h5 : E ≤ ENNReal.ofReal (η / (κ + 1) * r + max C₃ 0) :=
      (hC₃ z hz r hr).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_max_left _ _)))
    have h6 : ∑' l : ↥(Λ ∩ Y ∩ {w | 1 / 2 < dS S z w}), Φ l ≤
        ENNReal.ofReal (η / (κ + 1) * r + max C₄ 0) :=
      (hC₄ z hz r hr).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_max_left _ _)))
    refine (add_le_add (mul_le_mul_right h5 K) h6).trans_eq ?_
    have h7 : 0 ≤ η / (κ + 1) * r + max C₃ 0 := add_nonneg h4 (le_max_right _ _)
    rw [← ENNReal.ofReal_toReal hKt, ← hκ, ← ENNReal.ofReal_mul hκ0,
      ← ENNReal.ofReal_add (mul_nonneg hκ0 h7) (add_nonneg h4 (le_max_right _ _))]
    congr 1
    have : κ + 1 ≠ 0 := by linarith
    field_simp
    ring
  refine hsplit.trans ((add_le_add le_rfl h2).trans ?_)
  rw [add_comm, add_assoc]
  exact add_le_add le_rfl h3

omit hS in
/-- Under the lower local condition, `1 + ε` times the integral of the averages of `P` against the
measure of one end is at most `2π` times the integral of `P` against the counting sum. -/
private theorem mul_lintegral_average_le_of_LCm {μ : Measure X} {Λ : Set X} {s₀ R ε s' r : ℝ}
    {z : X} (hz : z ∈ S.carrier) (hr : 0 < r) (i : Fin S.numEnds)
    [SigmaFinite (S.push i s₀ μ)]
    (hlc : LCm R ε s' (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    ENNReal.ofReal (1 + ε) *
        ∫⁻ w, ∫⁻ ζ in {ζ | s' < ‖ζ‖}, collarP S r z i ζ * ek R ζ w ∂areaDisc ∂S.push i s₀ μ ≤
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ ζ in {ζ | s' < ‖ζ‖}, collarP S r z i ζ * discSum R (S.pts i s₀ Λ) ζ ∂areaDisc := by
  set p := ENNReal.ofReal (2 * Real.pi)
  have hpt : p ≠ ∞ := ENNReal.ofReal_ne_top
  set q := ENNReal.ofReal (1 + ε)
  set ν := S.push i s₀ μ with hν
  set Φi := collarP S r z i with hΦi
  have hΦim : Measurable Φi := measurable_collarP S hH hz hr i
  set W := {ζ : ℂ | s' < ‖ζ‖}
  have : SigmaFinite areaDisc := by
    unfold areaDisc
    infer_instance
  have hjoint : Measurable (Function.uncurry fun ζ w ↦ Φi ζ * ek R ζ w) :=
    (hΦim.comp measurable_fst).mul (measurable_ek_uncurry R)
  have h8 : Measurable fun ζ ↦ ∫⁻ w, Φi ζ * ek R ζ w ∂ν := hjoint.lintegral_prod_right'
  rw [← lintegral_lintegral_swap hjoint.aemeasurable, ← lintegral_const_mul _ h8,
    ← lintegral_const_mul' _ _ hpt]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae ae_mem_areaDisc,
    ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with ζ hζ hζs
  have hlc := hlc ζ hζs (mem_ball_zero_iff.1 hζ)
  have hek' : Measurable fun w ↦ ek R ζ w :=
    (measurable_ek_uncurry R).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ hek', hν, lintegral_ek_push, ← hν]
  calc q * (Φi ζ * (p * discMass R ν ζ)) = p * (Φi ζ * (q * discMass R ν ζ)) := by ring
    _ ≤ p * (Φi ζ * discSum R (S.pts i s₀ Λ) ζ) := by
        gcongr

omit hS in
/-- The integral of `P` against the counting sum of one end is at most the kernel mass times the
sum of `P` over the good points, plus a multiple of its integral over the bad set. -/
private theorem setLIntegral_mul_discSum_le {A : Measure X} {Λ : Set X} (hΛc : Λ.Countable)
    {s₀ s₁ s₂ R s' D r : ℝ} (h₀ : ∀ i, S.inner i < s₀) (hs₀₁ : s₀ ≤ s₁) (hs₀s' : s₀ ≤ s')
    (hR : 1 ≤ R) {z : X} (hz : z ∈ S.carrier) (hr : 0 < r)
    (i : Fin S.numEnds) {B Mn : ℝ≥0} (hB0 : B ≠ 0)
    (hlow : B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A)
    (hnear : ∀ w : ℂ, s₁ < ‖w‖ → ‖w‖ < 1 → ∀ ζ ∈ 𝔻, dd ζ w ≤ R → s' < ‖ζ‖ ∧ s₀ < ‖ζ‖ ∧
      dS S ((S.collar i).symm w) ((S.collar i).symm ζ) < D)
    (hbad : ∀ w : ℂ, s₀ < ‖w‖ → ‖w‖ < 1 → ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 → dd ζ w < R →
      (S.collar i).symm ζ ∈ hypDisc S.carrier z r →
      (S.collar i).symm w ∉ goodSet S s₁ D r z → (S.collar i).symm ζ ∈ bad S s₂ (2 * D) r z)
    (hMn : ∀ ζ ∈ 𝔻, discSum R (S.pts i s₀ Λ) ζ ≤ Mn) :
    ∫⁻ ζ in {ζ | s' < ‖ζ‖}, collarP S r z i ζ * discSum R (S.pts i s₀ Λ) ζ ∂areaDisc ≤
      ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc) *
          (∑' w : S.pts i s₀ Λ,
            (collarPt S i z ⁻¹' goodSet S s₁ D r z).indicator (collarP S r z i) w) +
        (Mn : ℝ≥0∞) * (B * ∫⁻ x in bad S s₂ (2 * D) r z, ENNReal.ofReal (P S r z x) ∂A) := by
  set a := ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc)
  set Gi := collarPt S i z ⁻¹' goodSet S s₁ D r z
  set Φi := collarP S r z i with hΦi
  have hΦim : Measurable Φi := measurable_collarP S hH hz hr i
  obtain ⟨hNm, hNle⟩ := lintegral_collarP_bad_le S hH (s := s') (s₂ := s₂) (D := D)
    hs₀s' hz hr i hB0 hlow
  set N := {ζ : ℂ | s' < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩ collarPt S i z ⁻¹' bad S s₂ (2 * D) r z
  have hcount : (S.pts i s₀ Λ).Countable := (hΛc.mono inter_subset_left).image _
  have : Countable (S.pts i s₀ Λ) := hcount.to_subtype
  set Jb : ℂ → ℝ≥0∞ := fun w ↦ ∫⁻ ζ, N.indicator Φi ζ * ek R ζ w ∂areaDisc with hJb
  have h12 : ∀ w : S.pts i s₀ Λ, ∫⁻ ζ in {ζ | s' < ‖ζ‖}, Φi ζ * ek R ζ w ∂areaDisc ≤
      a * Gi.indicator Φi w + Jb w := by
    rintro ⟨w, x, hx, hxw⟩
    have hw0 : s₀ < ‖w‖ := hxw ▸ hx.2.2.1
    have hw1 : ‖w‖ < 1 := hxw ▸ hx.2.2.2
    exact lintegral_collarP_mul_ek_le_add S hH h₀ hs₀₁ hs₀s' hR hz hr hw0 hw1
      (fun hws ↦ hnear w hws hw1) (hbad w hw0 hw1)
  have h13 : ∑' w : S.pts i s₀ Λ, Jb w ≤
      (Mn : ℝ≥0∞) * (B * ∫⁻ x in bad S s₂ (2 * D) r z, ENNReal.ofReal (P S r z x) ∂A) := by
    rw [← lintegral_mul_discSum hcount hNm]
    have h15 : ∫⁻ ζ, N.indicator Φi ζ * discSum R (S.pts i s₀ Λ) ζ ∂areaDisc ≤
        ∫⁻ ζ, (Mn : ℝ≥0∞) * N.indicator Φi ζ ∂areaDisc := by
      refine lintegral_mono_ae (ae_mem_areaDisc.mono fun ζ hζ ↦ ?_)
      rw [mul_comm (Mn : ℝ≥0∞)]
      exact mul_le_mul_right (hMn ζ hζ) _
    refine h15.trans ?_
    rw [lintegral_const_mul _ hNm]
    exact mul_le_mul_right hNle _
  rw [lintegral_mul_discSum hcount hΦim]
  refine (tsum_le_tsum h12).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left]
  exact add_le_add le_rfl h13

omit hS in
/-- The integral of `P` over the good points of one end, under the lower local condition. -/
private theorem setLIntegral_P_le_of_LCm {μ A : Measure X} {Λ : Set X} (hΛc : Λ.Countable)
    {s₀ s₁ s₂ R ε s' D r : ℝ} (h₀ : ∀ i, S.inner i < s₀) (hs₀₁ : s₀ ≤ s₁) (hs₀s' : s₀ ≤ s')
    (hR : 1 ≤ R) (hD : 1 / 2 < D) {z : X} (hz : z ∈ S.carrier) (hr : 0 < r)
    (i : Fin S.numEnds) {B C Mn : ℝ≥0} (hB0 : B ≠ 0)
    (hlow : B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A)
    (hνle : S.push i s₀ μ ≤ C • areaDisc)
    (hnear : ∀ w : ℂ, s₁ < ‖w‖ → ‖w‖ < 1 → ∀ ζ ∈ 𝔻, dd ζ w ≤ R → s' < ‖ζ‖ ∧ s₀ < ‖ζ‖ ∧
      dS S ((S.collar i).symm w) ((S.collar i).symm ζ) < D)
    (hbad : ∀ w : ℂ, s₀ < ‖w‖ → ‖w‖ < 1 → ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 → dd ζ w < R →
      (S.collar i).symm ζ ∈ hypDisc S.carrier z r →
      (S.collar i).symm w ∉ goodSet S s₁ D r z → (S.collar i).symm ζ ∈ bad S s₂ (2 * D) r z)
    (hMn : ∀ ζ ∈ 𝔻, discSum R (S.pts i s₀ Λ) ζ ≤ Mn)
    (hlc : LCm R ε s' (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    ENNReal.ofReal (1 + ε) *
        ((∫⁻ x in S.funnel i s₀ ∩ goodSet S s₁ D r z, ENNReal.ofReal (P S r z x) ∂μ) /
          ENNReal.ofReal (2 * Real.pi)) ≤
      (∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}),
          (S.funnel i s₀).indicator (fun x ↦ ENNReal.ofReal (P S r z x)) l) +
        (ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc))⁻¹ * ((Mn : ℝ≥0∞) * B) *
          ∫⁻ x in bad S s₂ (2 * D) r z, ENNReal.ofReal (P S r z x) ∂A := by
  set a := ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (integral_kap_pos hR)).ne'
  have hat : a ≠ ∞ := ENNReal.ofReal_ne_top
  set p := ENNReal.ofReal (2 * Real.pi)
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
  have hpt : p ≠ ∞ := ENNReal.ofReal_ne_top
  set q := ENNReal.ofReal (1 + ε)
  set E := ∫⁻ x in bad S s₂ (2 * D) r z, ENNReal.ofReal (P S r z x) ∂A
  set L := Λ ∩ {w | 1 / 2 < dS S z w}
  have hGm := measurableSet_goodSet S hH s₁ D r hz
  set Gi := collarPt S i z ⁻¹' goodSet S s₁ D r z with hGi
  set Φi := collarP S r z i with hΦi
  have : SigmaFinite areaDisc := by
    unfold areaDisc
    infer_instance
  have : SigmaFinite (S.push i s₀ μ) := Measure.sigmaFinite_of_le _ hνle
  set x := ∫⁻ w, Gi.indicator Φi w ∂S.push i s₀ μ
  set T := ∑' l : L, (S.funnel i s₀).indicator (fun x ↦ ENNReal.ofReal (P S r z x)) l
  -- at the good points the averaging is exact
  have h5 : a * x ≤ ∫⁻ w, ∫⁻ ζ in {ζ | s' < ‖ζ‖}, Φi ζ * ek R ζ w ∂areaDisc ∂S.push i s₀ μ := by
    have hΦim : Measurable Φi := measurable_collarP S hH hz hr i
    rw [← lintegral_const_mul _ (hΦim.indicator
      (show MeasurableSet Gi from hGm.preimage (measurable_collarPt S i z)))]
    exact lintegral_mono_ae ((ae_push_mem S i s₀ μ).mono fun w hw ↦
      mul_indicator_le_lintegral_collarP S hH h₀ hs₀₁ hR hz hr hw.1 hw.2
        fun hws ↦ hnear w hws hw.2)
  -- the local condition and the sum of the integrals
  have h6 := mul_lintegral_average_le_of_LCm S hH (μ := μ) hz hr i hlc
  have h10 := setLIntegral_mul_discSum_le S hH (A := A) hΛc h₀ hs₀₁ hs₀s' hR hz hr i hB0 hlow
    hnear hbad hMn
  -- the good points of the collar are points of `Λ` away from `z`
  have h16 : ∑' w : S.pts i s₀ Λ, Gi.indicator Φi w ≤ T :=
    tsum_collarP_le_tsum S r Λ s₀ z i fun x hx ↦ hD.trans hx.2.1
  -- conclusion for this end
  refine (ENNReal.mul_le_mul_iff_right ha0 hat).1 ?_
  have h18 : q * (a * x) ≤ p * (a * T + (Mn : ℝ≥0∞) * (B * E)) :=
    (mul_le_mul_right h5 _).trans <| h6.trans <| mul_le_mul_right
      (h10.trans (add_le_add (mul_le_mul_right h16 _) le_rfl)) _
  calc a * (q * ((∫⁻ x in S.funnel i s₀ ∩ goodSet S s₁ D r z, ENNReal.ofReal (P S r z x) ∂μ) / p))
      = q * (a * x) / p := by
        rw [setLIntegral_funnel_inter S hH μ s₀ hz hr i hGm]
        simp only [← hGi, ← hΦi, div_eq_mul_inv]
        ring
    _ ≤ p * (a * T + (Mn : ℝ≥0∞) * (B * E)) / p := by gcongr
    _ = a * T + (Mn : ℝ≥0∞) * (B * E) := by
        rw [mul_comm p, ENNReal.mul_div_cancel_right hp0 hpt]
    _ = a * (T + a⁻¹ * ((Mn : ℝ≥0∞) * B) * E) := by
        rw [mul_add, show a * (a⁻¹ * ((Mn : ℝ≥0∞) * B) * E)
            = a * a⁻¹ * ((Mn : ℝ≥0∞) * (B * E)) by ring,
          ENNReal.mul_inv_cancel ha0 hat, one_mul]

/-- The lower local condition at every end bounds the integral of `P` by its sum over the
sequence, up to a small error. -/
theorem exists_lintegral_P_le_of_LCm {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ R ε s η : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (hR : 1 ≤ R) (hs : s < 1) (hη : 0 < η)
    (h : ∀ i, LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ENNReal.ofReal (1 + ε) * ((∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 *
      Real.pi)) ≤
        ∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) + ENNReal.ofReal (η *
        r + C) := by
  have hR0 : 0 < R := by linarith
  -- the radii, the areas and the constants
  obtain ⟨s₁, s₂, D, hs₀₁, hss₁, hs₁₂, hs₂, hD, hnear, hbad⟩ :=
    exists_averaging_setting S hH h₀ h₁ hR (max_lt hs h₁ : max s s₀ < 1)
  set s' := max s s₀
  have hss' : s ≤ s' := le_max_left _ _
  have hs₀s' : s₀ ≤ s' := le_max_right _ _
  obtain ⟨A, hA⟩ := S.exists_isHypArea hS
  obtain ⟨B, hB1, hB⟩ := exists_push_area_comparison S hS hH hA h₀ h₁
  have hB0 : B ≠ 0 := (zero_lt_one.trans_le hB1).ne'
  obtain ⟨cμ, Cμ, -, -, hμ⟩ := restrict_carrier_bounds S hS hb hA
  obtain ⟨Mn, hMn⟩ := exists_discSum_le S hS hH hΛ hsep h₀ h₁ hR0
  set a := ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (integral_kap_pos hR)).ne'
  set p := ENNReal.ofReal (2 * Real.pi)
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
  set q := ENNReal.ofReal (1 + ε)
  set K : ℝ≥0∞ := Fintype.card (Fin S.numEnds) * (a⁻¹ * ((Mn : ℝ≥0∞) * B)) + q * Cμ / p with hK
  have hKt : K ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ha0)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)), ?_⟩
    exact ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) hp0
  set κ := K.toReal with hκ
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  have hη' : 0 < η / (κ + 1) := div_pos hη (by linarith)
  obtain ⟨C₃, hC₃⟩ := exists_lintegral_P_bad_le S hS hH hA hs₂ (a := 2 * D) (by linarith) hη'
  refine ⟨κ * max C₃ 0, fun z hz r hr ↦ ?_⟩
  have hΛc : Λ.Countable := countable_of_separated S hS hH hΛ hsep
  set Φ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (P S r z x)
  set Y := bad S s₂ (2 * D) r z
  set G := goodSet S s₁ D r z
  set E := ∫⁻ x in Y, Φ x ∂A
  set L := Λ ∩ {w | 1 / 2 < dS S z w}
  -- the good points of one end
  have hend : ∀ i, q * ((∫⁻ x in S.funnel i s₀ ∩ G, Φ x ∂μ) / p) ≤
      (∑' l : L, (S.funnel i s₀).indicator Φ l) + a⁻¹ * ((Mn : ℝ≥0∞) * B) * E := by
    intro i
    obtain ⟨_, C, -, hμ'⟩ := exists_push_laplacian_comparison S hS hH hb h₀ h₁
    exact setLIntegral_P_le_of_LCm S hH hΛc h₀ hs₀₁ hs₀s' hR hD hz hr i hB0 (hB i).1
      ((hμ' i).2.trans (Measure.le_iff'.2 fun t ↦ by
        simp only [smul_apply]
        exact smul_le_smul_of_nonneg_left (Measure.restrict_apply_le _ _) zero_le))
      (hnear i) (fun w h2 h3 ζ h4 h5 h6 h7 h8 ↦ hbad i w h2 h3 ζ h4 h5 h6 z hz r h7 h8)
      (hMn i) (fun ζ h2 h3 ↦ h i ζ (hss'.trans_lt h2) h3)
  -- the splitting of the integral
  have hsplit : ∫⁻ x, Φ x ∂μ ≤ Cμ * E + ∑ i, ∫⁻ x in S.funnel i s₀ ∩ G, Φ x ∂μ :=
    lintegral_P_le_split S hH hs₀₁ hs₁₂ hD hz hr hμ
  -- conclusion
  set T := ∑' l : L, Φ l
  set Mc : ℝ≥0∞ := a⁻¹ * ((Mn : ℝ≥0∞) * B)
  have hsum : ∑ i, ∑' l : L, (S.funnel i s₀).indicator Φ l ≤ T := sum_tsum_funnel_le S _ _ _
  have h1 : q * ((∫⁻ x, Φ x ∂μ) / p) ≤ T + K * E := by
    have h2 : q * ((∫⁻ x, Φ x ∂μ) / p) ≤
        q * Cμ / p * E + ∑ i, q * ((∫⁻ x in S.funnel i s₀ ∩ G, Φ x ∂μ) / p) := by
      refine (mul_le_mul_right (ENNReal.div_le_div_right hsplit p) q).trans_eq ?_
      rw [← Finset.mul_sum]
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      ring
    refine h2.trans ?_
    refine (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hend i)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (add_le_add le_rfl (add_le_add hsum le_rfl)).trans_eq ?_
    rw [hK]
    ring
  refine h1.trans (add_le_add le_rfl ?_)
  have h5 : E ≤ ENNReal.ofReal (η / (κ + 1) * r + max C₃ 0) :=
    (hC₃ z hz r hr).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_max_left _ _)))
  refine (mul_le_mul_right h5 K).trans ?_
  rw [← ENNReal.ofReal_toReal hKt, ← hκ, ← ENNReal.ofReal_mul hκ0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : κ * (η / (κ + 1)) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  calc κ * (η / (κ + 1) * r + max C₃ 0) = κ * (η / (κ + 1)) * r + κ * max C₃ 0 := by ring
    _ ≤ η * r + κ * max C₃ 0 := add_le_add (mul_le_mul_of_nonneg_right h6 hr.le) le_rfl

/-! ### C5: the densities -/

/-- **C5**, upper density. One radius and the upper local condition at every end give
`D⁺ < 1`. -/
theorem upperDensity_lt_one_of_LCp {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1)
    (h : ∃ ε > 0, ∃ R ≥ 1, ∃ s < 1, ∀ i, LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    upperDensity S.carrier μ Λ < 1 := by
  obtain ⟨ε₀, hε₀, R, hR, s, hs, h⟩ := h
  set ε := min ε₀ (1 / 2)
  have hε0 : 0 < ε := lt_min hε₀ (by norm_num)
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  have h' : ∀ i, LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ) := fun i ζ h2 h3 ↦
    (h i ζ h2 h3).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (sub_le_sub_left (min_le_left _ _) 1)) _)
  obtain ⟨c, C₀, hc, hmass⟩ := exists_mass_P S hS hH hb
  obtain ⟨C, hC⟩ := exists_tsum_P_le_of_LCp S hS hH hb hΛ hsep h₀ h₁ hR hε0 (by linarith : ε < 1) hs
    (show 0 < ε * c / 4 by positivity) h'
  have hlim : upperDensity S.carrier μ Λ ≤ ENNReal.ofReal (1 - ε / 2) := by
    refine limsup_le_of_le (h := ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_ge_atTop ((C + ε * C₀ / 2) / (ε * c / 4))] with r hr hr'
    rw [div_le_iff₀ (by positivity)] at hr'
    refine iSup₂_le fun z hz ↦ ?_
    rw [densityRatio_eq S hH μ hΛ hz hr]
    refine ENNReal.div_le_of_le_mul ?_
    set M := (∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 * Real.pi)
    have h1 : ENNReal.ofReal (ε * c / 4 * r + C) ≤ ENNReal.ofReal (ε / 2) * M := by
      refine le_trans ?_ (mul_le_mul_right (hmass z hz r hr).1 _)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (hC z hz r hr).trans ((add_le_add le_rfl h1).trans_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by positivity)]
    congr 2
    ring
  exact hlim.trans_lt (ENNReal.ofReal_lt_one.2 (by linarith))

/-- **C5**, lower density. One radius and the lower local condition at every end give
`1 < D⁻`. -/
theorem one_lt_lowerDensity_of_LCm {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1)
    (h : ∃ ε > 0, ∃ R ≥ 1, ∃ s < 1, ∀ i, LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    1 < lowerDensity S.carrier μ Λ := by
  obtain ⟨ε, hε0, R, hR, s, hs, h⟩ := h
  obtain ⟨c, C₀, hc, hmass⟩ := exists_mass_P S hS hH hb
  obtain ⟨C, hC⟩ := exists_lintegral_P_le_of_LCm S hS hH hb hΛ hsep h₀ h₁ hR hs
    (show 0 < ε * c / 4 by positivity) h
  have hlim : ENNReal.ofReal (1 + ε / 2) ≤ lowerDensity S.carrier μ Λ := by
    refine le_liminf_of_le (h := ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (C₀ / c),
      eventually_ge_atTop ((C + ε * C₀ / 2) / (ε * c / 4))] with r hr hr₀ hr'
    rw [div_le_iff₀ (by positivity)] at hr'
    rw [div_lt_iff₀ hc] at hr₀
    refine le_iInf₂ fun z hz ↦ ?_
    rw [densityRatio_eq S hH μ hΛ hz hr]
    set M := (∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 * Real.pi)
    have hMt : M ≠ ∞ := (hmass z hz r hr).2
    have hM0 : M ≠ 0 := ((ENNReal.ofReal_pos.2 (by linarith : 0 < c * r - C₀)).trans_le
      (hmass z hz r hr).1).ne'
    have h1 : ENNReal.ofReal (ε * c / 4 * r + C) ≤ ENNReal.ofReal (ε / 2) * M := by
      refine le_trans ?_ (mul_le_mul_right (hmass z hz r hr).1 _)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hMt)).2 ?_
    have h2 := (hC z hz r hr).trans (add_le_add le_rfl h1)
    have h3 : ENNReal.ofReal (1 + ε) * M
        = ENNReal.ofReal (1 + ε / 2) * M + ENNReal.ofReal (ε / 2) * M := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring
    rw [h3] at h2
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMt)).1 h2
  exact (ENNReal.one_lt_ofReal.2 (by linarith)).trans_le hlim

end FRS.Density
