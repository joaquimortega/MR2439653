/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.MeanValue

/-!
# The averaging of the Green function in the collars (blueprint M14, C2-C5: tools)

The Green function of a large hyperbolic disc is read in the collar of each end and averaged with
the kernel of a fixed radius. The average is exact at the good centres (C1), and elsewhere it only
sees the bad set. Also: the sums of the kernel over a uniformly separated sequence, and the
quotient of the densities in terms of the Green function.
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

/-! ### The Green function read in a collar -/

/-- The point of the surface with coordinate `ζ` in the collar `i`; `z` outside the target. -/
noncomputable def collarPt (i : Fin S.numEnds) (z : X) : ℂ → X :=
  open scoped Classical in (S.collar i).target.piecewise (S.collar i).symm fun _ ↦ z

/-- The Green function `P` read in the collar `i`. -/
noncomputable def collarP (r : ℝ) (z : X) (i : Fin S.numEnds) (ζ : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (P S r z (collarPt S i z ζ))

/-- The kernel as a function with values in `ℝ≥0∞`. -/
noncomputable def ek (R : ℝ) (ζ w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (kap R ζ w)

/-- The kernel is measurable in both variables. -/
theorem measurable_ek_uncurry (R : ℝ) : Measurable (Function.uncurry (ek R)) :=
  (measurable_kap_uncurry R).ennreal_ofReal

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The collar coordinates of the points of the disc beyond `s₀`. -/
theorem collar_coord {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (i : Fin S.numEnds) {w : ℂ}
    (hw : s₀ < ‖w‖) (hw1 : ‖w‖ < 1) :
    w ∈ (S.collar i).target ∧ (S.collar i).symm w ∈ S.funnel i s₀ ∧
      S.collar i ((S.collar i).symm w) = w := by
  have hi := S.inner_mem i
  have ht : w ∈ (S.collar i).target := by
    rw [S.collar_target i]
    exact ⟨(h₀ i).trans hw, hw1.trans ((one_lt_inv₀ hi.1).2 hi.2)⟩
  refine ⟨ht, ⟨(S.collar i).map_target ht, ?_⟩, (S.collar i).right_inv ht⟩
  rw [(S.collar i).right_inv ht]
  exact ⟨hw, hw1⟩

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- On the target of the collar, `collarPt` is the inverse of the collar. -/
theorem collarPt_of_mem {i : Fin S.numEnds} {z : X} {ζ : ℂ} (h : ζ ∈ (S.collar i).target) :
    collarPt S i z ζ = (S.collar i).symm ζ := by
  classical
  exact piecewise_eq_of_mem _ _ _ h

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- On the funnel, `collarPt` inverts the collar. -/
theorem collarPt_collar {i : Fin S.numEnds} {z x : X} {s : ℝ} (h : x ∈ S.funnel i s) :
    collarPt S i z (S.collar i x) = x := by
  rw [collarPt_of_mem S ((S.collar i).map_source h.1), (S.collar i).left_inv h.1]

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
/-- The map `collarPt` is measurable. -/
theorem measurable_collarPt (i : Fin S.numEnds) (z : X) : Measurable (collarPt S i z) := by
  classical
  exact (S.collar i).continuousOn_symm.measurable_piecewise continuousOn_const
    (S.collar i).open_target.measurableSet

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The funnels of different ends are disjoint. -/
theorem pairwise_disjoint_funnel (s : ℝ) :
    Pairwise (Function.onFun Disjoint fun i ↦ S.funnel i s) := fun _ _ h ↦
  (S.disjoint_collar h).mono (fun _ hx ↦ hx.1) fun _ hx ↦ hx.1

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
/-- The integrals over disjoint parts of the funnels add up to at most the whole integral. -/
theorem sum_setLIntegral_le (μ : Measure X) (s : ℝ) (f : X → ℝ≥0∞) :
    ∑ i, ∫⁻ x in S.funnel i s, f x ∂μ ≤ ∫⁻ x, f x ∂μ := by
  rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion
    (fun i ↦ (isOpen_funnel S i s).measurableSet) (pairwise_disjoint_funnel S s)]
  exact setLIntegral_le_lintegral _ _

include hH

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The discs of the surface are open. -/
theorem isOpen_disc (z : X) (r : ℝ) : IsOpen (hypDisc S.carrier z r) :=
  isOpen_hypDisc S.isOpen_carrier hH z r

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] hH in
/-- The centre belongs to the discs of positive radius. -/
theorem mem_disc {z : X} (hz : z ∈ S.carrier) {r : ℝ} (hr : 0 < r) :
    z ∈ hypDisc S.carrier z r :=
  ⟨hz, by rw [hypEDist_self]; exact ENNReal.ofReal_pos.2 hr⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- `P` is nonnegative and vanishes at the centre and outside the disc. -/
theorem P_props {z : X} (hz : z ∈ S.carrier) {r : ℝ} (hr : 0 < r) :
    (∀ x, 0 ≤ P S r z x) ∧ P S r z z = 0 ∧ ∀ x ∉ hypDisc S.carrier z r, P S r z x = 0 := by
  have hzV := mem_disc S hz hr
  refine ⟨fun x ↦ ?_, green_self hzV, fun x hx ↦ green_eq_zero hx⟩
  rcases eq_or_ne x z with rfl | h
  · exact (green_self hzV).ge
  · exact (green_nonneg_mono S hH (isOpen_disc S hH z r) (fun _ h ↦ h.1) hzV).1 x h

omit [MeasurableSpace X] [BorelSpace X] in
/-- The function `P` read in a collar is measurable. -/
theorem measurable_collarP {z : X} (hz : z ∈ S.carrier) {r : ℝ} (hr : 0 < r)
    (i : Fin S.numEnds) : Measurable (collarP S r z i) := by
  classical
  have hV := isOpen_disc S hH z r
  have hHV : HasFunction (hypDisc S.carrier z r) := by
    obtain ⟨H, W, M, hW, hAW, hd, hM, hc⟩ := hH
    have hsub : hypDisc S.carrier z r ⊆ closure S.carrier :=
      fun x hx ↦ subset_closure hx.1
    exact ⟨H, W, M, hW, hsub.trans hAW, hd, fun x hx ↦ hM x (hsub hx), hc⟩
  have h := measurable_green (e := S.collar i) hV hHV (mem_disc S hz hr)
  refine Measurable.ennreal_ofReal ?_
  have heq : (fun ζ ↦ P S r z (collarPt S i z ζ)) = fun ζ ↦
      if ζ = S.collar i z then P S r z (collarPt S i z (S.collar i z))
      else ((S.collar i).target \ {S.collar i z}).indicator
        (green (hypDisc S.carrier z r) z ∘ (S.collar i).symm) ζ := by
    funext ζ
    split_ifs with h1
    · rw [h1]
    by_cases h2 : ζ ∈ (S.collar i).target
    · rw [indicator_of_mem (show ζ ∈ (S.collar i).target \ {S.collar i z} from ⟨h2, h1⟩),
        collarPt_of_mem S h2]
      rfl
    · rw [indicator_of_notMem (show ζ ∉ (S.collar i).target \ {S.collar i z} from fun h3 ↦ h2 h3.1)]
      have : collarPt S i z ζ = z := piecewise_eq_of_notMem _ _ _ h2
      rw [this, (P_props S hH hz hr).2.1]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton _) measurable_const h

omit [PreconnectedSpace X] in
/-- The sets of points where the distance to `z` is below or above a bound are measurable. -/
theorem measurableSet_dist_lt {z : X} (hz : z ∈ S.carrier) (a : ℝ) :
    MeasurableSet (S.carrier ∩ {w | dS S z w < a}) ∧
      MeasurableSet (S.carrier ∩ {w | a < dS S z w}) := by
  have hc : ContinuousOn (fun w ↦ dS S z w) S.carrier :=
    (dS_finite_continuous_triangle S hH).2.1.comp (continuousOn_const.prodMk continuousOn_id)
      fun w hw ↦ ⟨hz, hw⟩
  exact ⟨(hc.isOpen_inter_preimage S.isOpen_carrier isOpen_Iio).measurableSet,
    (hc.isOpen_inter_preimage S.isOpen_carrier isOpen_Ioi).measurableSet⟩

omit [PreconnectedSpace X] in
/-- The bad set is measurable. -/
theorem measurableSet_bad (s a r : ℝ) {z : X} (hz : z ∈ S.carrier) :
    MeasurableSet (bad S s a r z) := by
  have heq : bad S s a r z = S.core s ∪ (S.carrier ∩ {w | dS S z w < a}) ∪
      ((S.carrier ∩ {w | dS S z w < r}) \ (S.carrier ∩ {w | dS S z w < r - a})) := by
    ext w
    simp only [bad, mem_ofPred_eq, mem_union, Set.mem_sdiff, mem_inter_iff, not_and, not_lt]
    constructor
    · rintro ⟨hw, h | h | h⟩
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr ⟨hw, h⟩), Or.inr ⟨⟨hw, h.2⟩, fun _ ↦ h.1⟩]
    · rintro ((h | h) | h)
      exacts [⟨h.1, Or.inl h⟩, ⟨h.1, Or.inr (Or.inl h.2)⟩,
        ⟨h.1.1, Or.inr (Or.inr ⟨h.2 h.1.1, h.1.2⟩)⟩]
  have hcore : MeasurableSet (S.core s) :=
    S.isOpen_carrier.measurableSet.diff
      (MeasurableSet.iUnion fun i ↦ (isOpen_funnel S i s).measurableSet)
  rw [heq]
  exact (hcore.union (measurableSet_dist_lt S hH hz a).1).union
    ((measurableSet_dist_lt S hH hz r).1.diff (measurableSet_dist_lt S hH hz (r - a)).1)

omit [PreconnectedSpace X] in
/-- The good set is measurable. -/
theorem measurableSet_goodSet (t D r : ℝ) {z : X} (hz : z ∈ S.carrier) :
    MeasurableSet (goodSet S t D r z) := by
  have heq : goodSet S t D r z = (⋃ i, S.funnel i t) ∩ ((S.carrier ∩ {w | D < dS S z w}) ∩
      (S.carrier ∩ {w | dS S z w < r - D})) := by
    ext w
    refine and_congr_right fun hw ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    have := funnel_subset_carrier S i t hi
    simp only [mem_inter_iff, mem_ofPred_eq, this, true_and]
  rw [heq]
  exact (MeasurableSet.iUnion fun i ↦ (isOpen_funnel S i t).measurableSet).inter
    ((measurableSet_dist_lt S hH hz D).2.inter (measurableSet_dist_lt S hH hz (r - D)).1)

/-! ### The averaging -/

omit [MeasurableSpace X] [BorelSpace X] in
/-- At a good centre the average of `P` with the kernel is exact (C1). -/
theorem lintegral_collarP_mul_ek {s₀ s₁ R s D r : ℝ} (h₀ : ∀ i, S.inner i < s₀)
    (hs₀₁ : s₀ ≤ s₁) (hR : 1 ≤ R) {z : X} (hz : z ∈ S.carrier) (hr : 0 < r)
    {i : Fin S.numEnds} {w : ℂ} (hw : s₁ < ‖w‖) (hw1 : ‖w‖ < 1)
    (hnear : ∀ ζ ∈ 𝔻, dd ζ w ≤ R → s < ‖ζ‖ ∧ s₀ < ‖ζ‖ ∧
      dS S ((S.collar i).symm w) ((S.collar i).symm ζ) < D)
    (hgood : (S.collar i).symm w ∈ goodSet S s₁ D r z) :
    ∫⁻ ζ in {ζ | s < ‖ζ‖}, collarP S r z i ζ * ek R ζ w ∂areaDisc
      = ENNReal.ofReal (∫ v, kap R 0 v ∂areaDisc) * collarP S r z i w := by
  have hw𝔻 : w ∈ 𝔻 := mem_ball_zero_iff.2 hw1
  set V := hypDisc S.carrier z r
  have hV : IsOpen V := isOpen_disc S hH z r
  have hzV : z ∈ V := mem_disc S hz hr
  set e := S.collar i
  set u : ℂ → ℝ := green V z ∘ e.symm
  set U := e.target ∩ e.symm ⁻¹' (V \ {z})
  have hU : IsOpen U := e.isOpen_inter_preimage_symm (hV.sdiff isClosed_singleton)
  have hu : InnerProductSpace.HarmonicOnNhd u U :=
    (green_harmonic_submean S hH hV (fun _ h ↦ h.1) hzV i).1
  have hfin := (dS_finite_continuous_triangle S hH).1
  have hxS : e.symm w ∈ S.carrier :=
    funnel_subset_carrier S i s₀ (collar_coord S h₀ i (hs₀₁.trans_lt hw) hw1).2.1
  have hsub : ∀ ζ ∈ 𝔻, dd ζ w ≤ R → ζ ∈ U := by
    intro ζ hζ hd
    have hζ1 := mem_ball_zero_iff.1 hζ
    obtain ⟨-, hζ₀, hdist⟩ := hnear ζ hζ hd
    obtain ⟨ht, hfun, -⟩ := collar_coord S h₀ i hζ₀ hζ1
    have hyS : e.symm ζ ∈ S.carrier := funnel_subset_carrier S i s₀ hfun
    have h1 : dS S z (e.symm ζ) ≤ dS S z (e.symm w) + dS S (e.symm w) (e.symm ζ) := by
      unfold dS
      rw [← ENNReal.toReal_add (hfin z hz _ hxS) (hfin _ hxS _ hyS)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin z hz _ hxS, hfin _ hxS _ hyS⟩)
        ((dS_finite_continuous_triangle S hH).2.2 _ _ _)
    have h2 : dS S z (e.symm w) ≤ dS S z (e.symm ζ) + dS S (e.symm w) (e.symm ζ) := by
      have hcomm : dS S (e.symm w) (e.symm ζ) = dS S (e.symm ζ) (e.symm w) := by
        unfold dS
        rw [hypEDist_comm]
      rw [hcomm]
      unfold dS
      rw [← ENNReal.toReal_add (hfin z hz _ hyS) (hfin _ hyS _ hxS)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin z hz _ hyS, hfin _ hyS _ hxS⟩)
        ((dS_finite_continuous_triangle S hH).2.2 _ _ _)
    refine ⟨ht, ⟨hyS, ?_⟩, fun h ↦ ?_⟩
    · rw [ENNReal.lt_ofReal_iff_toReal_lt (hfin z hz _ hyS)]
      change dS S z (e.symm ζ) < r
      linarith [hgood.2.2]
    · have h3 : dS S z (e.symm ζ) = 0 := by
        rw [mem_singleton_iff.1 h, dS, hypEDist_self, ENNReal.toReal_zero]
      linarith [hgood.2.1]
  have hR0 : 0 < R := by linarith
  have hint := integrable_harmonic_mul_kap hR0 hw𝔻 hsub hu
  have hmean := integral_harmonic_mul_kap hR hw𝔻 hU hsub hu
  have hP := (P_props S hH hz hr).1
  have hu0 : ∀ ζ, 0 ≤ u ζ * kap R ζ w := fun ζ ↦ mul_nonneg (hP _) (kap_nonneg' _ _ _)
  have hwt : w ∈ e.target := (collar_coord S h₀ i (hs₀₁.trans_lt hw) hw1).1
  have hwP : collarP S r z i w = ENNReal.ofReal (u w) := by
    rw [collarP, collarPt_of_mem S hwt]
    rfl
  rw [hwP, ← ENNReal.ofReal_mul (integral_kap_pos hR).le, ← hmean,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall hu0),
    ← lintegral_indicator (measurableSet_lt measurable_const measurable_norm)]
  refine lintegral_congr_ae (ae_mem_disc_areaDisc.mono fun ζ hζ ↦ ?_)
  change _ = ENNReal.ofReal (u ζ * kap R ζ w)
  rcases eq_or_ne (kap R ζ w) 0 with h | h
  · simp [indicator_apply, ek, h]
  have hd : dd ζ w < R := lt_of_not_ge fun h' ↦ h (kap_eq_zero_of_le hR0 h')
  rw [indicator_of_mem (show ζ ∈ {ζ : ℂ | s < ‖ζ‖} from (hnear ζ hζ hd.le).1),
    collarP, collarPt_of_mem S (hsub ζ hζ hd.le).1, ek]
  exact (ENNReal.ofReal_mul (hP (e.symm ζ))).symm

omit [MeasurableSpace X] [BorelSpace X] in
/-- At a centre which is not good the average of `P` only sees the bad set. -/
theorem lintegral_collarP_mul_ek_le {s₀ s₁ s₂ R s D r : ℝ} (h₀ : ∀ i, S.inner i < s₀)
    (hs₀s : s₀ ≤ s) (hR : 0 < R) {z : X} (hz : z ∈ S.carrier) (hr : 0 < r)
    {i : Fin S.numEnds} {w : ℂ}
    (hbad : ∀ ζ : ℂ, s₀ < ‖ζ‖ → ‖ζ‖ < 1 → dd ζ w < R →
      (S.collar i).symm ζ ∈ hypDisc S.carrier z r →
      (S.collar i).symm w ∉ goodSet S s₁ D r z → (S.collar i).symm ζ ∈ bad S s₂ (2 * D) r z)
    (hgood : (S.collar i).symm w ∉ goodSet S s₁ D r z) :
    ∫⁻ ζ in {ζ | s < ‖ζ‖}, collarP S r z i ζ * ek R ζ w ∂areaDisc
      ≤ ∫⁻ ζ, ({ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1} ∩ collarPt S i z ⁻¹' bad S s₂ (2 * D) r z).indicator
          (collarP S r z i) ζ * ek R ζ w ∂areaDisc := by
  rw [← lintegral_indicator (measurableSet_lt measurable_const measurable_norm)]
  refine lintegral_mono_ae (ae_mem_disc_areaDisc.mono fun ζ hζ ↦ ?_)
  by_cases hsζ : ζ ∈ {ζ : ℂ | s < ‖ζ‖}
  swap
  · rw [indicator_of_notMem hsζ]
    exact zero_le
  rw [indicator_of_mem hsζ]
  rcases eq_or_ne (kap R ζ w) 0 with h | h
  · simp [ek, h]
  rcases eq_or_ne (collarP S r z i ζ) 0 with hP | hP
  · simp [hP]
  have hζ1 := mem_ball_zero_iff.1 hζ
  have hζ₀ : s₀ < ‖ζ‖ := hs₀s.trans_lt hsζ
  have ht := (collar_coord S h₀ i hζ₀ hζ1).1
  have hV : (S.collar i).symm ζ ∈ hypDisc S.carrier z r := by
    by_contra hc
    refine hP ?_
    rw [collarP, collarPt_of_mem S ht, (P_props S hH hz hr).2.2 _ hc, ENNReal.ofReal_zero]
  have hd : dd ζ w < R := lt_of_not_ge fun h' ↦ h (kap_eq_zero_of_le hR h')
  have hb := hbad ζ hζ₀ hζ1 hd hV hgood
  rw [indicator_of_mem]
  exact ⟨⟨hsζ, hζ1⟩, by rwa [mem_preimage, collarPt_of_mem S ht]⟩

/-- The integral of `P` over the part of the collar in a set is controlled by that of the
surface. -/
theorem lintegral_collarP_indicator_le {A : Measure X} {s₀ : ℝ} {B : ℝ≥0} (hB : B ≠ 0)
    {z : X} (hz : z ∈ S.carrier) {r : ℝ} (hr : 0 < r) {i : Fin S.numEnds}
    (hlow : B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A)
    {N : Set ℂ} {Y : Set X} (hN : MeasurableSet N) (hY : MeasurableSet Y)
    (hNs : N ⊆ {ζ | s₀ < ‖ζ‖}) (hNY : ∀ ζ ∈ N, collarPt S i z ζ ∈ Y) :
    ∫⁻ ζ, N.indicator (collarP S r z i) ζ ∂areaDisc
      ≤ B * ∫⁻ x in Y, ENNReal.ofReal (P S r z x) ∂A := by
  have hm : Measurable (N.indicator (collarP S r z i)) :=
    (measurable_collarP S hH hz hr i).indicator hN
  have haem : AEMeasurable (S.collar i) (A.restrict (S.funnel i s₀)) :=
    ((S.collar i).continuousOn.mono fun x (hx : x ∈ S.funnel i s₀) ↦ hx.1).aemeasurable
      (isOpen_funnel S i s₀).measurableSet
  have h1 : areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ B • S.push i s₀ A := by
    refine Measure.le_iff'.2 fun t ↦ ?_
    have h := Measure.le_iff'.1 hlow t
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul] at h ⊢
    rwa [ENNReal.coe_inv hB, ENNReal.inv_mul_le_iff (by exact_mod_cast hB)
      ENNReal.coe_ne_top] at h
  calc ∫⁻ ζ, N.indicator (collarP S r z i) ζ ∂areaDisc
      = ∫⁻ ζ in {ζ | s₀ < ‖ζ‖}, N.indicator (collarP S r z i) ζ ∂areaDisc :=
        (setLIntegral_eq_of_support_subset
          ((Function.support_subset_iff'.2 fun x hx ↦ indicator_of_notMem hx _).trans hNs)).symm
    _ ≤ ∫⁻ ζ, N.indicator (collarP S r z i) ζ ∂(B • S.push i s₀ A) := lintegral_mono' h1 le_rfl
    _ = B * ∫⁻ x in S.funnel i s₀, N.indicator (collarP S r z i) (S.collar i x) ∂A := by
        rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, FiniteSurface.push,
          lintegral_map' hm.aemeasurable haem]
    _ ≤ B * ∫⁻ x in Y, ENNReal.ofReal (P S r z x) ∂A := by
        refine mul_le_mul_right ?_ _
        rw [← lintegral_indicator hY]
        refine (setLIntegral_mono' (isOpen_funnel S i s₀).measurableSet fun x hx ↦ ?_).trans
          (setLIntegral_le_lintegral (S.funnel i s₀) _)
        by_cases h : S.collar i x ∈ N
        swap
        · rw [indicator_of_notMem h]
          exact zero_le
        have h2 := hNY _ h
        rw [collarPt_collar S hx] at h2
        rw [indicator_of_mem h, indicator_of_mem h2, collarP, collarPt_collar S hx]

include hS

omit [PreconnectedSpace X] in
/-- A uniformly separated sequence is countable. -/
theorem countable_of_separated {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) : Λ.Countable := by
  obtain ⟨x, hx⟩ := S.isConnected_carrier.nonempty
  have h : Λ ⊆ ⋃ n : ℕ, Λ ∩ hypDisc S.carrier x n := fun l hl ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (dS S x l)
    refine mem_iUnion.2 ⟨n, hl, hΛ hl, ?_⟩
    rw [ENNReal.lt_ofReal_iff_toReal_lt ((dS_finite_continuous_triangle S hH).1 x hx l (hΛ hl))]
    exact hn
  refine (countable_iUnion fun n : ℕ ↦ ?_).mono h
  obtain ⟨N, hN⟩ := (exists_card_le_and_separated S hS hH hΛ hsep).1 n
  exact (finite_of_encard_le_coe (hN x hx)).countable

omit [PreconnectedSpace X] in
/-- The sums of the kernel over the points of a uniformly separated sequence in a collar are
bounded. -/
theorem exists_discSum_le {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ R : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1)
    (hR : 0 < R) : ∃ M : ℝ≥0, ∀ i, ∀ ζ ∈ 𝔻, discSum R (S.pts i s₀ Λ) ζ ≤ M := by
  obtain ⟨δ, hδ, h⟩ := (exists_card_le_and_separated S hS hH hΛ hsep).2 s₀ h₁ h₀
  refine ⟨(⌊pack δ R⌋₊ : ℝ≥0) * kapBound.toNNReal, fun i ζ hζ ↦ ?_⟩
  have hsepi : Sep δ (S.pts i s₀ Λ) := by
    refine ⟨?_, h i⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 hx.2.2.2
  obtain ⟨hfin, hcard⟩ := ncard_le_pack hδ hR hsepi hζ
  set F := hfin.toFinset
  have h1 : discSum R (S.pts i s₀ Λ) ζ = ∑ l ∈ F, ENNReal.ofReal (kap R ζ l) := by
    unfold discSum
    rw [tsum_subtype (S.pts i s₀ Λ) fun l ↦ ENNReal.ofReal (kap R ζ l),
      tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finite.mem_toFinset] at hl
      exact indicator_of_mem hl.1 _
    · intro l hl
      by_cases hl' : l ∈ S.pts i s₀ Λ
      swap
      · exact indicator_of_notMem hl' _
      have : R ≤ dd ζ l := not_lt.1 fun h' ↦ hl (hfin.mem_toFinset.2 ⟨hl', h'⟩)
      rw [indicator_of_mem hl', kap_eq_zero_of_le hR this, ENNReal.ofReal_zero]
  have h2 : F.card ≤ ⌊pack δ R⌋₊ := by
    refine Nat.le_floor ?_
    rwa [← ncard_eq_toFinset_card _ hfin]
  rw [h1]
  calc ∑ l ∈ F, ENNReal.ofReal (kap R ζ l)
      ≤ ∑ _l ∈ F, ENNReal.ofReal kapBound :=
        Finset.sum_le_sum fun l _ ↦ ENNReal.ofReal_le_ofReal (kap_le_kapBound hR _ _)
    _ = F.card * ENNReal.ofReal kapBound := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ⌊pack δ R⌋₊ * ENNReal.ofReal kapBound := mul_le_mul_left (by exact_mod_cast h2) _
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_natCast]
        rfl

omit hS hH [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- A sum over the part of `Λ` in a funnel is at most the sum over its image in the collar. -/
theorem tsum_funnel_le (Λ : Set X) (s : ℝ) (i : Fin S.numEnds) (Y : Set X)
    (f : X → ℝ≥0∞) (g : ℂ → ℝ≥0∞) (h : ∀ x ∈ S.funnel i s, x ∈ Y → f x ≤ g (S.collar i x)) :
    ∑' l : Λ, (S.funnel i s ∩ Y).indicator f l ≤ ∑' w : S.pts i s Λ, g w := by
  rw [tsum_subtype Λ fun x ↦ (S.funnel i s ∩ Y).indicator f x]
  simp_rw [indicator_indicator]
  rw [← tsum_subtype (Λ ∩ (S.funnel i s ∩ Y)) f]
  let j : ↥(Λ ∩ (S.funnel i s ∩ Y)) → S.pts i s Λ := fun x ↦
    ⟨S.collar i x, x, ⟨x.property.1, x.property.2.1⟩, rfl⟩
  have hj : Function.Injective j := fun x y hxy ↦
    Subtype.ext <| (S.collar i).injOn x.property.2.1.1 y.property.2.1.1 (congrArg Subtype.val hxy)
  refine (tsum_le_tsum fun x ↦ ?_).trans
    (tsum_comp_le_tsum_of_injective hj fun w ↦ g w)
  exact h x x.property.2.1 x.property.2.2

omit hS hH [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The push-forward of `μ` to a collar is carried by `s₀ < |w| < 1`. -/
theorem ae_push_mem [IsManifold 𝓘(ℂ) 1 X] [MeasurableSpace X] [BorelSpace X]
    (i : Fin S.numEnds) (s₀ : ℝ) (μ : Measure X) :
    ∀ᵐ w ∂S.push i s₀ μ, s₀ < ‖w‖ ∧ ‖w‖ < 1 := by
  have haem : AEMeasurable (S.collar i) (μ.restrict (S.funnel i s₀)) :=
    ((S.collar i).continuousOn.mono fun x (hx : x ∈ S.funnel i s₀) ↦ hx.1).aemeasurable
      (isOpen_funnel S i s₀).measurableSet
  unfold FiniteSurface.push
  refine (ae_map_iff haem ?_).2 ((ae_restrict_mem (isOpen_funnel S i s₀).measurableSet).mono
    fun x hx ↦ hx.2)
  exact (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

/-! ### Splitting `P` into the good points and the bad set -/

omit hS [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] hH in
/-- A point of the disc which is not good belongs to the bad set. -/
theorem mem_bad_of_notMem_goodSet {s₁ s₂ D r : ℝ} (hs₁₂ : s₁ ≤ s₂) (hD : 1 / 2 < D) {z x : X}
    (hr : 0 < r) (hV : x ∈ hypDisc S.carrier z r) (hg : x ∉ goodSet S s₁ D r z) :
    x ∈ bad S s₂ (2 * D) r z := by
  have hxr : dS S z x < r := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hV.2
    rwa [ENNReal.toReal_ofReal hr.le] at h
  refine ⟨hV.1, ?_⟩
  by_cases hf : x ∈ ⋃ i, S.funnel i s₁
  · by_cases h2 : D < dS S z x
    · have h3 : r - D ≤ dS S z x := not_lt.1 fun h3 ↦ hg ⟨hf, h2, h3⟩
      exact Or.inr (Or.inr ⟨by linarith, hxr⟩)
    · exact Or.inr (Or.inl (by linarith [not_lt.1 h2]))
  · refine Or.inl ⟨hV.1, fun h2 ↦ hf ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h2
    exact mem_iUnion.2 ⟨j, hj.1, hs₁₂.trans_lt hj.2.1, hj.2.2⟩

omit hS hH [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The sums over the parts of a set in the different funnels add up to at most the whole sum. -/
theorem sum_tsum_funnel_le (s : ℝ) (L : Set X) (f : X → ℝ≥0∞) :
    ∑ i, ∑' l : L, (S.funnel i s).indicator f l ≤ ∑' l : L, f l := by
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine tsum_le_tsum fun l ↦ ?_
  by_cases hf : ∃ i, (l : X) ∈ S.funnel i s
  · obtain ⟨i, hi⟩ := hf
    rw [Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem
      (fun hj ↦ (pairwise_disjoint_funnel S s hji).le_bot ⟨hj, hi⟩) _)
      (fun h ↦ (h (Finset.mem_univ i)).elim), indicator_of_mem hi]
  · rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun hi ↦ hf ⟨i, hi⟩) _]
    exact zero_le

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- The sum of `P` over `Λ` splits into the bad points and the good points of the ends. -/
theorem tsum_P_le_split {Λ : Set X} {s₀ s₁ s₂ D r : ℝ} (hs₀₁ : s₀ ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) (hD : 1 / 2 < D) {z : X} (hz : z ∈ S.carrier) (hr : 0 < r) :
    ∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) ≤
      (∑' l : ↥(Λ ∩ bad S s₂ (2 * D) r z ∩ {w | 1 / 2 < dS S z w}),
          ENNReal.ofReal (P S r z l)) +
        ∑ i, ∑' w : S.pts i s₀ Λ,
          (collarPt S i z ⁻¹' goodSet S s₁ D r z).indicator (collarP S r z i) w := by
  have hP := P_props S hH hz hr
  set Φ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (P S r z x) with hΦ
  set Y := bad S s₂ (2 * D) r z
  set G := goodSet S s₁ D r z
  set L := Λ ∩ {w | 1 / 2 < dS S z w} with hL
  have h1 : ∀ l : L, Φ l ≤ Y.indicator Φ l + ∑ i, (S.funnel i s₀ ∩ G).indicator Φ l := by
    rintro ⟨l, hl⟩
    change Φ l ≤ Y.indicator Φ l + ∑ i, (S.funnel i s₀ ∩ G).indicator Φ l
    by_cases hg : l ∈ G
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hg.1
      have hi' : l ∈ S.funnel i s₀ := ⟨hi.1, hs₀₁.trans_lt hi.2.1, hi.2.2⟩
      refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_univ i)))
      rw [indicator_of_mem (show l ∈ S.funnel i s₀ ∩ G from ⟨hi', hg⟩)]
    · by_cases hV : l ∈ hypDisc S.carrier z r
      swap
      · have : Φ l = 0 := by rw [hΦ]; simp only [hP.2.2 l hV, ENNReal.ofReal_zero]
        rw [this]
        exact zero_le
      refine le_add_right ?_
      have hlY : l ∈ Y := mem_bad_of_notMem_goodSet S hs₁₂ hD hr hV hg
      rw [indicator_of_mem hlY]
  refine (tsum_le_tsum h1).trans ?_
  rw [tsum_add, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
  · rw [tsum_subtype L fun x ↦ Y.indicator Φ x, indicator_indicator,
      ← tsum_subtype (L ∩ Y) Φ]
    exact tsum_congr_set_coe Φ (by rw [hL, inter_right_comm])
  · refine le_trans (tsum_mono_subtype _ (show L ⊆ Λ from inter_subset_left)) ?_
    refine tsum_funnel_le S Λ s₀ i G Φ _ fun x hx hxG ↦ ?_
    have hxi : S.collar i x ∈ collarPt S i z ⁻¹' G := by
      rwa [mem_preimage, collarPt_collar S hx]
    rw [indicator_of_mem hxi, collarP, collarPt_collar S hx]

omit hS in
/-- The integral of `P` splits into the bad set and the good parts of the ends. -/
theorem lintegral_P_le_split {μ A : Measure X} {s₀ s₁ s₂ D r : ℝ} (hs₀₁ : s₀ ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) (hD : 1 / 2 < D) {z : X} (hz : z ∈ S.carrier) (hr : 0 < r) {C : ℝ≥0}
    (hμ : μ.restrict S.carrier ≤ C • A.restrict S.carrier) :
    ∫⁻ x, ENNReal.ofReal (P S r z x) ∂μ ≤
      C * (∫⁻ x in bad S s₂ (2 * D) r z, ENNReal.ofReal (P S r z x) ∂A) +
        ∑ i, ∫⁻ x in S.funnel i s₀ ∩ goodSet S s₁ D r z, ENNReal.ofReal (P S r z x) ∂μ := by
  have hP := P_props S hH hz hr
  set Φ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (P S r z x) with hΦ
  set Y := bad S s₂ (2 * D) r z
  set G := goodSet S s₁ D r z
  have hYm : MeasurableSet Y := measurableSet_bad S hH _ _ _ hz
  have hGm : MeasurableSet G := measurableSet_goodSet S hH _ _ _ hz
  set U := Y ∪ ⋃ i, S.funnel i s₀ ∩ G
  have hUm : MeasurableSet U := hYm.union
    (MeasurableSet.iUnion fun i ↦ (isOpen_funnel S i s₀).measurableSet.inter hGm)
  have h1 : U.indicator Φ = Φ := by
    refine indicator_eq_self.2 fun x hx ↦ ?_
    have hV : x ∈ hypDisc S.carrier z r := by
      by_contra hc
      refine hx ?_
      rw [hΦ]
      simp only [hP.2.2 x hc, ENNReal.ofReal_zero]
    by_cases hg : x ∈ G
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hg.1
      exact Or.inr (mem_iUnion.2 ⟨i, ⟨hi.1, hs₀₁.trans_lt hi.2.1, hi.2.2⟩, hg⟩)
    exact Or.inl (mem_bad_of_notMem_goodSet S hs₁₂ hD hr hV hg)
  have h2 : ∫⁻ x in Y, Φ x ∂μ ≤ C * ∫⁻ x in Y, Φ x ∂A := by
    have h3 := Measure.restrict_mono (subset_refl Y) hμ
    have hYS : Y ⊆ S.carrier := fun x hx ↦ hx.1
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hYS,
      Measure.restrict_restrict_of_subset hYS] at h3
    refine (lintegral_mono' h3 le_rfl).trans_eq ?_
    rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  calc ∫⁻ x, Φ x ∂μ = ∫⁻ x in U, Φ x ∂μ := by rw [← lintegral_indicator hUm, h1]
    _ ≤ (∫⁻ x in Y, Φ x ∂μ) + ∫⁻ x in ⋃ i, S.funnel i s₀ ∩ G, Φ x ∂μ :=
        lintegral_union_le _ _ _
    _ ≤ _ := by
        refine add_le_add h2 ((lintegral_iUnion_le _ _).trans_eq ?_)
        rw [tsum_fintype]

/-! ### Change of variables to a collar -/

omit hS in
/-- The integral of `P` over a part of a funnel, read in the collar. -/
theorem setLIntegral_funnel_inter (μ : Measure X) (s₀ : ℝ) {z : X} (hz : z ∈ S.carrier) {r : ℝ}
    (hr : 0 < r) (i : Fin S.numEnds) {G : Set X} (hGm : MeasurableSet G) :
    ∫⁻ x in S.funnel i s₀ ∩ G, ENNReal.ofReal (P S r z x) ∂μ =
      ∫⁻ w, (collarPt S i z ⁻¹' G).indicator (collarP S r z i) w ∂S.push i s₀ μ := by
  have hGim := hGm.preimage (measurable_collarPt S i z)
  have haem : AEMeasurable (S.collar i) (μ.restrict (S.funnel i s₀)) :=
    ((S.collar i).continuousOn.mono fun x (hx : x ∈ S.funnel i s₀) ↦ hx.1).aemeasurable
      (isOpen_funnel S i s₀).measurableSet
  rw [FiniteSurface.push, lintegral_map'
      ((measurable_collarP S hH hz hr i).indicator hGim).aemeasurable haem,
    inter_comm, ← Measure.restrict_restrict hGm, ← lintegral_indicator hGm]
  refine setLIntegral_congr_fun (isOpen_funnel S i s₀).measurableSet fun x hx ↦ ?_
  have h2 : collarPt S i z (S.collar i x) = x := collarPt_collar S hx
  have h3 : S.collar i x ∈ collarPt S i z ⁻¹' G ↔ x ∈ G := by rw [mem_preimage, h2]
  have h4 : collarP S r z i (S.collar i x) = ENNReal.ofReal (P S r z x) := by rw [collarP, h2]
  by_cases hg : x ∈ G
  · rw [indicator_of_mem hg, indicator_of_mem (h3.2 hg), h4]
  · rw [indicator_of_notMem hg, indicator_of_notMem (mt h3.1 hg)]

omit hS hH [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The sum of `P` over the points of one collar which come from a set far from `z` is at most
its sum over the points of `Λ` far from `z`. -/
theorem tsum_collarP_le_tsum (r : ℝ) (Λ : Set X) (s₀ : ℝ) (z : X) (i : Fin S.numEnds) {G : Set X}
    (hfar : ∀ x ∈ G, 1 / 2 < dS S z x) :
    ∑' w : S.pts i s₀ Λ, (collarPt S i z ⁻¹' G).indicator (collarP S r z i) w ≤
      ∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}),
        (S.funnel i s₀).indicator (fun x ↦ ENNReal.ofReal (P S r z x)) l := by
  set Φ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (P S r z x)
  set L := Λ ∩ {w | 1 / 2 < dS S z w} with hL
  let j : S.pts i s₀ Λ → Λ := fun w ↦
    ⟨(S.collar i).symm w, by
      obtain ⟨_, x, hx, rfl⟩ := w
      change (S.collar i).symm (S.collar i x) ∈ Λ
      rw [(S.collar i).left_inv hx.2.1]
      exact hx.1⟩
  have hmem : ∀ w : S.pts i s₀ Λ, (w : ℂ) ∈ (S.collar i).target ∧ (j w : X) ∈ S.funnel i s₀ := by
    rintro ⟨_, x, hx, rfl⟩
    refine ⟨(S.collar i).map_source hx.2.1, ?_⟩
    change (S.collar i).symm (S.collar i x) ∈ S.funnel i s₀
    rw [(S.collar i).left_inv hx.2.1]
    exact hx.2
  have hj : Function.Injective j := fun v w hvw ↦ Subtype.ext <|
    (S.collar i).symm.injOn (hmem v).1 (hmem w).1 (congrArg Subtype.val hvw)
  have h17 : ∑' l : L, (S.funnel i s₀).indicator Φ l
      = ∑' l : Λ, ({w | 1 / 2 < dS S z w} ∩ S.funnel i s₀).indicator Φ l := by
    rw [tsum_subtype L fun x ↦ (S.funnel i s₀).indicator Φ x,
      tsum_subtype Λ fun x ↦ ({w | 1 / 2 < dS S z w} ∩ S.funnel i s₀).indicator Φ x,
      hL, indicator_indicator, indicator_indicator, inter_assoc]
  rw [h17]
  refine le_trans (tsum_le_tsum fun w ↦ ?_) (tsum_comp_le_tsum_of_injective hj
    fun l : Λ ↦ ({w | 1 / 2 < dS S z w} ∩ S.funnel i s₀).indicator Φ l)
  by_cases hg : (w : ℂ) ∈ collarPt S i z ⁻¹' G
  swap
  · rw [indicator_of_notMem hg]
    exact zero_le
  have hjg : (j w : X) ∈ G := by rwa [mem_preimage, collarPt_of_mem S (hmem w).1] at hg
  rw [indicator_of_mem hg, indicator_of_mem
    (show (j w : X) ∈ {w | 1 / 2 < dS S z w} ∩ S.funnel i s₀ from ⟨hfar _ hjg, (hmem w).2⟩),
    collarP, collarPt_of_mem S (hmem w).1]

/-! ### The quotient of the densities -/

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- The quotient of the densities, in terms of `P` on the whole surface. -/
theorem densityRatio_eq [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {Λ : Set X}
    (hΛ : Λ ⊆ S.carrier) {z : X} (hz : z ∈ S.carrier) {r : ℝ} (hr : 0 < r) :
    densityRatio S.carrier μ Λ r z =
      (∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l)) /
        ((∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 * Real.pi)) := by
  have hP := P_props S hH hz hr
  unfold densityRatio
  congr 1
  · set V := hypDisc S.carrier z r
    set t : Set X := {l | l ∈ Λ ∧ ENNReal.ofReal (1 / 2) < hypEDist S.carrier z l ∧ l ∈ V}
    change ∑' l : t, ENNReal.ofReal (P S r z l) = _
    rw [tsum_subtype t fun l ↦ ENNReal.ofReal (P S r z l),
      tsum_subtype (Λ ∩ {w | 1 / 2 < dS S z w}) fun l ↦ ENNReal.ofReal (P S r z l)]
    refine tsum_congr fun l ↦ ?_
    by_cases hl : l ∈ Λ
    swap
    · rw [indicator_of_notMem (fun h : l ∈ t ↦ hl h.1),
        indicator_of_notMem (fun h : l ∈ Λ ∩ {w | 1 / 2 < dS S z w} ↦ hl h.1)]
    have hfin := (dS_finite_continuous_triangle S hH).1 z hz l (hΛ hl)
    have hhalf : ENNReal.ofReal (1 / 2) < hypEDist S.carrier z l ↔ 1 / 2 < dS S z l :=
      ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hfin
    by_cases h2 : 1 / 2 < dS S z l
    swap
    · rw [indicator_of_notMem (fun h : l ∈ t ↦ h2 (hhalf.1 h.2.1)),
        indicator_of_notMem (fun h : l ∈ Λ ∩ {w | 1 / 2 < dS S z w} ↦ h2 h.2)]
    rw [indicator_of_mem (show l ∈ Λ ∩ {w | 1 / 2 < dS S z w} from ⟨hl, h2⟩)]
    by_cases hV : l ∈ V
    · rw [indicator_of_mem (show l ∈ t from ⟨hl, hhalf.2 h2, hV⟩)]
    · rw [indicator_of_notMem (fun h : l ∈ t ↦ hV h.2.2), hP.2.2 l hV, ENNReal.ofReal_zero]
  · congr 1
    change ∫⁻ w in hypDisc S.carrier z r, ENNReal.ofReal (P S r z w) ∂μ = _
    refine setLIntegral_eq_of_support_subset (Function.support_subset_iff'.2 fun x hx ↦ ?_)
    rw [hP.2.2 x hx, ENNReal.ofReal_zero]

/-- The integral of `P` over `2π` is finite, and it grows at least linearly with the radius. -/
theorem exists_mass_P {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ S.carrier, ∀ r > 0,
      ENNReal.ofReal (c * r - C) ≤
          (∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 * Real.pi) ∧
        (∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 * Real.pi) ≠ ∞ := by
  obtain ⟨A, hA⟩ := S.exists_isHypArea hS
  obtain ⟨cμ, Cμ, hcμ, hlo, hup⟩ := restrict_carrier_bounds S hS hb hA
  obtain ⟨c₀, C₀, hc₀, hmass⟩ := mass_lower S hS hH hA
  have : (0 : ℝ) < cμ := by exact_mod_cast hcμ
  have h2π := Real.two_pi_pos
  have hp0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 h2π).ne'
  refine ⟨cμ * c₀ / (2 * Real.pi), cμ * C₀ / (2 * Real.pi), by positivity, fun z hz r hr ↦ ?_⟩
  have hP := P_props S hH hz hr
  set V := hypDisc S.carrier z r with hV
  have hVo : IsOpen V := isOpen_disc S hH z r
  have hVS : V ⊆ S.carrier := fun w hw ↦ hw.1
  have hVm : MeasurableSet V := hVo.measurableSet
  have hres : ∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ = ∫⁻ w in V, ENNReal.ofReal (P S r z w) ∂μ :=
    (setLIntegral_eq_of_support_subset (Function.support_subset_iff'.2 fun x hx ↦ by
      rw [hP.2.2 x hx, ENNReal.ofReal_zero])).symm
  have hVlo := Measure.restrict_mono (subset_refl V) hlo
  have hVup := Measure.restrict_mono (subset_refl V) hup
  rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hVS,
    Measure.restrict_restrict_of_subset hVS] at hVlo hVup
  constructor
  · have h1 : (cμ : ℝ≥0∞) * ENNReal.ofReal (c₀ * r - C₀) ≤
        ∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ := by
      rw [hres]
      refine le_trans ?_ (lintegral_mono' hVlo le_rfl)
      rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      exact mul_le_mul_right (hmass z hz r hr) _
    refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right h1 _)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul cμ.coe_nonneg,
      ← ENNReal.ofReal_div_of_pos h2π]
    congr 1
    ring
  · refine ENNReal.div_ne_top ?_ hp0
    -- the disc lies in a compact set of the surface, where `P` is below the Green function
    obtain ⟨K, hKS, hKc, hK⟩ := exists_isCompact_hypDisc_subset S hS hH isCompact_singleton
      (singleton_subset_iff.2 hz) r
    obtain ⟨M, hM⟩ := (exists_lintegral_green_le S hS hH hA).1 K hKS hKc
    have hVK : V ⊆ K := hK z rfl
    have h1 : ∫⁻ w in V, ENNReal.ofReal (P S r z w) ∂A ≤ M := by
      refine le_trans ?_ (hM z hz)
      refine le_trans ?_ (lintegral_mono_set hVK)
      refine lintegral_mono_ae (ae_restrict_of_forall_mem hVm fun w hw ↦ ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne w z with rfl | hne
      · rw [hP.2.1]
        exact (green_nonneg_mono S hH S.isOpen_carrier subset_rfl hz).2.2 S.carrier S.isOpen_carrier
          subset_rfl subset_rfl w |> fun _ ↦ green_self hz |>.ge
      · exact (green_nonneg_mono S hH hVo hVS (mem_disc S hz hr)).2.2 S.carrier S.isOpen_carrier hVS
          subset_rfl
          w hne
    rw [hres]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_top_of_le_ne_top ENNReal.coe_ne_top h1) : (Cμ : ℝ≥0∞) * _ ≠ ∞)
      ((lintegral_mono' hVup le_rfl).trans_eq ?_)
    rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

end FRS.Density
