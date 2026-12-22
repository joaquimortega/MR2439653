/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Defs
public import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Vague limits on the disc and bounded hyperbolic density (blueprint M12, C1)

Vague compactness on the unit disc, and the two facts that upper and lower bounds of the
hyperbolic density of measures pass to vague limits.

The limit must be assumed to be carried by the disc and finite on its compact subsets:
`VagueDisc` does not see the mass outside the disc, and the integral of a function which is not
integrable is zero.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

namespace FRS

variable {ν : Measure ℂ} {b : ℝ≥0}

/-! ### Vague compactness on the disc -/

/-- Vague compactness on the unit disc: a sequence of measures with uniformly bounded masses on
each compact subset of the disc has a vaguely convergent subsequence, whose limit is carried by
the disc and finite on its compact subsets. -/
theorem exists_subseq_vagueDisc (ν : ℕ → Measure ℂ)
    (hν : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ⨆ n, ν n K ≠ ∞) :
    ∃ (ν' : Measure ℂ) (k : ℕ → ℕ), StrictMono k ∧ ν' (ball 0 1)ᶜ = 0 ∧
      (∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ν' K < ∞) ∧ VagueDisc (fun j ↦ ν (k j)) ν' := by
  set D : Set ℂ := ball 0 1
  have hDm : MeasurableSet D := measurableSet_ball
  have : LocallyCompactSpace D := isOpen_ball.locallyCompactSpace
  have he : MeasurableEmbedding (Subtype.val : D → ℂ) := MeasurableEmbedding.subtypeVal hDm
  set σ : ℕ → Measure D := fun n ↦ (ν n).comap Subtype.val with hσ
  have hσK : ∀ (n) (K : Set D), σ n K = ν n (Subtype.val '' K) := fun n K ↦
    he.comap_apply _ _
  obtain ⟨σ', k, hσ', hk, -, hlim⟩ :=
    TauCeti.exists_subseq_tendsto_integral_of_iSup_measure_ne_top σ (S := range σ)
      (fun K hK ↦ by
        rw [iSup_range]
        simp only [hσK]
        exact hν _ (Subtype.coe_image_subset _ _) (hK.image continuous_subtypeVal))
      (Frequently.of_forall fun n ↦ mem_range_self n)
  refine ⟨σ'.map Subtype.val, k, hk, ?_, fun K hK hKc ↦ ?_, fun χ hχ hc hs ↦ ?_⟩
  · rw [he.map_apply]
    have : (Subtype.val ⁻¹' (ball 0 1)ᶜ : Set D) = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hx x.property
    rw [this, measure_empty]
  · rw [he.map_apply]
    refine IsCompact.measure_lt_top ?_
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hKc
    · rwa [Subtype.range_coe]
  · have hcs : HasCompactSupport (fun x : D ↦ χ x) := by
      have h1 : IsCompact (Subtype.val ⁻¹' tsupport χ : Set D) := by
        rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
        · exact hc
        · rwa [Subtype.range_coe]
      exact HasCompactSupport.of_support_subset_isCompact h1 fun x hx ↦ subset_tsupport χ hx
    have h2 := hlim ⟨⟨fun x : D ↦ χ x, hχ.comp continuous_subtypeVal⟩, hcs⟩
    have h3 : ∀ m : Measure ℂ, ∫ x : D, χ x ∂(m.comap Subtype.val) = ∫ x, χ x ∂m := by
      intro m
      rw [integral_subtype_comap hDm χ, setIntegral_eq_integral_of_forall_compl_eq_zero]
      exact fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h)
    rw [he.integral_map]
    simpa only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, hσ, h3] using h2

/-! ### Measures of bounded density -/

/-- A measure of bounded hyperbolic density is carried by the disc. -/
theorem measure_compl_ball_of_le (h : ν ≤ b • hyperbolicArea) : ν (ball 0 1)ᶜ = 0 := by
  have h0 : hyperbolicArea (ball (0 : ℂ) 1)ᶜ = 0 := by
    have := ae_iff.1 ae_mem_ball_hyperbolicArea
    exact this
  exact le_antisymm ((h _).trans (by simp [h0])) zero_le

/-- A measure of bounded hyperbolic density is finite on the compact subsets of the disc. -/
theorem measure_lt_top_of_le_smul_hyperbolicArea (h : ν ≤ b • hyperbolicArea) {K : Set ℂ}
    (hK : K ⊆ ball (0 : ℂ) 1) (hKc : IsCompact K) : ν K < ∞ := by
  have h1 : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2)⁻¹ ^ 2) K := by
    refine ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_) 2
    exact (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 (hK hx))).ne'
  have h2 : hyperbolicArea K < ∞ := by
    rw [hyperbolicArea_apply_of_subset hKc.measurableSet hK]
    exact (h1.integrableOn_compact hKc).lintegral_lt_top
  refine (h K).trans_lt ?_
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top h2

/-- A measure of bounded density is bounded on each compact subset of the disc, uniformly in the
measure: a sequence of such measures has a vaguely convergent subsequence. -/
theorem exists_subseq_vagueDisc_of_le {ν : ℕ → Measure ℂ} (h : ∀ n, ν n ≤ b • hyperbolicArea) :
    ∃ (ν' : Measure ℂ) (k : ℕ → ℕ), StrictMono k ∧ ν' (ball 0 1)ᶜ = 0 ∧
      (∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ν' K < ∞) ∧ VagueDisc (fun j ↦ ν (k j)) ν' := by
  refine exists_subseq_vagueDisc ν fun K hK hKc ↦ ?_
  have h1 := measure_lt_top_of_le_smul_hyperbolicArea (ν := b • hyperbolicArea) le_rfl hK hKc
  exact ((iSup_le fun n ↦ h n K).trans_lt h1).ne

/-! ### Bounds of the density of vague limits -/

/-- An upper bound for the hyperbolic density passes to vague limits which are carried by the
disc and finite on its compact subsets. -/
theorem le_smul_hyperbolicArea_of_vagueDisc {ν : ℕ → Measure ℂ} {ν' : Measure ℂ}
    (h : ∀ n, ν n ≤ b • hyperbolicArea) (hlim : VagueDisc ν ν') (h0 : ν' (ball 0 1)ᶜ = 0)
    (hfin : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ν' K < ∞) : ν' ≤ b • hyperbolicArea := by
  set A : Measure ℂ := b • hyperbolicArea
  have hAfin : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → A K < ∞ := fun K hK hKc ↦
    measure_lt_top_of_le_smul_hyperbolicArea le_rfl hK hKc
  -- open sets with compact closure in the disc
  have hopen : ∀ r < (1 : ℝ), ∀ U : Set ℂ, IsOpen U → U ⊆ ball 0 r → ν' U ≤ A U := by
    intro r hr U hU hUr
    have hrD : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
    have : IsFiniteMeasure (ν'.restrict U) := isFiniteMeasure_restrict.2
      ((measure_mono (hUr.trans ball_subset_closedBall)).trans_lt
        (hfin _ hrD (isCompact_closedBall _ _))).ne
    rw [← Measure.restrict_apply_self ν' U, hU.measure_eq_iSup_isCompact (ν'.restrict U)]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦
      (Measure.restrict_apply_le U K).trans ?_
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_continuous_one_zero_of_isCompact hK
      hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hKU)
    have hsupp : tsupport χ ⊆ closedBall 0 r := by
      refine closure_minimal (fun x hx ↦ ball_subset_closedBall (hUr ?_)) isClosed_closedBall
      by_contra h'
      exact hx (h2 h')
    have hsD : tsupport χ ⊆ ball 0 1 := hsupp.trans hrD
    have hint : ∀ m : Measure ℂ, m (closedBall 0 r) < ∞ → Integrable χ m := fun m hm ↦
      χ.continuous.integrable_of_measure_tsupport_lt_top h3 ((measure_mono hsupp).trans_lt hm)
    have hAr := hAfin _ hrD (isCompact_closedBall (0 : ℂ) r)
    have hle : ∀ n, ∫ x, χ x ∂ν n ≤ (A U).toReal := by
      intro n
      have hAU : A U < ∞ := (measure_mono (hUr.trans ball_subset_closedBall)).trans_lt hAr
      refine (integral_mono_measure (h n) (.of_forall fun x ↦ (h4 x).1) (hint A hAr)).trans ?_
      have : ∫ x, χ x ∂A ≤ ∫ x, U.indicator 1 x ∂A := by
        refine integral_mono (hint A hAr)
          ((integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hAU.ne))
          fun x ↦ ?_
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx]
          exact (h4 x).2
        · rw [indicator_of_notMem hx, h2 hx]
          rfl
      exact this.trans_eq (integral_indicator_one hU.measurableSet)
    have h5 := le_of_tendsto' (hlim χ χ.continuous h3 hsD) hle
    have h6 : ν' K ≤ ENNReal.ofReal (∫ x, χ x ∂ν') := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (hint ν' (hfin _ hrD (isCompact_closedBall _ _))) (.of_forall fun x ↦ (h4 x).1)]
      rw [← setLIntegral_one]
      refine (setLIntegral_mono' hK.measurableSet fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [h1 hx]
      simp
    refine h6.trans ((ENNReal.ofReal_le_ofReal h5).trans ?_)
    exact ENNReal.ofReal_toReal_le
  -- all measurable subsets of a smaller disc
  have hball : ∀ r < (1 : ℝ), ν'.restrict (ball 0 r) ≤ A.restrict (ball 0 r) := by
    intro r hr
    have hrD : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
    have : IsFiniteMeasure (ν'.restrict (ball (0 : ℂ) r)) := isFiniteMeasure_restrict.2
      ((measure_mono ball_subset_closedBall).trans_lt
        (hfin _ hrD (isCompact_closedBall _ _))).ne
    have : IsFiniteMeasure (A.restrict (ball (0 : ℂ) r)) := isFiniteMeasure_restrict.2
      ((measure_mono ball_subset_closedBall).trans_lt
        (hAfin _ hrD (isCompact_closedBall _ _))).ne
    refine Measure.le_iff.2 fun E _ ↦ ?_
    rw [E.measure_eq_iInf_isOpen (A.restrict (ball 0 r))]
    refine le_iInf₂ fun U hEU ↦ le_iInf fun hU ↦ ?_
    refine (measure_mono hEU).trans ?_
    rw [Measure.restrict_apply hU.measurableSet, Measure.restrict_apply hU.measurableSet]
    exact hopen r hr _ (hU.inter isOpen_ball) inter_subset_right
  have hD : ν'.restrict (ball 0 1) ≤ A.restrict (ball 0 1) := by
    obtain ⟨r, hrm, hr1, hr⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
    have hU : ⋃ n, ball (0 : ℂ) (r n) = ball 0 1 := by
      refine subset_antisymm (iUnion_subset fun n ↦ ball_subset_ball (hr1 n).2.le) fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := (hr.eventually_const_lt (mem_ball_zero_iff.1 hx)).exists
      exact mem_iUnion.2 ⟨n, mem_ball_zero_iff.2 hn⟩
    refine Measure.le_iff.2 fun E hE ↦ ?_
    have hdir : Directed (· ⊆ ·) fun n ↦ E ∩ ball (0 : ℂ) (r n) :=
      Monotone.directed_le fun m n hmn ↦
        inter_subset_inter_right E (ball_subset_ball (hrm.monotone hmn))
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE, ← hU, inter_iUnion,
      hdir.measure_iUnion, hdir.measure_iUnion]
    refine iSup_mono fun n ↦ ?_
    have := hball (r n) (hr1 n).2 E
    rwa [Measure.restrict_apply hE, Measure.restrict_apply hE] at this
  have h1 : ν'.restrict (ball 0 1) = ν' := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h0)
  rw [h1] at hD
  exact hD.trans Measure.restrict_le_self

/-- A lower bound for the hyperbolic density, on discs which fill the unit disc, passes to vague
limits which are finite on the compact subsets of the disc. -/
theorem smul_hyperbolicArea_le_of_vagueDisc {ν : ℕ → Measure ℂ} {ν' : Measure ℂ}
    (h : ∀ s < (1 : ℝ), ∀ᶠ n in atTop,
      (b • hyperbolicArea).restrict (ball 0 s) ≤ (ν n).restrict (ball 0 s))
    (hν : ∀ n, ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ν n K < ∞) (hlim : VagueDisc ν ν')
    (hfin : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ν' K < ∞) : b • hyperbolicArea ≤ ν' := by
  set A : Measure ℂ := b • hyperbolicArea
  have hAfin : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → A K < ∞ := fun K hK hKc ↦
    measure_lt_top_of_le_smul_hyperbolicArea le_rfl hK hKc
  have hcpt : ∀ s < (1 : ℝ), ∀ K ⊆ ball (0 : ℂ) s, IsCompact K → A K ≤ ν' K := by
    intro s hs K hKs hK
    have hsD : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs
    have : IsFiniteMeasure (ν'.restrict (ball (0 : ℂ) s)) := isFiniteMeasure_restrict.2
      ((measure_mono ball_subset_closedBall).trans_lt
        (hfin _ hsD (isCompact_closedBall _ _))).ne
    have h1 : ν'.restrict (ball 0 s) K = ν' K := by
      rw [Measure.restrict_apply hK.measurableSet, inter_eq_self_of_subset_left hKs]
    rw [← h1, K.measure_eq_iInf_isOpen (ν'.restrict (ball 0 s))]
    refine le_iInf₂ fun W hKW ↦ le_iInf fun hW ↦ ?_
    rw [Measure.restrict_apply hW.measurableSet]
    set U := W ∩ ball (0 : ℂ) s
    have hU : IsOpen U := hW.inter isOpen_ball
    obtain ⟨χ, c1, c0, ccs, c01⟩ := exists_continuous_one_zero_of_isCompact hK
      hU.isClosed_compl (disjoint_compl_right_iff_subset.2 (subset_inter hKW hKs))
    have hsupp : tsupport χ ⊆ closedBall 0 s := by
      refine closure_minimal (fun x hx ↦ ball_subset_closedBall ?_) isClosed_closedBall
      by_contra h'
      exact hx (c0 fun h'' ↦ h' h''.2)
    have hint : ∀ m : Measure ℂ, m (closedBall 0 s) < ∞ → Integrable χ m := fun m hm ↦
      χ.continuous.integrable_of_measure_tsupport_lt_top ccs ((measure_mono hsupp).trans_lt hm)
    have hAs := hAfin _ hsD (isCompact_closedBall (0 : ℂ) s)
    have h2 : A K ≤ ENNReal.ofReal (∫ x, χ x ∂A) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint A hAs) (.of_forall fun x ↦ (c01 x).1),
        ← setLIntegral_one]
      refine (setLIntegral_mono' hK.measurableSet fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [c1 hx]
      simp
    have h3 : ∫ x, χ x ∂A ≤ ∫ x, χ x ∂ν' := by
      refine ge_of_tendsto (hlim χ χ.continuous ccs (hsupp.trans hsD)) ?_
      filter_upwards [h s hs] with n hn
      have hχ0 : ∀ x ∉ ball (0 : ℂ) s, χ x = 0 := fun x hx ↦ c0 fun h' ↦ hx h'.2
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hχ0 (μ := A),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hχ0 (μ := ν n)]
      exact integral_mono_measure hn (.of_forall fun x ↦ (c01 x).1)
        (hint (ν n) (hν n _ hsD (isCompact_closedBall _ _))).restrict
    have h4 : ENNReal.ofReal (∫ x, χ x ∂ν') ≤ ν' U := by
      have hUfin : ν' U < ∞ := (measure_mono (inter_subset_right.trans
        ball_subset_closedBall)).trans_lt (hfin _ hsD (isCompact_closedBall _ _))
      refine ENNReal.ofReal_le_of_le_toReal ?_
      refine le_trans (integral_mono (hint ν' (hfin _ hsD (isCompact_closedBall _ _)))
        ((integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hUfin.ne))
        fun x ↦ ?_) (integral_indicator_one hU.measurableSet).le
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact (c01 x).2
      · rw [indicator_of_notMem hx, c0 hx]
        rfl
    exact h2.trans ((ENNReal.ofReal_le_ofReal h3).trans h4)
  -- all measurable subsets of a smaller disc
  have hball : ∀ s < (1 : ℝ), ∀ E : Set ℂ, MeasurableSet E → E ⊆ ball 0 s → A E ≤ ν' E := by
    intro s hs E hE hEs
    have hsD : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs
    have hEfin : A E ≠ ∞ := ((measure_mono (hEs.trans ball_subset_closedBall)).trans_lt
      (hAfin _ hsD (isCompact_closedBall _ _))).ne
    have : IsFiniteMeasure (A.restrict (closedBall (0 : ℂ) s)) := isFiniteMeasure_restrict.2
      (hAfin _ hsD (isCompact_closedBall _ _)).ne
    have h1 : ∀ F ⊆ E, A.restrict (closedBall 0 s) F = A F := fun F hF ↦
      Measure.restrict_eq_self _ (hF.trans (hEs.trans ball_subset_closedBall))
    rw [← h1 E subset_rfl, hE.measure_eq_iSup_isCompact_of_ne_top (by rwa [h1 E subset_rfl])]
    refine iSup₂_le fun K hKE ↦ iSup_le fun hK ↦ ?_
    rw [h1 K hKE]
    exact (hcpt s hs K (hKE.trans hEs) hK).trans (measure_mono hKE)
  refine Measure.le_iff.2 fun E hE ↦ ?_
  obtain ⟨r, hrm, hr1, hr⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hU : ⋃ n, ball (0 : ℂ) (r n) = ball 0 1 := by
    refine subset_antisymm (iUnion_subset fun n ↦ ball_subset_ball (hr1 n).2.le) fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := (hr.eventually_const_lt (mem_ball_zero_iff.1 hx)).exists
    exact mem_iUnion.2 ⟨n, mem_ball_zero_iff.2 hn⟩
  have hdir : Directed (· ⊆ ·) fun n ↦ E ∩ ball (0 : ℂ) (r n) :=
    Monotone.directed_le fun m n hmn ↦
      inter_subset_inter_right E (ball_subset_ball (hrm.monotone hmn))
  have hAE : A E = A (E ∩ ball 0 1) :=
    (measure_inter_conull (measure_compl_ball_of_le le_rfl)).symm
  rw [hAE, ← hU, inter_iUnion, hdir.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  exact (hball (r n) (hr1 n).2 _ (hE.inter measurableSet_ball) inter_subset_right).trans
    (measure_mono inter_subset_left)

end FRS
