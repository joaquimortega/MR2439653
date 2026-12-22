/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Zoom.Disc

/-!
# Zooms: restrictions, subsequences and existence (blueprint M12, C3 (a), (b))
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

open Zoom

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- The restriction of a chart to the points that it sends into the disc of radius `ρ`. -/
noncomputable def zoomRestr (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) : OpenPartialHomeomorph X ℂ :=
  e.trans (OpenPartialHomeomorph.ofSet (ball 0 ρ) isOpen_ball)

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The restricted chart has the same values. -/
@[simp] theorem zoomRestr_apply (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) (x : X) :
    zoomRestr e ρ x = e x := rfl

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The restricted chart has the same inverse. -/
@[simp] theorem zoomRestr_symm_apply (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) (w : ℂ) :
    (zoomRestr e ρ).symm w = e.symm w := rfl

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The source of the restricted chart. -/
theorem zoomRestr_source (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) :
    (zoomRestr e ρ).source = e.source ∩ e ⁻¹' ball 0 ρ := rfl

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The target of the restriction of a chart onto a disc to a smaller disc. -/
theorem zoomRestr_target {e : OpenPartialHomeomorph X ℂ} {r ρ : ℝ} (h : e.target = ball 0 r)
    (hρ : ρ ≤ r) : (zoomRestr e ρ).target = ball 0 ρ := by
  simp [zoomRestr, h, ball_subset_ball hρ]

/-! ### Subsequences -/

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- A subsequence of an escaping sequence escapes. -/
theorem Escapes.comp {V : Set X} {z : ℕ → X} (hz : Escapes V z) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) : Escapes V (z ∘ ψ) := by
  exact ⟨fun n ↦ hz.1 (ψ n), fun K h1 h2 ↦ hψ.eventually (hz.2 K h1 h2)⟩

omit [MeasurableSpace X] in
/-- A subsequence of a zoom is a zoom. -/
theorem IsZoom.comp {V : Set X} {z : ℕ → X} {r : ℕ → ℝ} {e : ℕ → OpenPartialHomeomorph X ℂ}
    (he : IsZoom V z r e) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    IsZoom V (z ∘ ψ) (r ∘ ψ) (e ∘ ψ) := by
  exact ⟨fun n ↦ he.mem_Ioc (ψ n), he.tendsto_radius.comp hψ, fun n ↦ he.mem_maximalAtlas (ψ n),
    fun n ↦ he.source_subset (ψ n), fun n ↦ he.target_eq (ψ n), fun n ↦ he.mem_source (ψ n),
    fun n ↦ he.apply_eq (ψ n), fun R ↦ hψ.eventually (he.hypDisc_subset R)⟩

/-- A subsequence of a vaguely convergent sequence has the same limit. -/
theorem VagueDisc.comp {ν : ℕ → Measure ℂ} {ν' : Measure ℂ} (h : VagueDisc ν ν') {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) : VagueDisc (fun n ↦ ν (ψ n)) ν' := by
  exact fun χ h1 h2 h3 ↦ (h χ h1 h2 h3).comp hψ

/-! ### Shrinking: the limits do not change -/

/-- Restricting the measures to discs of radius `→ 1` does not change vague limits. -/
theorem vagueDisc_restrict_ball_iff {ν : ℕ → Measure ℂ} {ν' : Measure ℂ} {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 1)) :
    VagueDisc (fun n ↦ (ν n).restrict (ball 0 (ρ n))) ν' ↔ VagueDisc ν ν' := by
  refine forall_congr' fun χ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun hχD ↦ tendsto_congr' ?_
  obtain ⟨s, hs, hsub⟩ : ∃ s < (1 : ℝ), tsupport χ ⊆ ball 0 s :=
    exists_lt_subset_ball (isClosed_tsupport χ) hχD
  filter_upwards [hρ.eventually (eventually_ge_nhds hs)] with n hn
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
  exact image_eq_zero_of_notMem_tsupport fun h ↦ hw (ball_subset_ball hn (hsub h))

omit [ChartedSpace ℂ X] in
/-- The measure transported by a restricted chart. -/
theorem map_zoomRestr [BorelSpace X] (μ : Measure X) (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) :
    (μ.restrict (zoomRestr e ρ).source).map (zoomRestr e ρ)
      = ((μ.restrict e.source).map e).restrict (ball 0 ρ) := by
  have hm : AEMeasurable e (μ.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  rw [Measure.restrict_map_of_aemeasurable hm measurableSet_ball,
    Measure.restrict_restrict' e.open_source.measurableSet, zoomRestr_source, inter_comm]
  rfl

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The points seen by a restricted chart. -/
theorem image_zoomRestr (Λ : Set X) (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) :
    zoomRestr e ρ '' (Λ ∩ (zoomRestr e ρ).source) = e '' (Λ ∩ e.source) ∩ ball 0 ρ := by
  rw [zoomRestr_source]
  ext w
  constructor
  · rintro ⟨x, ⟨hx, hxs, hxw⟩, rfl⟩
    exact ⟨⟨x, ⟨hx, hxs⟩, rfl⟩, hxw⟩
  · rintro ⟨⟨x, ⟨hx, hxs⟩, rfl⟩, hw⟩
    exact ⟨x, ⟨hx, hxs, hw⟩, rfl⟩

omit [MeasurableSpace X] [ChartedSpace ℂ X] in
/-- The counting measure of the points seen by a restricted chart. -/
theorem count_zoomRestr (Λ : Set X) (e : OpenPartialHomeomorph X ℂ) (ρ : ℝ) :
    Measure.count.restrict (zoomRestr e ρ '' (Λ ∩ (zoomRestr e ρ).source))
      = (Measure.count.restrict (e '' (Λ ∩ e.source))).restrict (ball 0 ρ) := by
  rw [image_zoomRestr, Measure.restrict_restrict measurableSet_ball, inter_comm]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {S : FiniteSurface X} {φ : X → ℝ} {μ : Measure X}
  {Λ : Set X} {z : ℕ → X} {r : ℕ → ℝ} {e : ℕ → OpenPartialHomeomorph X ℂ}

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- An escaping sequence of one funnel is eventually in every smaller funnel of this end. -/
theorem FiniteSurface.eventually_mem_funnel_of_mem {i : Fin S.numEnds} {t : ℝ}
    (hz : ∀ n, z n ∈ S.funnel i t) (hesc : Escapes S.carrier z) (ht : S.inner i < t) {s : ℝ}
    (hs : s < 1) : ∀ᶠ n in atTop, z n ∈ S.funnel i s := by
  have hK : IsCompact (S.band i t (max s t)) ∨ 1 ≤ max s t := by
    by_cases h : max s t < 1
    · exact .inl (S.isCompact_band ht (h.trans (S.one_lt_inv_inner i)))
    · exact .inr (not_lt.1 h)
  rcases hK with hK | hK
  swap
  · have ht1 : t < 1 := (hz 0).2.1.trans (hz 0).2.2
    exact absurd hK (not_le.2 (max_lt hs ht1))
  have ht1 : t < 1 := (hz 0).2.1.trans (hz 0).2.2
  filter_upwards [hesc.2 _ ((S.band_subset (max_lt hs ht1)).trans inter_subset_left) hK]
    with n hn
  refine ⟨(hz n).1, ?_, (hz n).2.2⟩
  by_contra h
  exact hn ⟨(hz n).1, (hz n).2.1.le, (not_lt.1 h).trans (le_max_left _ _)⟩

omit [MeasurableSpace X] [T2Space X] in
/-- The chart of a funnel centred at a point with coordinate `a`: the disc involution of `a`
after the annular coordinate. -/
private theorem exists_funnel_chart {i : Fin S.numEnds} {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1)
    {a : ℂ} (hat : t < ‖a‖) (ha : ‖a‖ < 1) :
    ∃ e : OpenPartialHomeomorph X ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X ∧
      e.source ⊆ S.funnel i t ∧
      (∀ x ∈ (S.collar i).source, ‖S.collar i x‖ < 1 →
        discInvolution a (S.collar i x) ∈ ball (0 : ℂ) ((‖a‖ - t) / (1 - t * ‖a‖)) →
        x ∈ e.source) ∧
      (∀ x, e x = discInvolution a (S.collar i x)) ∧
      e.target = ball 0 ((‖a‖ - t) / (1 - t * ‖a‖)) := by
  set ρ := (‖a‖ - t) / (1 - t * ‖a‖) with hρ
  have ht0 : 0 < t := (S.inner_pos i).trans ht.1
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by nlinarith [ht.2, norm_nonneg a])]
    nlinarith [ht.2, norm_nonneg a]
  let B : OpenPartialHomeomorph ℂ ℂ :=
    { toFun := discInvolution a
      invFun := discInvolution a
      source := ball 0 1
      target := ball 0 1
      map_source' := fun w hw ↦ mapsTo_discInvolution ha hw
      map_target' := fun w hw ↦ mapsTo_discInvolution ha hw
      left_inv' := fun w hw ↦ discInvolution_discInvolution ha (mem_ball_zero_iff.1 hw).le
      right_inv' := fun w hw ↦ discInvolution_discInvolution ha (mem_ball_zero_iff.1 hw).le
      open_source := isOpen_ball
      open_target := isOpen_ball
      continuousOn_toFun := (differentiableOn_discInvolution ha).continuousOn
      continuousOn_invFun := (differentiableOn_discInvolution ha).continuousOn }
  set e := zoomRestr ((S.collar i).trans B) ρ
  have hann : ∀ w ∈ ball (0 : ℂ) ρ, t < ‖discInvolution a w‖ ∧ ‖discInvolution a w‖ < 1 :=
    fun w hw ↦ lt_norm_discInvolution ht.2 hat ha ht0.le (mem_ball_zero_iff.1 hw)
  have htar : e.target = ball 0 ρ := by
    refine Subset.antisymm (fun w hw ↦ hw.1) fun w hw ↦ ⟨hw, ?_, ?_⟩
    · exact ball_subset_ball hρ1 hw
    · exact S.mem_collar_target (ht.1.trans (hann w hw).1) (hann w hw).2
  have hsrc : e.source ⊆ S.funnel i t := by
    rintro x ⟨⟨hx, hx1⟩, hxρ⟩
    have h := hann _ hxρ
    have h1 : ‖S.collar i x‖ ≤ 1 := (mem_ball_zero_iff.1 hx1).le
    change t < ‖discInvolution a (discInvolution a (S.collar i x))‖ ∧
      ‖discInvolution a (discInvolution a (S.collar i x))‖ < 1 at h
    rw [discInvolution_discInvolution ha h1] at h
    exact ⟨hx, h⟩
  refine ⟨e, ?_, hsrc, fun x hx hx1 hxρ ↦ ⟨⟨hx, mem_ball_zero_iff.2 hx1⟩, hxρ⟩, fun _ ↦ rfl,
    htar⟩
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · have h1 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 (discInvolution a) (ball 0 1) :=
      contMDiffOn_iff_contDiffOn.2
        (((differentiableOn_discInvolution ha).contDiffOn isOpen_ball).restrict_scalars ℂ)
    exact h1.comp ((contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mono
      fun x hx ↦ hx.1.1) fun x hx ↦ hx.1.2
  · have h1 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 (discInvolution a) (ball 0 1) :=
      contMDiffOn_iff_contDiffOn.2
        ((differentiableOn_discInvolution ha).contDiffOn isOpen_ball)
    refine (contMDiffOn_symm_of_mem_maximalAtlas (S.collar_mem i)).comp
      (h1.mono (htar.subset.trans (ball_subset_ball hρ1))) fun w hw ↦ ?_
    rw [htar] at hw
    exact S.mem_collar_target (ht.1.trans (hann w hw).1) (hann w hw).2

/-! ### C3 (b): escaping sequences go to the ends -/

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- An escaping sequence is eventually in the union of the funnels. -/
theorem FiniteSurface.eventually_mem_funnel (hc : IsCompact (closure S.carrier))
    (hz : Escapes S.carrier z) {t : Fin S.numEnds → ℝ}
    (ht : ∀ i, t i < 1) : ∀ᶠ n in atTop, ∃ i, z n ∈ S.funnel i (t i) := by
  obtain ⟨m, hm, -, htm⟩ : ∃ m < (1 : ℝ), (0 : ℝ) < m ∧ ∀ i, t i < m :=
    exists_lt_one_forall_lt ht one_pos
  filter_upwards [hz.2 (S.core m) sdiff_subset (S.isCompact_core hc hm)] with n hn
  have h : z n ∈ ⋃ i, S.funnel i m := by_contra fun h ↦ hn ⟨hz.1 n, h⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact ⟨i, S.funnel_anti (htm i).le hi⟩

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- An escaping sequence has a subsequence in one funnel. -/
theorem FiniteSurface.exists_subseq_mem_funnel (hc : IsCompact (closure S.carrier))
    (hz : Escapes S.carrier z)
    {t : Fin S.numEnds → ℝ} (ht : ∀ i, t i < 1) :
    ∃ i, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, z (ψ n) ∈ S.funnel i (t i) := by
  have h : ∃ i, ∃ᶠ n in atTop, z n ∈ S.funnel i (t i) := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    obtain ⟨n, hn, i, hi⟩ :=
      ((eventually_all.2 h).and (S.eventually_mem_funnel hc hz ht)).exists
    exact hn i hi
  obtain ⟨i, hi⟩ := h
  exact ⟨i, extraction_of_frequently_atTop hi⟩

/-! ### C3 (a): existence of zooms -/

omit [MeasurableSpace X] in
/-- **Existence of zooms** at an escaping sequence of one funnel, with sources in the funnel. -/
theorem exists_isZoom (hH : HasFunction (closure S.carrier)) (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) (hz : ∀ n, z n ∈ S.funnel i t)
    (hesc : Escapes S.carrier z) :
    ∃ (r : ℕ → ℝ) (e : ℕ → OpenPartialHomeomorph X ℂ),
      IsZoom S.carrier z r e ∧ ∀ n, (e n).source ⊆ S.funnel i t := by
  set a : ℕ → ℂ := fun n ↦ S.collar i (z n)
  have ht0 : 0 < t := (S.inner_pos i).trans ht.1
  have hat : ∀ n, t < ‖a n‖ := fun n ↦ (hz n).2.1
  have ha1 : ∀ n, ‖a n‖ < 1 := fun n ↦ (hz n).2.2
  have hlim : Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun s hs ↦ ?_, fun s hs ↦ .of_forall fun n ↦ (ha1 n).trans hs⟩
    filter_upwards [S.eventually_mem_funnel_of_mem hz hesc ht.1 (s := max s t)
      (max_lt hs ht.2)] with n hn
    exact (le_max_left _ _).trans_lt hn.2.1
  set r : ℕ → ℝ := fun n ↦ (‖a n‖ - t) / (1 - t * ‖a n‖) with hr
  have hden : ∀ n, 0 < 1 - t * ‖a n‖ := fun n ↦ by
    nlinarith [ha1 n, ht.2, norm_nonneg (a n)]
  have hr0 : ∀ n, 0 < r n := fun n ↦ div_pos (sub_pos.2 (hat n)) (hden n)
  have hr1 : ∀ n, r n ≤ 1 := fun n ↦ by
    rw [hr, div_le_one (hden n)]
    nlinarith [ha1 n, ht.2, norm_nonneg (a n)]
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto r atTop (𝓝 ((1 - t) / (1 - t * 1))) :=
      (hlim.sub_const t).div ((hlim.const_mul t).const_sub 1) (by linarith [ht.2])
    rwa [mul_one, div_self (by linarith [ht.2])] at h1
  choose e he using fun n ↦
    exists_funnel_chart (S := S) (i := i) ht (hat n) (ha1 n)
  have hsrc : ∀ n, (e n).source ⊆ S.funnel i t := fun n ↦ (he n).2.1
  have hmem : ∀ n, z n ∈ (e n).source ∧ e n (z n) = 0 := fun n ↦ by
    have h0 : e n (z n) = 0 := by
      rw [(he n).2.2.2.1]
      exact discInvolution_self _
    refine ⟨(he n).2.2.1 (z n) (hz n).1 (ha1 n) ?_, h0⟩
    change discInvolution (a n) (a n) ∈ ball (0 : ℂ) (r n)
    rw [discInvolution_self]
    exact mem_ball_self (hr0 n)
  refine ⟨r, e, ⟨fun n ↦ ⟨hr0 n, hr1 n⟩, hrlim, fun n ↦ (he n).1,
    fun n ↦ (hsrc n).trans (S.funnel_subset_carrier t), fun n ↦ (he n).2.2.2.2,
    fun n ↦ (hmem n).1, fun n ↦ (hmem n).2, fun R ↦ ?_⟩, hsrc⟩
  have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
  obtain ⟨t₁, ht₁, h⟩ := S.hypDisc_collar hH i (ε := 1) hR one_pos ht.2
  have htanh : Real.tanh (max R 1) < 1 := Real.tanh_lt_one _
  filter_upwards [S.eventually_mem_funnel_of_mem hz hesc ht.1 ht₁.2,
    hrlim.eventually (eventually_gt_nhds htanh)] with n hn hrn w hw
  obtain ⟨hsub, -, himg, -⟩ := h (z n) hn (max R 1) ⟨hR, le_rfl⟩
  have hw' : w ∈ hypDisc S.carrier (z n) (max R 1) :=
    ⟨hw.1, hw.2.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  have hwf := hsub hw'
  obtain ⟨hw1, hw2⟩ := himg ⟨w, hw', rfl⟩
  refine (he n).2.2.1 w hwf.1 hw1 ?_
  rw [mem_ball_zero_iff]
  refine lt_trans ?_ hrn
  exact norm_discInvolution_lt_tanh (ha1 n) hw1 (by linarith)

end FRS
