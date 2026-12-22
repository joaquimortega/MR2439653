/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Zoom

/-!
# Weak limits of the surface and of its ends: Lemma 14 (blueprint M12, E)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

omit [ChartedSpace ℂ X] [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- If every compact disc of the charts is eventually sent into `F`, then there are radii `→ 1`
whose whole discs are sent into `F`. -/
private theorem exists_radius {e : ℕ → OpenPartialHomeomorph X ℂ} {r : ℕ → ℝ} {F : Set X}
    (hr : ∀ n, r n ∈ Ioc (0 : ℝ) 1) (hr1 : Tendsto r atTop (𝓝 1))
    (hF : ∀ ρ < (1 : ℝ), ∀ᶠ n in atTop, (e n).symm '' ball 0 ρ ⊆ F) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 1) ∧ (∀ n, ρ n ≤ r n) ∧
      (∀ n, (e n).symm '' ball 0 (ρ n) ⊆ F) ∧ ∀ᶠ n in atTop, 0 < ρ n := by
  set A : ℕ → Set ℝ := fun n ↦ {ρ | ρ ≤ r n ∧ (e n).symm '' ball 0 ρ ⊆ F}
  have hne : ∀ n, (A n).Nonempty := fun n ↦ ⟨0, (hr n).1.le, by simp⟩
  have hbd : ∀ n, BddAbove (A n) := fun n ↦ ⟨r n, fun _ h ↦ h.1⟩
  have hle : ∀ n, sSup (A n) ≤ r n := fun n ↦ csSup_le (hne n) fun _ h ↦ h.1
  have hlim : Tendsto (fun n ↦ sSup (A n)) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ .of_forall fun n ↦
      ((hle n).trans (hr n).2).trans_lt ha⟩
    obtain ⟨b, hab, hb⟩ := exists_between ha
    filter_upwards [hF b hb, hr1.eventually (eventually_ge_nhds hb)] with n hn hbr
    exact hab.trans_le (le_csSup (hbd n) ⟨hbr, hn⟩)
  refine ⟨_, hlim, hle, fun n ↦ ?_, hlim.eventually (eventually_gt_nhds one_pos)⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨ρ, hρ, hwρ⟩ := exists_lt_of_lt_csSup (hne n) (mem_ball_zero_iff.1 hw)
  exact hρ.2 ⟨w, mem_ball_zero_iff.2 hwρ, rfl⟩

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The zoom of a weak limit can be shrunk so that its sources lie in a given set `F` which
eventually contains every compact disc of the zoom. -/
private theorem exists_zoom_subset (hc : IsCompact (closure S.carrier))
    (hH : HasFunction (closure S.carrier)) {z : ℕ → X} {r : ℕ → ℝ}
    {e : ℕ → OpenPartialHomeomorph X ℂ} (hz : Escapes S.carrier z) (he : IsZoom S.carrier z r e)
    {F : Set X} (hF : ∀ ρ < (1 : ℝ), ∀ᶠ n in atTop, (e n).symm '' ball 0 ρ ⊆ F)
    {ν : Measure ℂ} {Λ₀ : Set ℂ}
    (hν : VagueDisc (fun n ↦ (μ.restrict (e n).source).map (e n)) ν)
    (hΛ : VagueDisc (fun n ↦ Measure.count.restrict (e n '' (Λ ∩ (e n).source)))
      (Measure.count.restrict Λ₀)) :
    ∃ (z' : ℕ → X) (r' : ℕ → ℝ) (e' : ℕ → OpenPartialHomeomorph X ℂ),
      Escapes S.carrier z' ∧ IsZoom S.carrier z' r' e' ∧ (∀ n, (e' n).source ⊆ F) ∧
      VagueDisc (fun n ↦ (μ.restrict (e' n).source).map (e' n)) ν ∧
      VagueDisc (fun n ↦ Measure.count.restrict (e' n '' (Λ ∩ (e' n).source)))
        (Measure.count.restrict Λ₀) := by
  obtain ⟨ρ, hρ1, hρr, hρF, hρ0⟩ := exists_radius he.mem_Ioc he.tendsto_radius hF
  obtain ⟨N, hN⟩ := eventually_atTop.1 hρ0
  have hψ : Tendsto (fun n ↦ n + N) atTop atTop := tendsto_add_atTop_nat N
  have hρ' : Tendsto (fun n ↦ ρ (n + N)) atTop (𝓝 1) := hρ1.comp hψ
  refine ⟨fun n ↦ z (n + N), fun n ↦ ρ (n + N), fun n ↦ zoomRestr (e (n + N)) (ρ (n + N)),
    hz.comp hψ, (he.comp hψ).restrict hc hH (hz.comp hψ)
      (fun n ↦ ⟨hN _ (Nat.le_add_left N n), hρr _⟩) hρ', fun n x hx ↦ ?_, ?_, ?_⟩
  · rw [← (e (n + N)).left_inv hx.1]
    exact hρF _ ⟨_, hx.2, rfl⟩
  · simp only [map_zoomRestr]
    exact (vagueDisc_restrict_ball_iff hρ').2 (hν.comp hψ)
  · simp only [count_zoomRestr]
    exact (vagueDisc_restrict_ball_iff hρ').2 (hΛ.comp hψ)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A chart `c` of the surface near an end and the chart `d` of the disc which is `c` read in the
annular coordinate see the same measure and the same points. -/
private theorem transfer_chart {i : Fin S.numEnds} {t s u : ℝ} {μ' : Measure ℂ}
    (hμ : μ'.restrict {ζ | s < ‖ζ‖} = (μ.restrict (S.funnel i s)).map (S.collar i))
    (hsu : s ≤ u) (htu : t ≤ u) {c : OpenPartialHomeomorph X ℂ}
    {d : OpenPartialHomeomorph ℂ ℂ} (hc : c.source ⊆ S.funnel i u)
    (hd : d.source = S.collar i '' c.source) (happ : ∀ x ∈ c.source, d (S.collar i x) = c x) :
    (μ'.restrict d.source).map d = (μ.restrict c.source).map c ∧
      d '' (S.collar i '' (Λ ∩ S.funnel i t) ∩ d.source) = c '' (Λ ∩ c.source) := by
  have hcs : c.source ⊆ S.funnel i s := hc.trans (S.funnel_anti hsu)
  have hsrc : ∀ x ∈ S.funnel i s, S.collar i x ∈ d.source → x ∈ c.source := by
    intro x hx h
    rw [hd] at h
    obtain ⟨y, hy, hxy⟩ := h
    rwa [← (S.collar i).injOn (hcs hy).1 hx.1 hxy]
  have hdsub : d.source ⊆ {ζ | s < ‖ζ‖} := by
    rw [hd]
    rintro _ ⟨x, hx, rfl⟩
    exact (hcs hx).2.1
  have hcoll : AEMeasurable (S.collar i) (μ.restrict (S.funnel i s)) :=
    ((S.collar i).continuousOn.mono
      (show S.funnel i s ⊆ (S.collar i).source from fun _ hx ↦ hx.1)).aemeasurable
      (S.isOpen_funnel s).measurableSet
  have h1 : μ'.restrict d.source = (μ.restrict c.source).map (S.collar i) := by
    rw [← Measure.restrict_restrict_of_subset hdsub, hμ,
      Measure.restrict_map_of_aemeasurable hcoll d.open_source.measurableSet,
      Measure.restrict_restrict' (S.isOpen_funnel s).measurableSet]
    congr 2
    refine Subset.antisymm (fun x hx ↦ hsrc x hx.2 hx.1) fun x hx ↦ ⟨?_, hcs hx⟩
    change S.collar i x ∈ d.source
    rw [hd]
    exact ⟨x, hx, rfl⟩
  constructor
  · have hdm : AEMeasurable d ((μ.restrict c.source).map (S.collar i)) := by
      rw [← h1]
      exact d.continuousOn.aemeasurable d.open_source.measurableSet
    have hcm : AEMeasurable (S.collar i) (μ.restrict c.source) :=
      ((S.collar i).continuousOn.mono
        (show c.source ⊆ (S.collar i).source from fun _ hx ↦ (hc hx).1)).aemeasurable
        c.open_source.measurableSet
    rw [h1, AEMeasurable.map_map_of_aemeasurable hdm hcm]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
    exact happ x hx
  · ext w
    constructor
    · rintro ⟨_, ⟨⟨x, ⟨hxΛ, hxf⟩, rfl⟩, hxd⟩, rfl⟩
      rw [hd] at hxd
      obtain ⟨y, hy, hxy⟩ := hxd
      obtain rfl := (S.collar i).injOn (hc hy).1 hxf.1 hxy
      exact ⟨y, ⟨hxΛ, hy⟩, (happ y hy).symm⟩
    · rintro ⟨x, ⟨hxΛ, hx⟩, rfl⟩
      refine ⟨S.collar i x, ⟨⟨x, ⟨hxΛ, S.funnel_anti htu (hc hx)⟩, rfl⟩, ?_⟩, happ x hx⟩
      rw [hd]
      exact ⟨x, hx, rfl⟩

omit [BorelSpace X] [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The chart of the disc obtained from a chart of the surface near an end. -/
private theorem isZoom_disc (hH : HasFunction (closure S.carrier)) {i : Fin S.numEnds} {u : ℝ}
    (hu : u ∈ Ioo (S.inner i) 1) {z : ℕ → X} {r : ℕ → ℝ}
    {e : ℕ → OpenPartialHomeomorph X ℂ} (hz : Escapes S.carrier z) (he : IsZoom S.carrier z r e)
    (hsrc : ∀ n, (e n).source ⊆ S.funnel i u) :
    Escapes (ball 0 1) (fun n ↦ S.collar i (z n)) ∧
      IsZoom (ball (0 : ℂ) 1) (fun n ↦ S.collar i (z n)) r
        (fun n ↦ (S.collar i).symm.trans (e n)) ∧
      ∀ n, ((S.collar i).symm.trans (e n)).source = S.collar i '' (e n).source := by
  have hzf : ∀ n, z n ∈ S.funnel i u := fun n ↦ hsrc n (he.mem_source n)
  have hcs : ∀ n, (e n).source ⊆ (S.collar i).source := fun n x hx ↦ (hsrc n hx).1
  have hds : ∀ n, ((S.collar i).symm.trans (e n)).source = S.collar i '' (e n).source := fun n ↦ by
    rw [(S.collar i).image_eq_target_inter_inv_preimage (hcs n)]
    rfl
  have hfar := fun {v : ℝ} (hv : v < 1) ↦ S.eventually_mem_funnel_of_mem hzf hz hu.1 hv
  refine ⟨⟨fun n ↦ mem_ball_zero_iff.2 (hzf n).2.2, fun K hK hKc ↦ ?_⟩, ?_, hds⟩
  · obtain ⟨v, hv, hKv⟩ := exists_lt_subset_ball hKc.isClosed hK
    filter_upwards [hfar hv] with n hn h
    exact (mem_ball_zero_iff.1 (hKv h)).not_gt hn.2.1
  have htar : ∀ n, ((S.collar i).symm.trans (e n)).target = ball 0 (r n) := fun n ↦ by
    rw [← he.target_eq n]
    exact inter_eq_left.2 fun w hw ↦ hcs n ((e n).map_target hw)
  have happ : ∀ n, ∀ x ∈ (e n).source,
      (S.collar i).symm.trans (e n) (S.collar i x) = e n x := fun n x hx ↦ by
    change e n ((S.collar i).symm (S.collar i x)) = e n x
    rw [(S.collar i).left_inv (hcs n hx)]
  refine ⟨he.mem_Ioc, he.tendsto_radius, fun n ↦ ?_, fun n ↦ ?_, htar, fun n ↦ ?_, fun n ↦ ?_,
    fun R ↦ ?_⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas (he.mem_maximalAtlas n)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (S.collar_mem i)).mono fun w hw ↦ hw.1)
        fun w hw ↦ hw.2
    · exact (contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (he.mem_maximalAtlas n)).mono fun w hw ↦ hw.1)
        fun w hw ↦ hw.2
  · rw [hds]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_ball_zero_iff.2 (hsrc n hx).2.2
  · rw [hds]
    exact ⟨z n, he.mem_source n, rfl⟩
  · rw [happ n _ (he.mem_source n), he.apply_eq]
  · have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
    obtain ⟨t, ht, h⟩ := S.hypEDist_collar hH i (ε := 1) hR one_pos hu.2
    filter_upwards [hfar ht.2, he.hypDisc_subset (2 * max R 1)] with n hn hsub w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
    have h2 := hw.2
    rw [hypEDist_ball_zero_one (hzf n).2.2 hw1] at h2
    have h3 := (ENNReal.ofReal_lt_ofReal_iff'.1 h2).1
    obtain ⟨h4, h5⟩ := (h (z n) hn).2 w hw1 (h3.trans_le (le_max_left _ _))
    have h6 : S.inner i < ‖w‖ := (le_max_right _ _).trans_lt h4
    have hy : (S.collar i).symm w ∈ (e n).source := by
      refine hsub ⟨S.symm_mem_carrier h6 hw1, h5.trans_lt ?_⟩
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith [le_max_left R 1]
    rw [hds]
    exact ⟨_, hy, (S.collar i).right_inv (S.mem_collar_target h6 hw1)⟩

omit [BorelSpace X] [MeasurableSpace X] in
/-- The chart of the surface obtained from a chart of the disc near the circle. -/
private theorem isZoom_surface
    (hH : HasFunction (closure S.carrier)) {i : Fin S.numEnds} {u : ℝ}
    (hu : u ∈ Ioo (S.inner i) 1) {z : ℕ → ℂ} {r : ℕ → ℝ}
    {e : ℕ → OpenPartialHomeomorph ℂ ℂ} (hz : Escapes (ball 0 1) z)
    (he : IsZoom (ball (0 : ℂ) 1) z r e)
    (hsrc : ∀ n, (e n).source ⊆ {w | u < ‖w‖ ∧ ‖w‖ < 1}) :
    Escapes S.carrier (fun n ↦ (S.collar i).symm (z n)) ∧
      IsZoom S.carrier (fun n ↦ (S.collar i).symm (z n)) r (fun n ↦ (S.collar i).trans (e n)) ∧
      (∀ n, ((S.collar i).trans (e n)).source ⊆ S.funnel i u) ∧
      ∀ n, (e n).source = S.collar i '' ((S.collar i).trans (e n)).source := by
  have hzu : ∀ n, u < ‖z n‖ ∧ ‖z n‖ < 1 := fun n ↦ hsrc n (he.mem_source n)
  have hann : ∀ w : ℂ, u < ‖w‖ → ‖w‖ < 1 → w ∈ (S.collar i).target := fun w h1 h2 ↦
    S.mem_collar_target (hu.1.trans h1) h2
  have hst : ∀ n, (e n).source ⊆ (S.collar i).target := fun n w hw ↦
    hann w (hsrc n hw).1 (hsrc n hw).2
  have hcs : ∀ n, ((S.collar i).trans (e n)).source ⊆ S.funnel i u := fun n x hx ↦
    ⟨hx.1, hsrc n hx.2⟩
  have himg : ∀ n, (e n).source = S.collar i '' ((S.collar i).trans (e n)).source := fun n ↦ by
    refine Subset.antisymm (fun w hw ↦ ?_) ?_
    · have h1 := (S.collar i).right_inv (hst n hw)
      refine ⟨(S.collar i).symm w, ⟨(S.collar i).map_target (hst n hw), ?_⟩, h1⟩
      change S.collar i ((S.collar i).symm w) ∈ (e n).source
      rwa [h1]
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
  have hfun : ∀ n (t : ℝ), t < ‖z n‖ →
      (S.collar i).symm (z n) ∈ S.funnel i t := fun n t h1 ↦ by
    have h4 := hann _ (hzu n).1 (hzu n).2
    refine ⟨(S.collar i).map_target h4, ?_⟩
    rw [(S.collar i).right_inv h4]
    exact ⟨h1, (hzu n).2⟩
  have hfar : ∀ v < (1 : ℝ), ∀ᶠ n in atTop, v < ‖z n‖ := fun v hv ↦ by
    filter_upwards [hz.2 _ (closedBall_subset_ball hv) (isCompact_closedBall (0 : ℂ) v)] with n hn
    simpa using hn
  have htar : ∀ n, ((S.collar i).trans (e n)).target = ball 0 (r n) := fun n ↦ by
    rw [← he.target_eq n]
    exact inter_eq_left.2 fun w hw ↦ hst n ((e n).map_target hw)
  refine ⟨⟨fun n ↦ S.funnel_subset_carrier u (hfun n _ (hzu n).1), fun K hK hKc ↦ ?_⟩,
    ?_, hcs, himg⟩
  · obtain ⟨v', hv', hKv⟩ := S.exists_subset_core hKc hK hu.2
    filter_upwards [hfar v' hv'.2] with n hn h
    exact (hKv h).2 (mem_iUnion.2 ⟨i, hfun n _ hn⟩)
  have hzc : ∀ n, S.collar i ((S.collar i).symm (z n)) = z n := fun n ↦
    (S.collar i).right_inv (hann _ (hzu n).1 (hzu n).2)
  refine ⟨he.mem_Ioc, he.tendsto_radius, fun n ↦ ?_,
    fun n ↦ (hcs n).trans (S.funnel_subset_carrier u), htar, fun n ↦ ?_, fun n ↦ ?_, fun R ↦ ?_⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas (he.mem_maximalAtlas n)).comp
        ((contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mono fun w hw ↦ hw.1)
        fun w hw ↦ hw.2
    · exact (contMDiffOn_symm_of_mem_maximalAtlas (S.collar_mem i)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (he.mem_maximalAtlas n)).mono fun w hw ↦ hw.1)
        fun w hw ↦ hw.2
  · refine ⟨(S.collar i).map_target (hann _ (hzu n).1 (hzu n).2), ?_⟩
    change S.collar i ((S.collar i).symm (z n)) ∈ (e n).source
    rw [hzc]
    exact he.mem_source n
  · change e n (S.collar i ((S.collar i).symm (z n))) = 0
    rw [hzc, he.apply_eq]
  · have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
    obtain ⟨t, ht, h⟩ := S.hypDisc_collar hH i (ε := 1) hR one_pos hu.2
    filter_upwards [hfar t ht.2, he.hypDisc_subset (2 * max R 1)] with n hn hsub y hy
    obtain ⟨h1, -, h2, -⟩ := h _ (hfun n _ hn) (max R 1) ⟨hR, le_rfl⟩
    have hy' : y ∈ hypDisc S.carrier ((S.collar i).symm (z n)) (max R 1) :=
      ⟨hy.1, hy.2.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
    obtain ⟨h3, h4⟩ := h2 ⟨y, hy', rfl⟩
    rw [hzc] at h4
    refine ⟨(h1 hy').1, hsub ⟨mem_ball_zero_iff.2 h3, ?_⟩⟩
    change hypEDist (ball 0 1) (z n) (S.collar i y) < ENNReal.ofReal (2 * max R 1)
    rw [hypEDist_ball_zero_one (hzu n).2 h3, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith

/-- **Lemma 14**: the weak limits of `Λ` on `S` are those of its parts in the discs of the ends.
The separation of `Λ` is not needed. -/
theorem lemma14 (h : IsGoodPair S φ μ) (t : Fin S.numEnds → ℝ)
    (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ)
    (μ' : Fin S.numEnds → Measure ℂ) (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i))
    (φ₀ : ℂ → ℝ) (Λ₀ : Set ℂ) :
    IsWeakLimit S.carrier μ Λ φ₀ Λ₀ ↔
      ∃ i, IsWeakLimit (ball 0 1) (μ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) φ₀ Λ₀ := by
  have hc := h.isCompact_closure
  have hH := h.hasFunction
  choose s hs' hμ using fun i ↦ (h' i).measure_eq
  set u : Fin S.numEnds → ℝ := fun i ↦ max (s i) (t i)
  have hu : ∀ i, u i ∈ Ioo (S.inner i) 1 := fun i ↦
    ⟨(ht i).1.trans_le (le_max_right _ _), max_lt (hs' i).2 (ht i).2⟩
  constructor
  · rintro ⟨hΛ₀, hfin, z, r, e, ν, hz, he, hw, hν, hcount⟩
    obtain ⟨i, ψ, hψ, hzψ⟩ := S.exists_subseq_mem_funnel hc hz fun i ↦ (hu i).2
    have hψ' := hψ.tendsto_atTop
    have he' := he.comp hψ'
    have hz' := hz.comp hψ'
    have hF : ∀ ρ < (1 : ℝ), ∀ᶠ n in atTop, (e (ψ n)).symm '' ball 0 ρ ⊆ S.funnel i (u i) := by
      intro ρ hρ
      obtain ⟨R, hR⟩ := he'.exists_image_subset_hypDisc hρ
      have hR0 : 0 < max R 1 := lt_max_of_lt_right one_pos
      obtain ⟨t₁, ht₁, h₁⟩ := S.hypDisc_collar hH i (ε := 1) hR0 one_pos (hu i).2
      filter_upwards [hR, S.eventually_mem_funnel_of_mem hzψ hz' (hu i).1 ht₁.2] with n hn hn' x hx
      have hx' := (hn.2 hx)
      exact (h₁ _ hn' (max R 1) ⟨hR0, le_rfl⟩).1
        ⟨hx'.1, hx'.2.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
    obtain ⟨z', r', e', hz'', he'', hsrc, hν', hcount'⟩ :=
      exists_zoom_subset (μ := μ) (Λ := Λ) hc hH hz' he' hF (hν.comp hψ') (hcount.comp hψ')
    obtain ⟨hzD, heD, hds⟩ := isZoom_disc hH (hu i) hz'' he'' hsrc
    have key := fun n ↦ transfer_chart (Λ := Λ) (hμ i) (le_max_left _ _) (le_max_right _ (t i))
      (hsrc n) (hds n) fun x hx ↦ by
        change e' n ((S.collar i).symm (S.collar i x)) = e' n x
        rw [(S.collar i).left_inv (hsrc n hx).1]
    refine ⟨i, hΛ₀, hfin, _, _, _, ν, hzD, heD, hw, ?_, ?_⟩
    · exact (funext fun n ↦ (key n).1) ▸ hν'
    · simp only [fun n ↦ (key n).2]
      exact hcount'
  · rintro ⟨i, hΛ₀, hfin, z, r, e, ν, hz, he, hw, hν, hcount⟩
    have hρ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hcD : IsCompact (closure (unitDisc (1 / 2) hρ).carrier) := by
      change IsCompact (closure (ball (0 : ℂ) 1))
      rw [closure_ball _ one_ne_zero]
      exact isCompact_closedBall _ _
    have hHD : HasFunction (closure (unitDisc (1 / 2) hρ).carrier) := by
      change HasFunction (closure (ball (0 : ℂ) 1))
      rw [closure_ball _ one_ne_zero]
      exact hasFunction_closedBall
    have hF : ∀ ρ < (1 : ℝ), ∀ᶠ n in atTop,
        (e n).symm '' ball 0 ρ ⊆ {w | u i < ‖w‖ ∧ ‖w‖ < 1} := by
      intro ρ hρ1
      obtain ⟨R, hR⟩ := he.exists_image_subset_hypDisc hρ1
      have hR0 : 0 < max R 1 := lt_max_of_lt_right one_pos
      obtain ⟨t₁, ht₁, h₁⟩ := S.hypEDist_collar hH i (ε := 1) hR0 one_pos (hu i).2
      filter_upwards [hR, hz.2 _ (closedBall_subset_ball ht₁.2) (isCompact_closedBall (0 : ℂ) t₁)]
        with n hn hn' w hw'
      have hzn : ‖z n‖ < 1 := mem_ball_zero_iff.1 (hz.1 n)
      have htz : t₁ < ‖z n‖ := by simpa using hn'
      have htar := S.mem_collar_target (ht₁.1.trans htz) hzn
      have hzc := (S.collar i).right_inv htar
      have hx : (S.collar i).symm (z n) ∈ S.funnel i t₁ := by
        refine ⟨(S.collar i).map_target htar, ?_⟩
        rw [hzc]
        exact ⟨htz, hzn⟩
      have hw'' := hn.2 hw'
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw''.1
      have h2 := hw''.2
      rw [hypEDist_ball_zero_one hzn hw1] at h2
      have h3 := (ENNReal.ofReal_lt_ofReal_iff'.1 h2).1
      have h4 := ((h₁ _ hx).2 w hw1 (by rw [hzc]; exact h3.trans_le (le_max_left _ _))).1
      exact ⟨(le_max_left _ _).trans_lt h4, hw1⟩
    obtain ⟨z', r', e', hz', he', hsrc, hν', hcount'⟩ :=
      exists_zoom_subset (S := unitDisc (1 / 2) hρ) (μ := μ' i)
        (Λ := S.collar i '' (Λ ∩ S.funnel i (t i))) hcD hHD hz he hF hν hcount
    obtain ⟨hzS, heS, hcs, himg⟩ := isZoom_surface hH (hu i) hz' he' hsrc
    have key := fun n ↦ transfer_chart (Λ := Λ) (hμ i) (le_max_left _ _) (le_max_right _ (t i))
      (hcs n) (himg n) fun _ _ ↦ rfl
    refine ⟨hΛ₀, hfin, _, _, _, ν, hzS, heS, hw, ?_, ?_⟩
    · exact (funext fun n ↦ (key n).1) ▸ hν'
    · simp only [fun n ↦ (key n).2] at hcount'
      exact hcount'

end FRS
