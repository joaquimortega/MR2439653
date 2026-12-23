/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Necessity
public import FiniteRiemannSurfaces.LpNorm.Local

/-!
# The `L^p` norms (blueprint M10, D6 and M11)

The norm `‖f e^{-w}‖_{L^p(σ)}`, for a measure `σ` comparable with Lebesgue measure in the charts,
is a weighted norm (`LpNorm/Basic.lean`), and data with compact support can be reduced to bounded
data (`coreReduction_lpNorm`), by gluing local solutions of `∂̄` (`LpNorm/Local.lean`).
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X]

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- If `σ` is carried by `V`, the restriction to `V` in `lpNorm` may be dropped. -/
theorem lpNorm_eq {V : Set X} (hV : MeasurableSet V) {w : X → ℝ} {σ : Measure X} (hσ : σ Vᶜ = 0)
    (p : ℝ≥0∞) (f : X → ℂ) :
    lpNorm V w σ p f = eLpNorm (fun x ↦ f x * ((Real.exp (-w x) : ℝ) : ℂ)) p σ := by
  have h : ∀ᵐ x ∂σ, x ∈ V := by
    filter_upwards [compl_mem_ae_iff.2 hσ] with x hx using by simpa using hx
  rw [lpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hV.nullMeasurableSet,
    Measure.restrict_eq_self_of_ae_mem h]

/-- The measure `dm1` of the disc is comparable to Lebesgue measure on compact sets. -/
theorem isLocallyLebesgue_dm1 : IsLocallyLebesgue Disc.𝔻 Disc.dm1 := by
  intro e he L hL hLc
  obtain rfl : e = OpenPartialHomeomorph.refl ℂ := by simpa using he
  have hL1 : L ⊆ Disc.𝔻 := fun z hz ↦ (hL hz).2
  have hm : ((Disc.dm1.restrict (OpenPartialHomeomorph.refl ℂ).source).map
      (OpenPartialHomeomorph.refl ℂ)).restrict L
      = (volume.restrict L).withDensity fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2)) := by
    have e1 : (Disc.dm1.restrict (OpenPartialHomeomorph.refl ℂ).source).map
        (OpenPartialHomeomorph.refl ℂ) = Disc.dm1 := by simp
    rw [e1, Disc.dm1, restrict_withDensity hLc.measurableSet,
      Measure.restrict_restrict_of_subset hL1]
  obtain ⟨M, hM⟩ := hLc.exists_bound_of_continuousOn
    (f := fun z : ℂ ↦ 1 / (1 - ‖z‖ ^ 2)) fun z hz ↦ by
      have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hL1 hz)
      have h0 : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      exact (continuousAt_const.div (continuousAt_const.sub (continuous_norm.continuousAt.pow 2))
        h0.ne').continuousWithinAt
  set k : ℝ≥0 := max 1 M.toNNReal
  have hk1 : 1 ≤ k := le_max_left _ _
  have hlo : volume.restrict L
      ≤ (volume.restrict L).withDensity fun z ↦ ENNReal.ofReal (1 / (1 - ‖z‖ ^ 2)) := by
    conv_lhs => rw [← withDensity_one (μ := volume.restrict L)]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hLc.measurableSet] with z hz
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hL1 hz)
    have h0 : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [Pi.one_apply, ENNReal.one_le_ofReal, le_div_iff₀ h0]
    nlinarith [sq_nonneg ‖z‖]
  refine ⟨k, hk1, ?_, ?_⟩
  · rw [hm]
    refine le_trans (Measure.le_iff'.2 fun t ↦ ?_) hlo
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    refine mul_le_of_le_one_left' (ENNReal.coe_le_one_iff.2 ?_)
    exact inv_le_one_of_one_le₀ hk1
  · rw [hm, ENNReal.smul_def, ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hLc.measurableSet] with z hz
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.coe_toReal]
    exact ((Real.le_norm_self _).trans (hM z hz)).trans
      ((Real.le_coe_toNNReal M).trans (NNReal.coe_le_coe.2 (le_max_right _ _)))

omit [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The weighted `L^p` norm for a measure with atoms at the points of a countable set is a norm of
data. -/
theorem isDataNorm_eLpNorm [MeasurableSingletonClass X] {Λ : Set X} (hΛ : Λ.Countable)
    {m : Measure X} (hm : m Λᶜ = 0) (h0 : ∀ l ∈ Λ, m {l} ≠ 0 ∧ m {l} ≠ ⊤) (w : X → ℝ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    IsDataNorm Λ fun v ↦ eLpNorm (fun x ↦ v x * ((Real.exp (-w x) : ℝ) : ℂ)) p m := by
  have hm' : ∀ v : X → ℂ,
      AEStronglyMeasurable (fun x ↦ v x * ((Real.exp (-w x) : ℝ) : ℂ)) m := fun v ↦
    aestronglyMeasurable_of_countable hΛ hm _
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine
    { mono := fun f g _ h ↦ eLpNorm_mono_ae (hm' f) ?_
      smul_le := fun c f _ ↦ ?_
      add_le := fun f g _ _ ↦ ?_
      fatou := fun F f _ _ h ↦ Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hm' _) _ (hm' f) ?_
      finite_single := fun l hl ↦ ?_
      exists_le := fun l hl ↦ ?_ }
  · have hae : ∀ᵐ x ∂m, x ∈ Λ := by
      filter_upwards [compl_mem_ae_iff.2 hm] with x hx using by simpa using hx
    filter_upwards [hae] with x hx
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)
  · have e : (fun x ↦ (c • f) x * ((Real.exp (-w x) : ℝ) : ℂ))
        = c • fun x ↦ f x * ((Real.exp (-w x) : ℝ) : ℂ) := by
      funext x
      simp [mul_assoc]
    rw [e]
    exact eLpNorm_const_smul_le
  · have e : (fun x ↦ (f + g) x * ((Real.exp (-w x) : ℝ) : ℂ))
        = (fun x ↦ f x * ((Real.exp (-w x) : ℝ) : ℂ))
          + fun x ↦ g x * ((Real.exp (-w x) : ℝ) : ℂ) := by
      funext x
      simp [add_mul]
    rw [e]
    exact eLpNorm_add_le hp
  · have hae : ∀ᵐ x ∂m, x ∈ Λ := by
      filter_upwards [compl_mem_ae_iff.2 hm] with x hx using by simpa using hx
    filter_upwards [hae] with x hx
    exact (h x hx).mul_const _
  · have e : (fun x ↦ indicator {l} 1 x * ((Real.exp (-w x) : ℝ) : ℂ))
        = indicator {l} fun _ ↦ ((Real.exp (-w l) : ℝ) : ℂ) := by
      funext x
      by_cases hx : x = l
      · simp [hx]
      · rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa using hx),
          zero_mul]
    rw [e]
    exact (eLpNorm_indicator_const_le _ p
      (measurableSet_singleton l).nullMeasurableSet).trans_lt (ENNReal.mul_lt_top eNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (h0 l hl).2))
  · set a : ℝ≥0∞ := m {l} ^ (1 / p.toReal) with ha
    set b : ℝ≥0∞ := ‖((Real.exp (-w l) : ℝ) : ℂ)‖ₑ with hb
    have ha0 : a ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 (h0 l hl).1) (h0 l hl).2).ne'
    have hat : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (h0 l hl).2
    have hb0 : b ≠ 0 := by
      simp [hb, eNorm_eq_zero]
    have hbt : b ≠ ⊤ := eNorm_ne_top
    have hC : (b * a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (mul_ne_zero hb0 ha0)
    refine ⟨(b * a)⁻¹.toNNReal, fun v ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hC]
    have h1 : ‖v l‖ₑ * (b * a)
        ≤ eLpNorm (fun x ↦ v x * ((Real.exp (-w x) : ℝ) : ℂ)) p m := by
      refine le_trans (le_of_eq ?_) (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := {l})))
      have e : (fun x ↦ v x * ((Real.exp (-w x) : ℝ) : ℂ)) =ᵐ[m.restrict {l}]
          fun _ ↦ v l * ((Real.exp (-w l) : ℝ) : ℂ) := by
        filter_upwards [ae_restrict_mem (measurableSet_singleton l)] with x hx
        rw [mem_singleton_iff.1 hx]
      rw [eLpNorm_congr_ae e, eLpNorm_const _ hp0 (by
          rw [Ne, Measure.restrict_eq_zero]
          exact (h0 l hl).1), Measure.restrict_apply_univ, eNorm_mul, ← hb, ← ha, mul_assoc]
    calc ‖v l‖ₑ = (b * a)⁻¹ * (‖v l‖ₑ * (b * a)) := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel (mul_ne_zero hb0 ha0)
            (ENNReal.mul_ne_top hbt hat), mul_one]
      _ ≤ _ := mul_le_mul_right h1 _

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- A compact subset of `V` is covered by finitely many discs in charts, of half the radius of
discs which stay in `V`. -/
private theorem exists_finset_chartDiscs {V K : Set X} (hV : IsOpen V) (hKV : K ⊆ V)
    (hK : IsCompact K) :
    ∃ (t : Finset X) (r : X → ℝ), (∀ x ∈ t, 0 < r x ∧
        closedBall (chartAt ℂ x x) (r x) ⊆ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' V) ∧
      K ⊆ ⋃ x ∈ t, (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (r x / 2) := by
  have hdisc : ∀ x ∈ K, ∃ r > (0 : ℝ), closedBall (chartAt ℂ x x) r
      ⊆ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' V := fun x hx ↦
    exists_closedBall_chartAt hV (hKV hx)
  choose! r hr hsub using hdisc
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover
    (fun x ↦ (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (r x / 2))
    fun x hx ↦ ((chartAt ℂ x).isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨mem_chart_source ℂ x, mem_ball_self (half_pos (hr x hx))⟩
  exact ⟨t, r, fun x hx ↦ ⟨hr x (htK x hx), hsub x (htK x hx)⟩, ht⟩

omit [MeasurableSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The three concentric discs of radii `r / 2`, `3 r / 4` and `r` in a chart: the small closed
disc is compact and contains the small open one, and lies in the middle open one. -/
private theorem chartDisc_prop {V : Set X} (f : OpenPartialHomeomorph X ℂ) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall c r ⊆ f.target ∩ f.symm ⁻¹' V) :
    IsCompact (f.symm '' closedBall c (r / 2)) ∧
      f.symm '' closedBall c (r / 2) ⊆ V ∩ f.source ∧
      f.source ∩ f ⁻¹' ball c (3 / 4 * r) ⊆ V ∧
      f.symm '' closedBall c (r / 2) ⊆ f.source ∩ f ⁻¹' ball c (3 / 4 * r) ∧
      f.source ∩ f ⁻¹' ball c (r / 2) ⊆ f.symm '' closedBall c (r / 2) := by
  have h12 : closedBall c (r / 2) ⊆ closedBall c r := closedBall_subset_closedBall (by linarith)
  refine ⟨(isCompact_closedBall _ _).image_of_continuousOn
      (f.continuousOn_symm.mono fun z hz ↦ (hsub (h12 hz)).1),
    image_subset_iff.2 fun z hz ↦ ⟨(hsub (h12 hz)).2, f.map_target (hsub (h12 hz)).1⟩,
    fun x hx ↦ ?_, ?_, fun x hx ↦ ⟨f x, ball_subset_closedBall hx.2, f.left_inv hx.1⟩⟩
  · have hz : f x ∈ closedBall c r :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hx.2
    have h := (hsub hz).2
    rwa [mem_preimage, f.left_inv hx.1] at h
  · rintro _ ⟨z, hz, rfl⟩
    have hzt := (hsub (h12 hz)).1
    refine ⟨f.map_target hzt, ?_⟩
    rw [mem_preimage, f.right_inv hzt]
    exact closedBall_subset_ball (by linarith) hz

omit [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] in
/-- Interior estimate constants of a weighted norm on the overlaps of the supports of the
cut-offs, and on their parts away from `K`. -/
private theorem exists_overlap_consts {V K O : Set X} {N : (X → ℂ) → ℝ≥0∞}
    (hN : IsWeightedNorm V N) (hK : IsCompact K) (hOo : IsOpen O) (hKO : K ⊆ O) {ι : Type}
    {W : ι → Set X} (hWo : ∀ i, IsOpen (W i)) (hWV : ∀ i, W i ⊆ V) {χ : ι → X → ℝ}
    (hTc : ∀ i, IsCompact (tsupport (χ i))) (hTW : ∀ i, tsupport (χ i) ⊆ W i) :
    ∃ (E : ι → ι → ℝ≥0) (F : ι → ℝ≥0),
      (∀ i j g, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (W i ∩ W j) →
        ∀ x ∈ tsupport (χ i) ∩ tsupport (χ j), ‖g x‖ₑ ≤ E i j * N ((W i ∩ W j).indicator g)) ∧
      ∀ i g, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (W i \ K) →
        ∀ x ∈ tsupport (χ i) \ O, ‖g x‖ₑ ≤ F i * N ((W i \ K).indicator g) := by
  have hE : ∀ i j, ∃ E : ℝ≥0, ∀ g, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (W i ∩ W j) →
      ∀ x ∈ tsupport (χ i) ∩ tsupport (χ j), ‖g x‖ₑ ≤ E * N ((W i ∩ W j).indicator g) :=
    fun i j ↦ hN.exists_le _ (inter_subset_left.trans (hWV i)) ((hWo i).inter (hWo j)) _
      (inter_subset_inter (hTW i) (hTW j)) ((hTc i).inter_right (isClosed_tsupport _))
  choose E hE using hE
  have hF : ∀ i, ∃ F : ℝ≥0, ∀ g, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (W i \ K) →
      ∀ x ∈ tsupport (χ i) \ O, ‖g x‖ₑ ≤ F * N ((W i \ K).indicator g) := fun i ↦
    hN.exists_le _ (sdiff_subset.trans (hWV i)) ((hWo i).sdiff hK.isClosed) _
      (fun x hx ↦ ⟨hTW i hx.1, fun h ↦ hx.2 (hKO h)⟩) ((hTc i).diff hOo)
  choose F hF using hF
  exact ⟨E, F, hE, hF⟩

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The norm of the sum of the cut-off local solutions is at most the sum of their norms. -/
private theorem norm_sum_cutoff_le {V : Set X} {N : (X → ℂ) → ℝ≥0∞} (hN : IsWeightedNorm V N)
    {ι : Type} [Fintype ι] {W : ι → Set X} {χ : ι → X → ℝ} (hχ0 : ∀ i x, 0 ≤ χ i x)
    (hχ1 : ∀ x, ∑ i, χ i x ≤ 1) (hTW : ∀ i, tsupport (χ i) ⊆ W i) {v : ι → X → ℂ}
    (hm : MeasOn V fun y ↦ ∑ i, (χ i y : ℂ) * v i y) (hvm : ∀ i, MeasOn V ((W i).indicator (v i)))
    {B : ℝ≥0∞} {C : ι → ℝ≥0} (hvN : ∀ i, N ((W i).indicator (v i)) ≤ C i * B) :
    N (fun y ↦ ∑ i, (χ i y : ℂ) * v i y) ≤ (∑ i, C i : ℝ≥0) * B := by
  refine (hN.le_sum Finset.univ hm (fun i _ ↦ hvm i) fun y _ ↦ ?_).trans ?_
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hy : y ∈ W i
    · rw [indicator_of_mem hy]
      refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (hχ0 i y)]
      exact (Finset.single_le_sum (f := fun j ↦ χ j y) (fun j _ ↦ hχ0 j y)
        (Finset.mem_univ i)).trans (hχ1 y)
    · have : χ i y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hTW i h)
      simp [this]
  · rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hvN i

omit [MeasurableSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The bound of a combination of the derivatives of the cut-offs, read in a chart. -/
private theorem enorm_sum_mul_dbar_le {ι : Type} [Fintype ι] {χ : ι → X → ℝ}
    {f : OpenPartialHomeomorph X ℂ} {x : X} (hxf : x ∈ f.source) {a : ι → ℂ} {A : ℝ≥0∞}
    (ha : ∀ j, x ∈ tsupport (χ j) → ‖a j‖ₑ ≤ A) {M : ι → ℝ}
    (hM : ∀ j, ‖dbar ((fun y ↦ (χ j y : ℂ)) ∘ f.symm) (f x)‖ ≤ M j) :
    ‖∑ j, a j * dbar ((fun y ↦ (χ j y : ℂ)) ∘ f.symm) (f x)‖ₑ
      ≤ ∑ j, A * ENNReal.ofReal (M j) := by
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hxT : x ∈ tsupport (χ j)
  · rw [eNorm_mul]
    refine mul_le_mul' (ha j hxT) ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM j)
  · have hz : ∀ᶠ y in 𝓝 x, χ j y = 0 := notMem_tsupport_iff_eventuallyEq.1 hxT
    rw [dbar_congr (comp_symm_eventuallyEq_zero hxf (hz.mono fun y hy ↦ by simp [hy])),
      dbar_const, mul_zero, eNorm_zero]
    exact zero_le

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
/-- The `∂̄` of a smooth cut-off, read in a chart, is bounded on compact subsets of the chart. -/
private theorem exists_norm_dbar_cutoff_le {χ : X → ℝ} (hχ : IsSmoothOn univ fun x ↦ (χ x : ℂ))
    {f : OpenPartialHomeomorph X ℂ} (hf : f ∈ charts X) {P : Set X} (hPc : IsCompact P)
    (hP : P ⊆ f.source) :
    ∃ M : ℝ, ∀ x ∈ P, ‖dbar ((fun y ↦ (χ y : ℂ)) ∘ f.symm) (f x)‖ ≤ M := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) ((fun y ↦ (χ y : ℂ)) ∘ f.symm) f.target := by
    have h := (isSmoothOn_iff isOpen_univ).1 hχ f hf
    rwa [preimage_univ, inter_univ] at h
  refine hPc.exists_bound_of_continuousOn ?_
  have h1 := (contDiffOn_dbar (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) f.open_target hd le_rfl).continuousOn
  exact h1.comp (f.continuousOn.mono hP) fun x hx ↦ f.map_source (hP hx)

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- Off the supports of the cut-offs, the correction by the glued solution does not change the
length of the form. -/
private theorem length_sub_dbar_sum_of_notMem {V : Set X} {ι : Type} [Fintype ι]
    {χ : ι → X → ℝ} {v : ι → X → ℂ} (η : Form01 X) {x : X} (hx : ∀ i, x ∉ tsupport (χ i)) :
    (η - Form01.dbar fun y ↦ ∑ i, (χ i y : ℂ) * v i y).length V x = η.length V x := by
  unfold Form01.length
  rw [coeff_sub_dbar_sum_of_notMem η (mem_chart_source ℂ x) hx]

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
/-- A bound of a coefficient by multiples of `B` and a lower bound of the density of the metric
give a bound of the length by a multiple of `B`. -/
private theorem length_le_of_enorm_coeff_le {V : Set X} {η : Form01 X}
    {f : OpenPartialHomeomorph X ℂ} (hf : f ∈ charts X) {x : X} (hxf : x ∈ f.source) {d : ℝ}
    (hd : 0 < d) (hdens : ENNReal.ofReal d ≤ hypDensity V f x) {ι : Type} [Fintype ι] {Q : ℝ≥0}
    {B : ℝ≥0∞} {M : ι → ℝ} (h : ‖η.coeff f x‖ₑ ≤ ∑ j, Q * B * ENNReal.ofReal (M j)) :
    η.length V x ≤ ((Q * (∑ j, (M j).toNNReal) / d.toNNReal : ℝ≥0) : ℝ≥0∞) * B := by
  have hd0 : d.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hd).ne'
  rw [Form01.length_eq hf hxf, ofReal_norm]
  refine (ENNReal.div_le_div h hdens).trans_eq ?_
  change _ / (d.toNNReal : ℝ≥0∞) = _
  rw [ENNReal.coe_div hd0, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum, ← Finset.mul_sum,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  change _ * (Q * B * ∑ j, ((M j).toNNReal : ℝ≥0∞)) = _
  ring

/-- M10, D6(b): for the `L^p` norm, data with compact support are reduced to bounded data. -/
theorem coreReduction_lpNorm {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    (hc : IsCompact (closure V)) {w : X → ℝ} (hw : ContinuousOn w V)
    {σ : Measure X} (hσ : IsLocallyLebesgue V σ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    CoreReduction V (lpNorm V w σ p) := by
  intro K hKV hK
  -- a finite cover of `K` by discs in charts
  obtain ⟨t, r, htr, ht⟩ := exists_finset_chartDiscs hV hKV hK
  set U : X → Set X := fun x ↦
    (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (r x / 2)
  have hUo : ∀ x, IsOpen (U x) := fun x ↦ (chartAt ℂ x).isOpen_inter_preimage isOpen_ball
  set ι := {x // x ∈ t}
  have hr : ∀ i : ι, 0 < r i.val := fun i ↦ (htr _ i.property).1
  have hsub := fun i : ι ↦ (htr _ i.property).2
  set e : ι → OpenPartialHomeomorph X ℂ := fun i ↦ chartAt ℂ i.val
  set c : ι → ℂ := fun i ↦ chartAt ℂ i.val i.val
  set W : ι → Set X := fun i ↦ (e i).source ∩ e i ⁻¹' ball (c i) (3 / 4 * r i.val)
  set P : ι → Set X := fun i ↦ (e i).symm '' closedBall (c i) (r i.val / 2)
  have heM : ∀ i, e i ∈ charts X := fun i ↦ IsManifold.chart_mem_maximalAtlas _
  have hWo : ∀ i, IsOpen (W i) := fun i ↦ (e i).isOpen_inter_preimage isOpen_ball
  have hD := fun i : ι ↦ chartDisc_prop (e i) (hr i) (hsub i)
  have hPc : ∀ i, IsCompact (P i) := fun i ↦ (hD i).1
  have hPV : ∀ i, P i ⊆ V ∩ (e i).source := fun i ↦ (hD i).2.1
  have hWV : ∀ i, W i ⊆ V := fun i ↦ (hD i).2.2.1
  have hPW : ∀ i, P i ⊆ W i := fun i ↦ (hD i).2.2.2.1
  have hUP : ∀ i : ι, U i.val ⊆ P i := fun i ↦ (hD i).2.2.2.2
  have hKP : K ⊆ ⋃ i, P i := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hUP ⟨y, hy⟩ hxy⟩
  -- the cut-offs
  obtain ⟨χ, hχs, hχ0, hχ1, hχt, O, hOo, hKO, hO1⟩ := exists_partition_of_isCompact hK
    (U := fun i : ι ↦ U i.val) (fun i ↦ hUo _) (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩)
  have hTP : ∀ i, tsupport (χ i) ⊆ P i := fun i ↦ (hχt i).trans (hUP i)
  have hTc : ∀ i, IsCompact (tsupport (χ i)) := fun i ↦
    (hPc i).of_isClosed_subset (isClosed_tsupport _) (hTP i)
  have hTW : ∀ i, tsupport (χ i) ⊆ W i := fun i ↦ (hTP i).trans (hPW i)
  -- the constants
  have hN := isWeightedNorm_lpNorm hV hw hσ hp
  have hsol : ∀ i, ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn V →
      lpNorm V w σ p (η.lengthC V) < ⊤ → ∃ v : X → ℂ, IsSmoothOn (W i) v ∧ IsDbarSol (W i) v η ∧
        lpNorm V w σ p ((W i).indicator v) ≤ C * lpNorm V w σ p (η.lengthC V) := fun i ↦
    exists_chart_solution hV hf hc hw hσ hp (chart_mem_atlas ℂ i.val) (hr i) (hsub i)
  choose C hC using hsol
  obtain ⟨E, F, hE, hF⟩ := exists_overlap_consts hN hK hOo hKO hWo hWV hTc hTW
  have hdens : ∀ i, ∃ d > (0 : ℝ), ∃ D > (0 : ℝ), ∀ x ∈ P i,
      ENNReal.ofReal d ≤ hypDensity V (e i) x ∧ hypDensity V (e i) x ≤ ENNReal.ofReal D :=
    fun i ↦ exists_hypDensity_bounds hV hf (heM i) (hPc i) (hPV i)
  choose d hd D _ hdD using hdens
  have hM : ∀ i j, ∃ M : ℝ, ∀ x ∈ P i,
      ‖dbar ((fun x ↦ (χ j x : ℂ)) ∘ (e i).symm) (e i x)‖ ≤ M := fun i j ↦
    exists_norm_dbar_cutoff_le (hχs j) (heM i) (hPc i) ((hPV i).trans inter_subset_right)
  choose M hM using hM
  set Q : ℝ≥0 := (∑ i, ∑ j, E i j * (C i + C j)) + ∑ i, F i * C i
  set Cf : ℝ≥0 := ∑ i, Q * (∑ j, (M i j).toNNReal) / (d i).toNNReal
  refine ⟨⋃ i, P i, iUnion_subset fun i ↦ (hPV i).trans inter_subset_left,
    isCompact_iUnion hPc, Cf + ∑ i, C i, fun η hη h0 hfin ↦ ?_⟩
  set B := lpNorm V w σ p (η.lengthC V)
  choose v hvs hvd hvN using fun i ↦ hC i η hη hfin
  -- the glued solution
  set g : ι → X → ℂ := fun i y ↦ (χ i y : ℂ) * v i y
  have hgs : ∀ i, IsSmoothOn V (g i) := fun i ↦
    isSmoothOn_mul_of_tsupport_subset (hWo i) (hχs i) (hTW i) (hvs i)
  set V' : X → ℂ := fun y ↦ ∑ i, g i y
  have hVs : IsSmoothOn V V' := contMDiffOn_finsetSum fun i _ ↦ hgs i
  have hvm : ∀ i, MeasOn V ((W i).indicator (v i)) := fun i ↦ by
    unfold MeasOn
    rw [indicator_indicator, inter_eq_right.2 (hWV i)]
    exact measOn_of_continuousOn (hWo i) (hvs i).continuousOn
  have hVN : lpNorm V w σ p V' ≤ (∑ i, C i : ℝ≥0) * B :=
    norm_sum_cutoff_le hN hχ0 hχ1 hTW (measOn_of_continuousOn hV hVs.continuousOn) hvm hvN
  set η' := η - Form01.dbar V'
  refine ⟨V', η', hVs, hη.sub (Form01.isSmoothOn_dbar hV hVs), hVN.trans
    (mul_le_mul_left (ENNReal.coe_le_coe.2 le_add_self) _), fun f' _ x _ ↦ ?_, ?_, ?_⟩
  · change η.coeff f' x = _ + (η.coeff f' x - (Form01.dbar V').coeff f' x)
    change _ = dbar (V' ∘ f'.symm) (f' x) + (η.coeff f' x - dbar (V' ∘ f'.symm) (f' x))
    ring
  · intro x hxV hxK'
    exact (length_sub_dbar_sum_of_notMem η fun i h ↦ hxK' (mem_iUnion.2 ⟨i, hTP i h⟩)).trans
      (h0 x hxV fun h ↦ hxK' (hKP h))
  · intro x hxV
    by_cases hxK' : x ∈ ⋃ i, P i
    swap
    · refine le_of_eq_of_le ?_ zero_le
      exact (length_sub_dbar_sum_of_notMem η fun i h ↦ hxK' (mem_iUnion.2 ⟨i, hTP i h⟩)).trans
        (h0 x hxV fun h ↦ hxK' (hKP h))
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxK'
    have hxe : x ∈ (e i).source := (hPV i hi).2
    -- each term is bounded
    have key : ‖η'.coeff (e i) x‖ₑ ≤ ∑ j, Q * B * ENNReal.ofReal (M i j) := by
      obtain ⟨a, ha, hb⟩ := exists_coeff_sub_dbar_sum hV hf hN hK hOo hKO h0 hWo hWV hχs hO1 hTW
        hvs hvd hvN hE hF (heM i) hxV hxe
      change η'.coeff (e i) x = _ at ha
      rw [ha, eNorm_neg]
      exact enorm_sum_mul_dbar_le hxe hb fun j ↦ hM i j x hi
    refine (length_le_of_enorm_coeff_le (heM i) hxe (hd i) (hdD i x hi).1 key).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_trans ?_ le_self_add)) _)
    exact Finset.single_le_sum (f := fun n ↦ Q * (∑ j, (M n j).toNNReal) / (d n).toNNReal)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)

end FRS
