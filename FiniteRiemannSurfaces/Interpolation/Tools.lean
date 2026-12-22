/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Metric
public import FiniteRiemannSurfaces.Norms

/-!
# Lemmas on norms for Proposition 7 (blueprint M11, I2 and I5)

Finite subadditivity of the norms, approximate interpolation is enough (I2,
`IsInterpN.of_approx`), and a uniformly separated set is locally finite (I5,
`IsUniformlySeparated.finite_inter_of_isCompact`).
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-! ### Elementary facts on the norms -/

omit [ChartedSpace ℂ X] in
/-- A function that is continuous on an open set is measurable on it. -/
theorem measOn_of_continuousOn [OpensMeasurableSpace X] {V : Set X} (hV : IsOpen V) {f : X → ℂ}
    (hf : ContinuousOn f V) : MeasOn V f := by
  classical
  have h := hf.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const hV.measurableSet
  unfold MeasOn
  convert h using 1
  funext x
  by_cases hx : x ∈ V <;> simp [hx]

/-- A function that is holomorphic on an open set is measurable on it. -/
theorem measOn_of_holo [OpensMeasurableSpace X] {V : Set X} (hV : IsOpen V) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V) : MeasOn V f :=
  measOn_of_continuousOn hV hf.continuousOn

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- The modulus of a measurable function is measurable. -/
theorem MeasOn.ofReal_norm {V : Set X} {f : X → ℂ} (hf : MeasOn V f) :
    MeasOn V fun x ↦ (‖f x‖ : ℂ) := by
  have e : (V.indicator fun x ↦ (‖f x‖ : ℂ)) = fun x ↦ (‖V.indicator f x‖ : ℂ) := by
    funext x
    by_cases hx : x ∈ V <;> simp [hx]
  unfold MeasOn
  rw [e]
  exact Complex.measurable_ofReal.comp (Measurable.norm hf)

/-! ### Lemmas I2 and I5 -/

/-- A lattice norm is subadditive on finite families: if `|f| ≤ ∑ |g i|` then
`N f ≤ ∑ N (g i)`. -/
theorem IsLatticeNorm.le_sum {α ι : Type} {V : Set α} {P : (α → ℂ) → Prop}
    {N : (α → ℂ) → ℝ≥0∞} (hN : IsLatticeNorm V P N) (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g)) (hnorm : ∀ f, P f → P fun x ↦ (‖f x‖ : ℂ))
    (s : Finset ι) {f : α → ℂ} {g : ι → α → ℂ} (hf : P f) (hg : ∀ i ∈ s, P (g i))
    (h : ∀ x ∈ V, ‖f x‖ ≤ ∑ i ∈ s, ‖g i x‖) : N f ≤ ∑ i ∈ s, N (g i) := by
  classical
  have key : ∀ u : Finset ι, u ⊆ s → P (∑ i ∈ u, fun x ↦ (‖g i x‖ : ℂ)) ∧
      N (∑ i ∈ u, fun x ↦ (‖g i x‖ : ℂ)) ≤ ∑ i ∈ u, N (g i) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, Finset.sum_empty]
      refine ⟨h0, ?_⟩
      simpa using hN.smul_le 0 0 h0
    | insert a u ha ih =>
      intro hu
      obtain ⟨hPu, hNu⟩ := ih ((Finset.subset_insert _ _).trans hu)
      have hga := hg a (hu (Finset.mem_insert_self _ _))
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨hadd _ _ (hnorm _ hga) hPu, (hN.add_le _ _ (hnorm _ hga) hPu).trans ?_⟩
      exact add_le_add (hN.mono _ _ (hnorm _ hga) fun x _ ↦ by simp) hNu
  refine (hN.mono f _ hf fun x hx ↦ (h x hx).trans_eq ?_).trans (key s Subset.rfl).2
  rw [Finset.sum_apply, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]

/-- Finite subadditivity of a norm of functions. -/
theorem IsWeightedNorm.le_sum {ι : Type} {V : Set X} {N : (X → ℂ) → ℝ≥0∞}
    (hN : IsWeightedNorm V N) (s : Finset ι) {f : X → ℂ} {g : ι → X → ℂ} (hf : MeasOn V f)
    (hg : ∀ i ∈ s, MeasOn V (g i)) (h : ∀ x ∈ V, ‖f x‖ ≤ ∑ i ∈ s, ‖g i x‖) :
    N f ≤ ∑ i ∈ s, N (g i) := by
  refine hN.toIsLatticeNorm.le_sum ?_ (fun f g hf hg ↦ ?_) (fun f hf ↦ hf.ofReal_norm) s hf hg h
  · unfold MeasOn
    rw [show V.indicator (0 : X → ℂ) = fun _ ↦ 0 by funext x; simp]
    exact measurable_const
  · unfold MeasOn
    rw [indicator_add']
    exact Measurable.add hf hg

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] in
/-- Finite subadditivity of a norm of data. -/
theorem IsDataNorm.le_sum {ι : Type} {Λ : Set X} {D : (X → ℂ) → ℝ≥0∞}
    (hD : IsDataNorm Λ D) (s : Finset ι) {f : X → ℂ} {g : ι → X → ℂ}
    (h : ∀ x ∈ Λ, ‖f x‖ ≤ ∑ i ∈ s, ‖g i x‖) : D f ≤ ∑ i ∈ s, D (g i) :=
  hD.toIsLatticeNorm.le_sum trivial (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ trivial) s trivial
    (fun _ _ ↦ trivial) h

/-- A series of holomorphic functions whose norms have a finite sum has a holomorphic sum, and it
converges at every point. -/
private theorem mdifferentiableOn_tsum_of_norm [IsManifold 𝓘(ℂ) 1 X] {V : Set X} (hV : IsOpen V)
    {N : (X → ℂ) → ℝ≥0∞} (hN : IsWeightedNorm V N) {u : ℕ → X → ℂ}
    (hu : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u n) V) (hs : ∑' n, N (V.indicator (u n)) ≠ ⊤) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ ∑' n, u n x) V ∧
      ∀ x ∈ V, Summable fun n ↦ u n x := by
  have hfin : ∀ n, N (V.indicator (u n)) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top hs (le_tsum (fun n ↦ N (V.indicator (u n))) n)
  have hbound : ∀ K ⊆ V, IsCompact K → ∃ c : ℕ → ℝ, Summable c ∧
      ∀ n, ∀ y ∈ K, ‖u n y‖ ≤ c n := by
    intro K hKV hKc
    obtain ⟨C, hC⟩ := hN.exists_le V Subset.rfl hV K hKV hKc
    refine ⟨fun n ↦ C * (N (V.indicator (u n))).toReal,
      (ENNReal.summable_toReal hs).mul_left _, fun n y hy ↦ ?_⟩
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin n))
      (hC (u n) (hu n) y hy)
    rwa [ENNReal.toReal_mul, toReal_eNorm] at this
  have hsum : ∀ x ∈ V, Summable fun n ↦ u n x := fun x hx ↦ by
    obtain ⟨c, hc, h⟩ := hbound {x} (singleton_subset_iff.2 hx) isCompact_singleton
    exact Summable.of_norm_bounded hc fun n ↦ h n x rfl
  refine ⟨fun x hx ↦ (MDifferentiableAt.mdifferentiableWithinAt ?_), hsum⟩
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  set U := e.target ∩ e.symm ⁻¹' V
  have hUo : IsOpen U := e.isOpen_inter_preimage_symm hV
  have hxU : e x ∈ U := ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo _ hxU
  have hBU : closedBall (e x) (r / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hrU
  set K := e.symm '' closedBall (e x) (r / 2)
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono fun z hz ↦ (hBU hz).1)
  have hKV : K ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hBU hz).2
  obtain ⟨c, hc, h⟩ := hbound K hKV hKc
  have hunif : TendstoUniformlyOn (fun m z ↦ ∑ n ∈ Finset.range m, u n (e.symm z))
      (fun z ↦ ∑' n, u n (e.symm z)) atTop (ball (e x) (r / 2)) :=
    tendstoUniformlyOn_tsum_nat hc fun n z hz ↦ h n _ ⟨z, ball_subset_closedBall hz, rfl⟩
  have hdiff : ∀ n, DifferentiableOn ℂ (u n ∘ e.symm) U := fun n ↦
    mdifferentiableOn_iff_differentiableOn.1 ((hu n).comp
      ((mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ x)).mono inter_subset_left)
      inter_subset_right)
  have hF : DifferentiableOn ℂ (fun z ↦ ∑' n, u n (e.symm z)) (ball (e x) (r / 2)) := by
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun m ↦ ?_)
      isOpen_ball
    refine DifferentiableOn.fun_sum fun n _ ↦ (hdiff n).mono ?_
    exact ball_subset_closedBall.trans hBU
  have hat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((fun z ↦ ∑' n, u n (e.symm z)) ∘ e) x :=
    (hF.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_self (half_pos hr)))).mdifferentiableAt.comp x
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hxe)
  refine hat.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

/-- **I2**: approximate interpolation is enough. If every datum can be interpolated up to half of
its norm, by functions of controlled norm, then the set is interpolating. -/
theorem IsInterpN.of_approx [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] {V Λ Λ₀ : Set X}
    (hV : IsOpen V) {N D : (X → ℂ) → ℝ≥0∞} (hN : IsWeightedNorm V N) (hD : IsDataNorm Λ₀ D)
    (h₀ : Λ ⊆ Λ₀) (hΛ : Λ ⊆ V) (M : ℝ≥0)
    (happ : ∀ v : X → ℂ, D (Λ.indicator v) < ⊤ →
      ∃ h, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h V ∧ N (V.indicator h) ≤ M * D (Λ.indicator v) ∧
        D (Λ.indicator (v - h)) ≤ 2⁻¹ * D (Λ.indicator v)) :
    IsInterpN V N Λ D := by
  intro v hv
  set D₀ := D (Λ.indicator v)
  have step : ∀ w : X → ℂ, ∃ h : X → ℂ, D (Λ.indicator w) < ⊤ →
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h V ∧ N (V.indicator h) ≤ M * D (Λ.indicator w) ∧
        D (Λ.indicator (w - h)) ≤ 2⁻¹ * D (Λ.indicator w) := fun w ↦ by
    by_cases hw : D (Λ.indicator w) < ⊤
    · obtain ⟨h, hh⟩ := happ w hw
      exact ⟨h, fun _ ↦ hh⟩
    · exact ⟨0, fun h ↦ (hw h).elim⟩
  choose A hA using step
  let w : ℕ → X → ℂ := fun n ↦ Nat.rec v (fun _ u ↦ u - A u) n
  have hw : ∀ n, D (Λ.indicator (w n)) ≤ 2⁻¹ ^ n * D₀ := by
    intro n
    induction n with
    | zero => simp [w, D₀]
    | succ n ih =>
      have hlt : D (Λ.indicator (w n)) < ⊤ := ih.trans_lt (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top (ENNReal.inv_lt_top.2 two_pos)) hv)
      refine (hA (w n) hlt).2.2.trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_right ih _
  have hlt : ∀ n, D (Λ.indicator (w n)) < ⊤ := fun n ↦ (hw n).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.inv_lt_top.2 two_pos)) hv)
  set u : ℕ → X → ℂ := fun n ↦ A (w n)
  have hud : ∀ n, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u n) V := fun n ↦ (hA _ (hlt n)).1
  have huN : ∀ n, N (V.indicator (u n)) ≤ 2⁻¹ ^ n * (M * D₀) := fun n ↦ by
    refine (hA _ (hlt n)).2.1.trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (hw n) _
  have htsum : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n * (M * D₀) = 2 * (M * D₀) := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hfin : 2 * (M * D₀) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top 2) (ENNReal.mul_lt_top ENNReal.coe_lt_top hv)
  have hsN : ∑' n, N (V.indicator (u n)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin.ne ((_root_.tsum_le_tsum huN).trans_eq htsum)
  obtain ⟨hf, hsum⟩ := mdifferentiableOn_tsum_of_norm hV hN hud hsN
  have hpart : ∀ m, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ ∑ n ∈ Finset.range m, u n x) V :=
    fun m x hx ↦ by
      have : ∀ t : Finset ℕ, MDifferentiableWithinAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ ∑ n ∈ t, u n x) V x := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using mdifferentiableWithinAt_const
        | insert a t ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hud a x hx).add ih
      exact this _
  refine ⟨fun x ↦ ∑' n, u n x, hf, ?_, fun l hl ↦ ?_⟩
  · refine lt_of_le_of_lt ?_ hfin
    refine (hN.fatou (fun m ↦ V.indicator fun x ↦ ∑ n ∈ Finset.range m, u n x) _ (fun m ↦ ?_) ?_
      fun x hx ↦ ?_).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun m ↦ ?_))
    · refine measOn_of_holo hV ((hpart m).congr fun x hx ↦ indicator_of_mem hx _)
    · exact measOn_of_holo hV (hf.congr fun x hx ↦ indicator_of_mem hx _)
    · simp only [indicator_of_mem hx]
      exact (hsum x hx).hasSum.tendsto_sum_nat
    · refine le_trans ?_ ((_root_.sum_le_tsum (Finset.range m)).trans
        ((_root_.tsum_le_tsum huN).trans_eq htsum))
      refine hN.le_sum _ (measOn_of_holo hV ((hpart m).congr fun x hx ↦ indicator_of_mem hx _))
        (fun n _ ↦ measOn_of_holo hV ((hud n).congr fun x hx ↦ indicator_of_mem hx _))
        fun x hx ↦ ?_
      simp only [indicator_of_mem hx]
      exact norm_sum_le _ _
  · obtain ⟨C, hC⟩ := hD.exists_le l (h₀ hl)
    have hwl : ∀ m, w m l = v l - ∑ n ∈ Finset.range m, u n l := by
      intro m
      induction m with
      | zero => simp [w]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← sub_sub, ← ih]
        rfl
    have h0 : Tendsto (fun m ↦ (C : ℝ≥0∞) * (2⁻¹ ^ m * D₀)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (ENNReal.Tendsto.mul_const
        (b := D₀) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
          (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)) (Or.inr hv.ne)) (Or.inr ENNReal.coe_ne_top)
      simpa using this
    have h1 : Tendsto (fun m ↦ w m l) atTop (𝓝 0) := by
      refine tendsto_zero_iff_eNorm_tendsto_zero.2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
          fun m ↦ ?_)
      have := hC (Λ.indicator (w m))
      rw [indicator_of_mem hl] at this
      exact this.trans (mul_le_mul_right (hw m) _)
    have h2 : Tendsto (fun m ↦ w m l) atTop (𝓝 (v l - ∑' n, u n l)) := by
      simp only [hwl]
      exact tendsto_const_nhds.sub (hsum l (hΛ hl)).hasSum.tendsto_sum_nat
    exact (sub_eq_zero.1 (tendsto_nhds_unique h2 h1)).symm

omit [MeasurableSpace X] in
/-- **I5**: a uniformly separated set has finitely many points in each compact subset. -/
theorem IsUniformlySeparated.finite_inter_of_isCompact [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {V Λ K : Set X} (hV : IsOpen V) (hH : HasFunction (closure V))
    (h : IsUniformlySeparated V Λ) (hK : IsCompact K) (hKV : K ⊆ V) : (Λ ∩ K).Finite := by
  obtain ⟨ε, hε, hd⟩ := h
  have hmem : ∀ x ∈ V, x ∈ hypDisc V x (ε / 2) := fun x hx ↦
    ⟨hx, by rw [hypEDist_self]; exact ENNReal.ofReal_pos.2 (half_pos hε)⟩
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x ↦ hypDisc V x (ε / 2)) fun x hx ↦
    (isOpen_hypDisc hV hH x _).mem_nhds (hmem x (hKV hx))
  have hsub : ∀ x : X, (Λ ∩ hypDisc V x (ε / 2)).Subsingleton := by
    rintro x l ⟨hl, hld⟩ l' ⟨hl', hld'⟩
    by_contra hne
    have hx : l' ∈ hypDisc V l ε := by
      refine ⟨hld'.1, (hypEDist_triangle l x l').trans_lt ?_⟩
      rw [← add_halves ε, ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, hypEDist_comm]
      exact ENNReal.add_lt_add hld.2 hld'.2
    have hx' : l' ∈ hypDisc V l' ε :=
      ⟨hld'.1, by rw [hypEDist_self]; exact ENNReal.ofReal_pos.2 hε⟩
    exact (hd hl hl' hne).le_bot ⟨hx, hx'⟩
  refine (t.finite_toSet.biUnion fun x _ ↦ (hsub x).finite).subset fun l hl ↦ ?_
  obtain ⟨x, hx, hlx⟩ := mem_iUnion₂.1 (ht hl.2)
  exact mem_iUnion₂.2 ⟨x, hx, hl.1, hlx⟩

end FRS
