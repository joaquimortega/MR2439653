/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Potential

/-!
# Limits of point sets in the disc (blueprint M12, C2)

A sequence of sets of points of the disc which are uniformly separated on each disc
`‖z‖ ≤ s < 1` has a subsequence whose counting measures converge vaguely to the counting measure
of a set which is finite in the compact subsets of the disc. Every point of the limit is a limit
of points of the sets, and conversely.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace FRS

variable {P : ℕ → Set ℂ} {Q : Set ℂ}

/-- The sets `P n` are uniformly separated, for large `n`, on each disc `‖z‖ ≤ s < 1`. -/
def IsEventuallySeparated (P : ℕ → Set ℂ) : Prop :=
  ∀ s < (1 : ℝ), ∃ δ > 0, ∀ᶠ n in atTop,
    (P n ∩ closedBall 0 s).Pairwise fun x y ↦ δ ≤ dist x y

/-- Subsequences of separated sequences of sets are separated. -/
theorem IsEventuallySeparated.comp (h : IsEventuallySeparated P) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) : IsEventuallySeparated fun j ↦ P (k j) := fun s hs ↦
  let ⟨δ, hδ, hev⟩ := h s hs
  ⟨δ, hδ, hk.eventually hev⟩

/-- A uniformly separated subset of a compact set has at most as many points as there are balls
of small radius needed to cover the compact set. -/
private theorem exists_encard_le_of_pairwise {K : Set ℂ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ A ⊆ K, A.Pairwise (fun x y ↦ δ ≤ dist x y) → A.encard ≤ N := by
  obtain ⟨c, -, hc, hcov⟩ := finite_cover_balls_of_compact hK (half_pos hδ)
  refine ⟨hc.toFinset.card, fun A hAK hA ↦ ?_⟩
  have hch : ∀ a ∈ A, ∃ x ∈ c, a ∈ ball x (δ / 2) := fun a ha ↦ by
    simpa only [mem_iUnion, exists_prop] using hcov (hAK ha)
  choose! g hg hga using hch
  rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
  refine encard_le_encard_of_injOn hg fun a ha a' ha' h ↦ ?_
  by_contra hne
  have h1 := hA ha ha' hne
  have h2 := mem_ball.1 (hga a ha)
  have h3 := mem_ball.1 (hga a' ha')
  rw [← h] at h3
  linarith [dist_triangle_right a a' (g a)]

/-- A subset of the disc which is finite in the smaller closed discs is countable, hence
measurable. -/
private theorem measurableSet_of_finite (hQ : Q ⊆ ball 0 1)
    (hfin : ∀ s < (1 : ℝ), (Q ∩ closedBall 0 s).Finite) : MeasurableSet Q := by
  refine Set.Countable.measurableSet ?_
  obtain ⟨r, -, hr1, hr⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  refine (countable_iUnion fun n ↦ (hfin (r n) (hr1 n).2).countable).mono fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := (hr.eventually_const_lt (mem_ball_zero_iff.1 (hQ hx))).exists
  exact mem_iUnion.2 ⟨n, hx, mem_closedBall_zero_iff.2 hn.le⟩

/-- A test function which vanishes on `Q` has integral zero for the counting measure of `Q`. -/
private theorem integral_count_restrict_eq_zero {χ : ℂ → ℝ} (h : ∀ x ∈ Q, χ x = 0) :
    ∫ x, χ x ∂Measure.count.restrict Q = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero h

/-- The integral of a test function which is supported near one point of `Q`. -/
private theorem integral_count_restrict_eq_apply (hQ : MeasurableSet Q) {χ : ℂ → ℝ} {l : ℂ}
    (hl : l ∈ Q) (h : ∀ x ∈ Q, x ≠ l → χ x = 0) :
    ∫ x, χ x ∂Measure.count.restrict Q = χ l := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := {l}) (t := Q) hQ
    (singleton_subset_iff.2 hl) fun x hx ↦ h x hx.1 hx.2, integral_singleton, measureReal_def,
    Measure.count_singleton, ENNReal.toReal_one, one_smul]

/-- A continuous bump with values in `[0, 1]`, equal to `1` at `l` and supported in a disc. -/
private theorem exists_bump (l : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ χ : ℂ → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ closedBall l r ∧ χ l = 1 ∧
      ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  let f : ContDiffBump l := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨f, f.continuous, f.hasCompactSupport, f.tsupport_eq.subset,
    f.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le),
    fun x ↦ ⟨f.nonneg, f.le_one⟩⟩

/-- Every point of a vague limit of sets is a limit of points of the sets. -/
theorem exists_tendsto_of_vagueDisc (hQ : Q ⊆ ball 0 1)
    (hfin : ∀ s < (1 : ℝ), (Q ∩ closedBall 0 s).Finite)
    (hlim : VagueDisc (fun n ↦ Measure.count.restrict (P n)) (Measure.count.restrict Q))
    {l : ℂ} (hl : l ∈ Q) :
    ∃ x : ℕ → ℂ, (∀ᶠ n in atTop, x n ∈ P n) ∧ Tendsto x atTop (𝓝 l) := by
  have hl1 := mem_ball_zero_iff.1 (hQ hl)
  have hnear : ∀ r > 0, ∀ᶠ n in atTop, ∃ x ∈ P n, dist x l ≤ r := by
    intro r hr
    obtain ⟨s, h1, h2⟩ := exists_between hl1
    have h3 : ((Q ∩ closedBall 0 s) \ {l})ᶜ ∈ 𝓝 l :=
      (((hfin s h2).subset sdiff_subset).isClosed).isOpen_compl.mem_nhds fun h ↦ h.2 rfl
    obtain ⟨ρ, hρ, hρQ⟩ := Metric.mem_nhds_iff.1 h3
    set r' := min (min r (ρ / 2)) ((s - ‖l‖) / 2)
    have hr'0 : 0 < r' := lt_min (lt_min hr (half_pos hρ)) (by linarith)
    have hr'r : r' ≤ r := (min_le_left _ _).trans (min_le_left _ _)
    have hr'ρ : r' < ρ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
    have hr's : r' ≤ (s - ‖l‖) / 2 := min_le_right _ _
    obtain ⟨χ, hχ, hχc, hχs, hχl, -⟩ := exists_bump l hr'0
    have hsub : closedBall l r' ⊆ closedBall 0 s := fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_closedBall_zero_iff]
      linarith [norm_le_norm_add_norm_sub' x l]
    have h4 := hlim χ hχ hχc (hχs.trans (hsub.trans (closedBall_subset_ball h2)))
    rw [integral_count_restrict_eq_apply (measurableSet_of_finite hQ hfin) hl
      fun x hxQ hxl ↦ ?_, hχl] at h4
    · filter_upwards [h4.eventually_const_lt (zero_lt_one' ℝ)] with n hn
      by_contra! h
      refine hn.ne' (integral_count_restrict_eq_zero fun x hx ↦ ?_)
      refine image_eq_zero_of_notMem_tsupport fun hx' ↦ ?_
      exact (h x hx).not_ge ((mem_closedBall.1 (hχs hx')).trans hr'r)
    · refine image_eq_zero_of_notMem_tsupport fun hx' ↦ ?_
      exact hρQ (mem_ball.2 ((mem_closedBall.1 (hχs hx')).trans_lt hr'ρ))
        ⟨⟨hxQ, hsub (hχs hx')⟩, hxl⟩
  have hex : ∀ n, ∃ x : ℂ, (P n).Nonempty → x ∈ P n ∧ dist x l < infDist l (P n) + 1 / (n + 1) := by
    intro n
    by_cases h : (P n).Nonempty
    · obtain ⟨x, hx, hxd⟩ := (infDist_lt_iff h).1
        (lt_add_of_pos_right (infDist l (P n)) (Nat.one_div_pos_of_nat (n := n)))
      exact ⟨x, fun _ ↦ ⟨hx, by rwa [dist_comm]⟩⟩
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose x hx using hex
  have hne : ∀ᶠ n in atTop, (P n).Nonempty :=
    (hnear 1 one_pos).mono fun n ⟨y, hy, _⟩ ↦ ⟨y, hy⟩
  refine ⟨x, hne.mono fun n hn ↦ (hx n hn).1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hne, hnear (ε / 2) (half_pos hε),
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hε)]
    with n hn ⟨y, hy, hyl⟩ h1
  have h2 := (infDist_le_dist_of_mem (x := l) hy).trans_eq (dist_comm l y)
  linarith [(hx n hn).2]

/-- Limits of points of the sets which lie in the disc belong to the vague limit. -/
theorem mem_of_tendsto_of_vagueDisc (hfin : ∀ s < (1 : ℝ), (Q ∩ closedBall 0 s).Finite)
    (hsep : IsEventuallySeparated P)
    (hlim : VagueDisc (fun n ↦ Measure.count.restrict (P n)) (Measure.count.restrict Q))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {x : ℕ → ℂ} (hx : ∀ᶠ j in atTop, x j ∈ P (k j))
    {l : ℂ} (hxl : Tendsto x atTop (𝓝 l)) (hl : l ∈ ball (0 : ℂ) 1) : l ∈ Q := by
  by_contra hlQ
  obtain ⟨s, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hl)
  obtain ⟨ρ, hρ, hρQ⟩ := Metric.mem_nhds_iff.1
    ((hfin s h2).isClosed.isOpen_compl.mem_nhds fun h ↦ hlQ h.1)
  set r := min (ρ / 2) ((s - ‖l‖) / 2)
  have hr0 : 0 < r := lt_min (half_pos hρ) (by linarith)
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hrs : r ≤ (s - ‖l‖) / 2 := min_le_right _ _
  obtain ⟨χ, hχ, hχc, hχs, hχl, hχ01⟩ := exists_bump l hr0
  have hsub : closedBall l r ⊆ closedBall 0 s := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_add_norm_sub' y l]
  have h3 := (hlim χ hχ hχc (hχs.trans (hsub.trans (closedBall_subset_ball h2)))).comp hk
  rw [integral_count_restrict_eq_zero fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h' ↦
    hρQ (mem_ball.2 ((mem_closedBall.1 (hχs h')).trans_lt hrρ)) ⟨hy, hsub (hχs h')⟩] at h3
  have h4 : Tendsto (fun j ↦ χ (x j)) atTop (𝓝 1) := hχl ▸ (hχ.tendsto l).comp hxl
  have h5 : ∀ᶠ j in atTop, χ (x j) ≤ ∫ y, χ y ∂Measure.count.restrict (P (k j)) := by
    obtain ⟨δ, hδ, hev⟩ := hsep s h2
    filter_upwards [hx, hk.eventually hev] with j hj hsj
    have hfinj : (P (k j) ∩ closedBall 0 s).Finite := by
      obtain ⟨N, hN⟩ := exists_encard_le_of_pairwise (isCompact_closedBall (0 : ℂ) s) hδ
      exact finite_of_encard_le_coe (hN _ inter_subset_right hsj)
    have hi : Integrable χ (Measure.count.restrict (P (k j))) := by
      refine hχ.integrable_of_measure_tsupport_lt_top hχc ?_
      rw [Measure.restrict_apply (isClosed_tsupport χ).measurableSet]
      refine (measure_mono (t := P (k j) ∩ closedBall 0 s)
        fun y (hy : y ∈ tsupport χ ∩ P (k j)) ↦ ⟨hy.2, hsub (hχs hy.1)⟩).trans_lt ?_
      exact Measure.count_apply_lt_top.2 hfinj
    have h6 := setIntegral_le_integral (s := {x j}) hi (.of_forall fun y ↦ (hχ01 y).1)
    rwa [Measure.restrict_restrict (measurableSet_singleton _),
      inter_eq_self_of_subset_left (singleton_subset_iff.2 hj), integral_singleton,
      measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] at h6
  exact one_pos.not_ge (le_of_tendsto_of_tendsto h4 h3 h5)

/-- A measure whose integrals against the test functions supported in a disc are those of a
point mass, or vanish, is in this disc a point mass or zero. -/
private theorem restrict_ball_eq_zero_or_dirac {σ : Measure ℂ} {w l : ℂ} {R c : ℝ}
    (hfinball : σ (ball w R) < ∞) (hc : c = 0 ∨ c = 1)
    (h : ∀ χ : ℂ → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ ball w R →
      ∫ y, χ y ∂σ = c * χ l) :
    σ.restrict (ball w R) = 0 ∨
      σ.restrict (ball w R) = Measure.dirac l ∧ l ∈ ball w R ∧ σ {l} = 1 := by
  have : IsFiniteMeasure (σ.restrict (ball w R)) := isFiniteMeasure_restrict.2 hfinball.ne
  -- away from `l` there is no mass
  have hoff : σ (ball w R \ {l}) = 0 := by
    have ho : IsOpen (ball w R \ {l}) := isOpen_ball.sdiff isClosed_singleton
    have : IsFiniteMeasure (σ.restrict (ball w R \ {l})) :=
      isFiniteMeasure_restrict.2 ((measure_mono sdiff_subset).trans_lt hfinball).ne
    rw [← Measure.restrict_apply_self σ, ho.measure_eq_iSup_isCompact (σ.restrict _)]
    refine le_antisymm (iSup₂_le fun K hK ↦ iSup_le fun hKc ↦ ?_) zero_le
    obtain ⟨L, hL, hKL, hLo⟩ := exists_compact_between hKc ho hK
    obtain ⟨χ, c1, c0, -, c01⟩ := exists_continuous_one_zero_of_isCompact hKc
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hKL)
    have hts : tsupport χ ⊆ L := by
      refine closure_minimal (fun y hy ↦ interior_subset (s := L) ?_) hL.isClosed
      by_contra h'
      exact hy (c0 h')
    have htsb : tsupport χ ⊆ ball w R := hts.trans (hLo.trans sdiff_subset)
    have hχc : HasCompactSupport χ := hL.of_isClosed_subset (isClosed_tsupport _) hts
    have hχl : χ l = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ (hLo (hts h')).2 rfl
    have h1 := h χ χ.continuous hχc htsb
    rw [hχl, mul_zero] at h1
    have h2 : σ K ≤ ENNReal.ofReal (∫ y, χ y ∂σ) := by
      have hi : Integrable χ σ := χ.continuous.integrable_of_measure_tsupport_lt_top hχc
        ((measure_mono htsb).trans_lt hfinball)
      rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ (c01 x).1),
        ← setLIntegral_one]
      refine (setLIntegral_mono' hKc.measurableSet fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [c1 hx]
      simp
    rw [h1, ENNReal.ofReal_zero] at h2
    rw [Measure.restrict_apply hKc.measurableSet]
    exact (measure_mono inter_subset_left).trans h2
  by_cases hl : l ∈ ball w R
  swap
  · refine .inl (Measure.restrict_eq_zero.2 ?_)
    rwa [sdiff_singleton_eq_self hl] at hoff
  have hres : σ.restrict (ball w R) = σ.restrict {l} := by
    refine Measure.restrict_congr_set (ae_eq_set.2 ⟨hoff, ?_⟩)
    rw [sdiff_eq_empty.2 (singleton_subset_iff.2 hl), measure_empty]
  have hlfin : σ {l} < ∞ := (measure_mono (singleton_subset_iff.2 hl)).trans_lt hfinball
  have hmass : (σ {l}).toReal = c := by
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 isOpen_ball l hl
    obtain ⟨χ, hχ, hχc, hχs, hχl, -⟩ := exists_bump l (half_pos hr)
    have hts : tsupport χ ⊆ ball w R :=
      hχs.trans ((closedBall_subset_ball (half_lt_self hr)).trans hrsub)
    have h1 := h χ hχ hχc hts
    have h2 : ∫ y, χ y ∂σ = ∫ y in ball w R, χ y ∂σ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hts h')).symm
    rwa [h2, hres, integral_singleton, measureReal_def, hχl, smul_eq_mul, mul_one,
      mul_one] at h1
  rcases hc with rfl | rfl
  · refine .inl ?_
    rw [hres, Measure.restrict_eq_zero]
    exact ((ENNReal.toReal_eq_zero_iff _).1 hmass).resolve_right hlfin.ne
  · have h1 : σ {l} = 1 := (ENNReal.toReal_eq_one_iff _).1 hmass
    refine .inr ⟨?_, hl, h1⟩
    rw [hres, Measure.restrict_singleton, h1, one_smul]

/-- A vague limit of the counting measures of separated sets is, near each point of the disc,
zero or a point mass. -/
private theorem exists_ball_restrict_eq_zero_or_dirac {σ : Measure ℂ}
    (hσfin : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → σ K < ∞) (hsep : IsEventuallySeparated P)
    (hlim : VagueDisc (fun j ↦ Measure.count.restrict (P j)) σ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ R > 0, ball w R ⊆ ball 0 1 ∧
      (σ.restrict (ball w R) = 0 ∨ ∃ l, σ.restrict (ball w R) = Measure.dirac l ∧
        l ∈ ball w R ∧ σ {l} = 1) := by
  have hw1 := mem_ball_zero_iff.1 hw
  obtain ⟨s, h1, h2⟩ := exists_between hw1
  obtain ⟨δ, hδ, hev⟩ := hsep s h2
  set R := min (δ / 3) ((s - ‖w‖) / 2)
  have hR0 : 0 < R := lt_min (by positivity) (by linarith)
  have hRδ : R ≤ δ / 3 := min_le_left _ _
  have hRs : R ≤ (s - ‖w‖) / 2 := min_le_right _ _
  have hsub : closedBall w R ⊆ closedBall 0 s := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_add_norm_sub' y w]
  have hsubD : closedBall w R ⊆ ball 0 1 := hsub.trans (closedBall_subset_ball h2)
  have hballD : ball w R ⊆ ball 0 1 := ball_subset_closedBall.trans hsubD
  refine ⟨R, hR0, hballD, ?_⟩
  have hfinball : σ (ball w R) < ∞ := (measure_mono ball_subset_closedBall).trans_lt
    (hσfin _ hsubD (isCompact_closedBall _ _))
  have hzero : ∀ (χ : ℂ → ℝ), tsupport χ ⊆ ball w R → ∀ (A : Set ℂ),
      (∀ y ∈ A, y ∉ ball w R) → ∫ y, χ y ∂Measure.count.restrict A = 0 := fun χ hχ A hA ↦
    integral_count_restrict_eq_zero fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun h' ↦ hA y hy (hχ h')
  -- the integrals of the test functions of the small disc
  obtain ⟨c, l, hc, h⟩ : ∃ (c : ℝ) (l : ℂ), (c = 0 ∨ c = 1) ∧
      ∀ χ : ℂ → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ ball w R →
        ∫ y, χ y ∂σ = c * χ l := by
    by_cases hfreq : ∃ᶠ j in atTop, (P j ∩ ball w R).Nonempty
    swap
    · refine ⟨0, w, .inl rfl, fun χ hχ hχc hχs ↦ ?_⟩
      rw [zero_mul]
      refine tendsto_nhds_unique (hlim χ hχ hχc (hχs.trans hballD))
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [not_frequently.1 hfreq] with j hj
      exact (hzero χ hχs _ fun y hy h' ↦ hj ⟨y, hy, h'⟩).symm
    obtain ⟨m, hm, hmne⟩ := extraction_of_frequently_atTop hfreq
    choose y hy using hmne
    obtain ⟨l, -, m', hm', hyl⟩ := (isCompact_closedBall w R).tendsto_subseq
      fun j ↦ ball_subset_closedBall (hy j).2
    refine ⟨1, l, .inr rfl, fun χ hχ hχc hχs ↦ ?_⟩
    rw [one_mul]
    have hmm : Tendsto (fun j ↦ m (m' j)) atTop atTop := (hm.comp hm').tendsto_atTop
    refine tendsto_nhds_unique ((hlim χ hχ hχc (hχs.trans hballD)).comp hmm)
      (((hχ.tendsto l).comp hyl).congr' ?_)
    filter_upwards [hmm.eventually hev] with j hj
    set a := y (m' j)
    set A := P (m (m' j))
    have ha : a ∈ A ∩ ball w R := hy (m' j)
    have huniq : ∀ b ∈ A ∩ ball w R, b = a := by
      intro b hb
      by_contra hne
      have h1 := hj ⟨hb.1, hsub (ball_subset_closedBall hb.2)⟩
        ⟨ha.1, hsub (ball_subset_closedBall ha.2)⟩ hne
      have h2 := mem_ball.1 ha.2
      have h3 := mem_ball.1 hb.2
      linarith [dist_triangle_right b a w]
    have hsplit : χ a = ∫ z, χ z ∂Measure.count.restrict (A ∩ ball w R) := by
      have e : A ∩ ball w R = {a} :=
        subset_antisymm (fun b hb ↦ huniq b hb) (singleton_subset_iff.2 ha)
      rw [e, integral_count_restrict_eq_apply (measurableSet_singleton a) rfl
        fun z hz hne ↦ (hne hz).elim]
    change χ a = ∫ z, χ z ∂Measure.count.restrict A
    rw [hsplit, inter_comm, ← Measure.restrict_restrict measurableSet_ball,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        image_eq_zero_of_notMem_tsupport fun h' ↦ hz (hχs h')]
  exact (restrict_ball_eq_zero_or_dirac hfinball hc h).imp_right fun h' ↦ ⟨l, h'⟩

/-- A measure carried by the disc which is near each point zero or a point mass is the counting
measure of a set which is finite in the discs `‖z‖ ≤ s < 1`. -/
private theorem exists_eq_count_restrict {σ : Measure ℂ} (hσ0 : σ (ball 0 1)ᶜ = 0)
    (hloc : ∀ w ∈ ball (0 : ℂ) 1, ∃ R > 0, ball w R ⊆ ball 0 1 ∧
      (σ.restrict (ball w R) = 0 ∨ ∃ l, σ.restrict (ball w R) = Measure.dirac l ∧
        l ∈ ball w R ∧ σ {l} = 1)) :
    ∃ Q : Set ℂ, Q ⊆ ball 0 1 ∧ (∀ s < (1 : ℝ), (Q ∩ closedBall 0 s).Finite) ∧
      σ = Measure.count.restrict Q := by
  set Q : Set ℂ := {w | w ∈ ball (0 : ℂ) 1 ∧ σ {w} = 1}
  have hQball : ∀ w R : _, ball w R ⊆ ball (0 : ℂ) 1 →
      (σ.restrict (ball w R) = 0 ∨ ∃ l : ℂ, σ.restrict (ball w R) = Measure.dirac l ∧
        l ∈ ball w R ∧ σ {l} = 1) →
      (Q ∩ ball w R).Subsingleton ∧
        σ.restrict (ball w R) = Measure.count.restrict (Q ∩ ball w R) := by
    intro w R hD h
    have hsing : ∀ x ∈ ball w R, σ {x} = σ.restrict (ball w R) {x} := fun x hx ↦ by
      rw [Measure.restrict_apply (measurableSet_singleton x),
        inter_eq_self_of_subset_left (singleton_subset_iff.2 hx)]
    rcases h with h | ⟨l, h, hl, hl1⟩
    · have e : Q ∩ ball w R = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
        have h1 := hx.1.2
        rw [hsing x hx.2, h] at h1
        simp at h1
      rw [e, h]
      simp
    · have e : Q ∩ ball w R = {l} := by
        refine subset_antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 ⟨⟨hD hl, hl1⟩, hl⟩)
        by_contra hne
        have h1 := hx.1.2
        rw [hsing x hx.2, h, Measure.dirac_apply' _ (measurableSet_singleton x),
          indicator_of_notMem (show l ∉ ({x} : Set ℂ) from fun h' ↦
            hne (mem_singleton_iff.2 (mem_singleton_iff.1 h').symm))] at h1
        exact zero_ne_one h1
      rw [e, h, Measure.restrict_singleton, Measure.count_singleton, one_smul]
      exact ⟨subsingleton_singleton, rfl⟩
  choose! R hR0 hRD hRc using hloc
  have hfinQ : ∀ s < (1 : ℝ), (Q ∩ closedBall 0 s).Finite := by
    intro s hs
    obtain ⟨t, ht, htf, hcov⟩ := (isCompact_closedBall (0 : ℂ) s).elim_finite_subcover_image
      (b := closedBall (0 : ℂ) s) (c := fun w ↦ ball w (R w)) (fun _ _ ↦ isOpen_ball)
      fun x hx ↦ mem_biUnion hx (mem_ball_self (hR0 x (closedBall_subset_ball hs hx)))
    have h1 : (⋃ w ∈ t, Q ∩ ball w (R w)).Finite := htf.biUnion fun w hw ↦ by
      have hw1 := closedBall_subset_ball hs (ht hw)
      exact (hQball w (R w) (hRD w hw1) (hRc w hw1)).1.finite
    refine h1.subset fun x hx ↦ ?_
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (hcov hx.2)
    exact mem_iUnion₂.2 ⟨w, hw, hx.1, hxw⟩
  have hσQ : σ = Measure.count.restrict Q := by
    obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun w : ball (0 : ℂ) 1 ↦ ball (w : ℂ) (R w)) fun _ ↦ isOpen_ball
    have hU : ⋃ w ∈ T, ball (w : ℂ) (R w) = ball 0 1 := by
      rw [hTu]
      exact subset_antisymm (iUnion_subset fun w ↦ hRD w w.property)
        fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hR0 x hx)⟩
    have h1 : σ.restrict (ball 0 1) = (Measure.count.restrict Q).restrict (ball 0 1) := by
      rw [← hU, Measure.restrict_biUnion_congr hTc]
      intro w _
      rw [Measure.restrict_restrict measurableSet_ball, inter_comm]
      exact (hQball _ _ (hRD w w.property) (hRc w w.property)).2
    have h2 : σ.restrict (ball 0 1) = σ := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hσ0)
    rw [h2, Measure.restrict_restrict measurableSet_ball,
      inter_eq_self_of_subset_right fun x (hx : x ∈ Q) ↦ hx.1] at h1
    exact h1
  exact ⟨Q, fun x hx ↦ hx.1, hfinQ, hσQ⟩

/-- Compactness of separated sets: the counting measures of a subsequence converge vaguely to the
counting measure of a set which is finite in the discs `‖z‖ ≤ s < 1`. -/
theorem exists_subseq_vagueDisc_count (hfin : ∀ n, ∀ s < (1 : ℝ), (P n ∩ closedBall 0 s).Finite)
    (hsep : IsEventuallySeparated P) :
    ∃ (Q : Set ℂ) (k : ℕ → ℕ), StrictMono k ∧ Q ⊆ ball 0 1 ∧
      (∀ s < (1 : ℝ), (Q ∩ closedBall 0 s).Finite) ∧
      VagueDisc (fun j ↦ Measure.count.restrict (P (k j))) (Measure.count.restrict Q) := by
  classical
  have hmass : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K →
      ⨆ n, Measure.count.restrict (P n) K ≠ ∞ := by
    intro K hK hKc
    obtain ⟨s, hs, hKs⟩ : ∃ s < (1 : ℝ), K ⊆ closedBall 0 s := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, empty_subset _⟩
      · obtain ⟨x, hx, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
        exact ⟨‖x‖, mem_ball_zero_iff.1 (hK hx), fun y hy ↦ mem_closedBall_zero_iff.2 (hmax hy)⟩
    obtain ⟨δ, hδ, hev⟩ := hsep s hs
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
    obtain ⟨N, hN⟩ := exists_encard_le_of_pairwise (isCompact_closedBall (0 : ℂ) s) hδ
    have hle : ∀ n, Measure.count.restrict (P n) K ≤
        Measure.count (P n ∩ closedBall 0 s) := by
      intro n
      rw [Measure.restrict_apply hKc.measurableSet]
      exact measure_mono fun y hy ↦ ⟨hy.2, hKs hy.1⟩
    have hlt : (N : ℝ≥0∞) + ∑ n ∈ Finset.range n₀, Measure.count (P n ∩ closedBall 0 s) < ∞ :=
      ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top N, ENNReal.sum_lt_top.2 fun n _ ↦
        Measure.count_apply_lt_top.2 (hfin n s hs)⟩
    refine ((iSup_le fun n ↦ (hle n).trans ?_).trans_lt hlt).ne
    rcases lt_or_ge n n₀ with h | h
    · exact le_add_left (Finset.single_le_sum
        (f := fun n ↦ Measure.count (P n ∩ closedBall 0 s)) (fun _ _ ↦ zero_le)
        (Finset.mem_range.2 h))
    · have h1 := hN _ inter_subset_right (hn₀ n h)
      have h2 : (P n ∩ closedBall 0 s).Finite := finite_of_encard_le_coe h1
      refine le_add_right ?_
      rw [Measure.count_apply h2.measurableSet]
      exact_mod_cast h1
  obtain ⟨σ, k, hk, hσ0, hσfin, hlim⟩ := exists_subseq_vagueDisc _ hmass
  obtain ⟨Q, hQ, hfinQ, hσQ⟩ := exists_eq_count_restrict hσ0 fun w hw ↦
    exists_ball_restrict_eq_zero_or_dirac hσfin (hsep.comp hk.tendsto_atTop) hlim hw
  exact ⟨Q, k, hk, hQ, hfinQ, hσQ ▸ hlim⟩

end FRS
