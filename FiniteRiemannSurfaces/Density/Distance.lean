/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.DistanceTools

/-!
# Distances in the ends (blueprint M14, part A)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

section PartA
include hS hH

omit hS [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A point of a funnel is joined to a point outside it almost optimally through
the circle which bounds the funnel. -/
theorem exists_crossing (i : Fin S.numEnds) {s : ℝ} (hs : S.inner i < s) {p x : X}
    (hp : p ∈ S.funnel i s) (hx : x ∈ S.carrier \ S.funnel i s) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ (S.collar i).source, ‖S.collar i u‖ = s ∧ dS S p u + dS S u x ≤ dS S p x + ε := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := exists_path_sum_dS_le S hH
    (FiniteSurface.funnel_subset_carrier s hp)
    hx.1 hε
  obtain ⟨a, haI, han, hbefore, -⟩ := exists_first_exit S i hs h1 h2 (h3 ▸ hp)
    ⟨1, right_mem_Icc.2 zero_le_one, h4 ▸ hx.2⟩
  refine ⟨γ a, (hbefore a ⟨haI.1, le_rfl⟩).1, han, ?_⟩
  set t : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then a else 1 with ht
  have hmono : Monotone t := monotone_nat_of_le_succ fun k ↦ by
    rcases k with _ | _ | k <;> simp [ht, haI.1, haI.2]
  have h := h5 2 t hmono (by simp [ht]) (by simp [ht])
  simpa [ht, Finset.sum_range_succ, h3, h4] using h

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] hS in
/-- For two points of the same end the distance of the surface is that of the disc up to
a factor close to `1` and a bounded error. -/
theorem exists_dS_dd_comparison {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ C : ℝ, ∀ i, ∀ p ∈ S.funnel i s₀, ∀ q ∈ S.funnel i s₀,
      (1 - η) * dd (S.collar i p) (S.collar i q) - C ≤ dS S p q ∧
      dS S p q ≤ (1 + η) * dd (S.collar i p) (S.collar i q) + C := by
  obtain ⟨sN, hsN, h4⟩ := exists_dS_dd_comparison_small S hH hη
  obtain ⟨s, hs, hs1⟩ := exists_between (max_lt hsN h₁)
  obtain ⟨hsNs, hs₀s⟩ := max_lt_iff.1 hs
  have hη0 : 0 ≤ 1 + η := by linarith
  -- the diameters of the compact bands
  choose D hD0 hD using fun i ↦ exists_dS_le S hH (isCompact_collarBand S i (h₀ i) hs1.le)
    (collarBand_subset_carrier S i s₀ hs1)
  set D' := ∑ i, D i
  have hD'0 : 0 ≤ D' := Finset.sum_nonneg fun i _ ↦ hD0 i
  set E := 4 * Real.artanh s
  refine ⟨3 * D' + 4 * E + 2, fun i p hp q hq ↦ ?_⟩
  have hs0 : 0 < s := (S.inner_mem i).1.trans ((h₀ i).trans hs₀s)
  have hE0 : 0 ≤ E := mul_nonneg (by norm_num) (Real.artanh_nonneg hs0.le)
  have hDi : D i ≤ D' := Finset.single_le_sum (fun j _ ↦ hD0 j) (Finset.mem_univ i)
  have hsN' : S.inner i < max sN ((S.inner i + s₀) / 2) :=
    lt_max_of_lt_right (by linarith [h₀ i])
  have hsNs' : max sN ((S.inner i + s₀) / 2) < s :=
    max_lt hsNs (lt_trans (by linarith [h₀ i]) hs₀s)
  have hfun : ∀ x ∈ S.funnel i (max sN ((S.inner i + s₀) / 2)), x ∈ S.funnel i sN :=
    fun x hx ↦ ⟨hx.1, (le_max_left _ _).trans_lt hx.2.1, hx.2.2⟩
  have hmet := dS_metric S hH
  -- push the two points outwards to the circle of radius `s`
  have key : ∀ x ∈ S.funnel i s₀, ∃ y ∈ (S.collar i).source, s ≤ ‖S.collar i y‖ ∧
      ‖S.collar i y‖ < 1 ∧ dS S x y ≤ D' ∧ dd (S.collar i x) (S.collar i y) ≤ E := by
    intro x hx
    by_cases hxs : s ≤ ‖S.collar i x‖
    · exact ⟨x, hx.1, hxs, hx.2.2, (hmet.1 x).trans_le hD'0, (dd_self _).trans_le hE0⟩
    set z := S.collar i x
    have hz0 : 0 < ‖z‖ := ((S.inner_mem i).1.trans (h₀ i)).trans hx.2.1
    set w : ℂ := ((s / ‖z‖ : ℝ) : ℂ) * z with hw
    have hwn : ‖w‖ = s := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hz0.ne']
    have hwi : S.inner i < ‖w‖ := hwn ▸ (h₀ i).trans hs₀s
    obtain ⟨h1, h2⟩ := collar_symm_mem S i hwi (hwn.trans_le hs1.le)
    refine ⟨_, h1, by rw [h2, hwn], by rw [h2, hwn]; exact hs1, ?_, ?_⟩
    · refine (hD i x ⟨hx.1, hx.2.1.le, (not_le.1 hxs).le⟩ _ ⟨h1, ?_, ?_⟩).trans hDi
      · rw [h2, hwn]
        exact hs₀s.le
      · rw [h2, hwn]
    · rw [h2]
      exact dD_le_of_norm_le hs1 (not_le.1 hxs).le hwn.le
  obtain ⟨p', hp', hps, hp1, hpd, hpe⟩ := key p hp
  obtain ⟨q', hq', hqs, hq1, hqd, hqe⟩ := key q hq
  have hpS := FiniteSurface.funnel_subset_carrier s₀ hp
  have hqS := FiniteSurface.funnel_subset_carrier s₀ hq
  have hp'S : p' ∈ S.carrier := (S.mem_carrier_iff i _ hp').2 hp1
  have hq'S : q' ∈ S.carrier := (S.mem_carrier_iff i _ hq').2 hq1
  have hcirc : ∀ u v, u ∈ (S.collar i).source → v ∈ (S.collar i).source → ‖S.collar i u‖ = s →
      ‖S.collar i v‖ = s → dS S u v ≤ D' := fun u v hu hv hus hvs ↦
    (hD i u ⟨hu, hus ▸ hs₀s.le, hus.le⟩ v ⟨hv, hvs ▸ hs₀s.le, hvs.le⟩).trans hDi
  have hup := dS_le_funnel S hH i hη0 hsN' hsNs' (fun a ha b hb h ↦
    (h4 i a (hfun a ha) b (hfun b hb) (Or.inr h)).2) hcirc hD'0 hp' hq' hps hp1 hqs hq1
  have hlo : dd (S.collar i p') (S.collar i q') ≤ (1 + η) * (dS S p' q' + 1) + E :=
    dd_le_funnel S hH i hη0 hsN' hsNs' hs1 (fun a ha b hb h ↦
      (h4 i a (hfun a ha) b (hfun b hb) (Or.inl h)).1) hp' hq' hps hp1 hqs hq1
  have t1 := hmet.2.2.2 _ hpS _ hp'S _ hqS
  have t2 := hmet.2.2.2 _ hp'S _ hq'S _ hqS
  have t3 := hmet.2.2.2 _ hp'S _ hpS _ hq'S
  have t4 := hmet.2.2.2 _ hpS _ hqS _ hq'S
  rw [hmet.2.1 q' q] at t2
  rw [hmet.2.1 p' p] at t3
  have d1 := dD_triangle hp.2.2 hp1 hq.2.2
  have d2 := dD_triangle hp1 hq1 hq.2.2
  have d3 := dD_triangle hp1 hp.2.2 hq1
  have d4 := dD_triangle hp.2.2 hq.2.2 hq1
  rw [dd_symm (S.collar i q') (S.collar i q)] at d2
  rw [dd_symm (S.collar i p') (S.collar i p)] at d3
  have hdS := hmet.2.2.1 p' q'
  constructor
  · have h1 : (1 - η) * dd (S.collar i p) (S.collar i q)
        ≤ (1 - η) * (dd (S.collar i p') (S.collar i q') + 2 * E) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (1 - η) * dd (S.collar i p') (S.collar i q')
        ≤ (1 - η) * ((1 + η) * (dS S p' q' + 1) + E) :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have h3 : 0 ≤ η * η * (dS S p' q' + 1) :=
      mul_nonneg (mul_self_nonneg _) (by linarith)
    have h4 : 0 ≤ η * E := mul_nonneg hη.le hE0
    linarith
  · have h1 : (1 + η) * dd (S.collar i p') (S.collar i q')
        ≤ (1 + η) * (dd (S.collar i p) (S.collar i q) + 2 * E) :=
      mul_le_mul_of_nonneg_left (by linarith) hη0
    have h2 : (1 + η) * E ≤ 2 * E := mul_le_mul_of_nonneg_right (by linarith) hE0
    linarith

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] hS in
/-- The distance from a point outside an end to a point of it. -/
theorem exists_dS_comparison_of_notMem_funnel {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ C : ℝ, ∀ i, ∀ z ∈ S.carrier \ S.funnel i s₀, ∃ b ≥ (0 : ℝ), ∀ x ∈ S.funnel i s₀,
      b + (1 - η) * dd 0 (S.collar i x) - C ≤ dS S z x ∧
      dS S z x ≤ b + (1 + η) * dd 0 (S.collar i x) + C := by
  -- a smaller circle, so that `exists_dS_dd_comparison` applies to the points of the circle of
  -- radius `s₀`
  have hne : (Finset.univ : Finset (Fin S.numEnds)).Nonempty :=
    ⟨⟨0, S.numEnds_pos⟩, Finset.mem_univ _⟩
  obtain ⟨s₀', h₀', hs⟩ := exists_between
    ((Finset.sup'_lt_iff hne).2 fun i _ ↦ h₀ i : Finset.univ.sup' hne S.inner < s₀)
  have h₀'' : ∀ i, S.inner i < s₀' := fun i ↦
    (Finset.le_sup' S.inner (Finset.mem_univ i)).trans_lt h₀'
  obtain ⟨C, hC⟩ := exists_dS_dd_comparison S hH h₀'' (hs.trans h₁) hη hη'
  set e := 2 * Real.artanh s₀
  refine ⟨C + 2 * e + 1, fun i z hz ↦ ?_⟩
  have hs0 : 0 < s₀ := (S.inner_mem i).1.trans (h₀ i)
  have he0 : 0 ≤ e := mul_nonneg zero_le_two (Real.artanh_nonneg hs0.le)
  set Γ := collarBand S i s₀ s₀
  have hΓc : IsCompact Γ := isCompact_collarBand S i (h₀ i) h₁.le
  have hΓS : Γ ⊆ S.carrier := collarBand_subset_carrier S i s₀ h₁
  have hΓne : Γ.Nonempty := by
    have hn : ‖(s₀ : ℂ)‖ = s₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
    obtain ⟨h2, h3⟩ := collar_symm_mem S i (ζ := s₀) (by rw [hn]; exact h₀ i) (hn.le.trans h₁.le)
    refine ⟨_, h2, ?_⟩
    rw [h3, hn]
    exact ⟨le_rfl, le_rfl⟩
  have hcont : ContinuousOn (dS S z) Γ := by
    have h : ContinuousOn (fun x : X × X ↦ dS S x.1 x.2) (S.carrier ×ˢ S.carrier) :=
      (dS_finite_continuous_triangle S hH).2.1
    exact h.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hz.1, hΓS hx⟩
  obtain ⟨u₀, hu₀, hmin⟩ := hΓc.exists_isMinOn hΓne hcont
  have hmet := dS_metric S hH
  refine ⟨dS S z u₀, hmet.2.2.1 _ _, fun x hx ↦ ?_⟩
  have hxS := FiniteSurface.funnel_subset_carrier s₀ hx
  have hsub : ∀ y ∈ (S.collar i).source, ‖S.collar i y‖ = s₀ → y ∈ S.funnel i s₀' :=
    fun y hy h ↦ ⟨hy, hs.trans_eq h.symm, h.trans_lt h₁⟩
  have hx' : x ∈ S.funnel i s₀' := ⟨hx.1, hs.trans hx.2.1, hx.2.2⟩
  have he' : ∀ y, ‖S.collar i y‖ = s₀ → dd 0 (S.collar i y) = e := fun y hy ↦ by
    rw [dD_zero_left, hy]
  have hx1 : ‖S.collar i x‖ < 1 := hx.2.2
  have h01 : ‖(0 : ℂ)‖ < 1 := by simp
  constructor
  · obtain ⟨u, hu, huv, h⟩ := exists_crossing S hH i (h₀ i) hx hz one_pos
    have huΓ : u ∈ Γ := ⟨hu, huv.ge, huv.le⟩
    have huS := hΓS huΓ
    have h2 : dS S z u₀ ≤ dS S u z := (hmin huΓ).trans_eq (hmet.2.1 _ _)
    have h3 := (hC i u (hsub u hu huv) x hx').1
    rw [hmet.2.1 u x] at h3
    have h4 := dD_triangle h01 (huv.trans_lt h₁) hx1
    rw [he' u huv] at h4
    rw [hmet.2.1 x z] at h
    have h5 : (1 - η) * (dd 0 (S.collar i x) - e) ≤ (1 - η) * dd (S.collar i u) (S.collar i x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : 0 ≤ η * e := mul_nonneg hη.le he0
    linarith
  · have huΓ := hu₀
    have huv : ‖S.collar i u₀‖ = s₀ := le_antisymm huΓ.2.2 huΓ.2.1
    have huS := hΓS huΓ
    have h2 := hmet.2.2.2 _ hz.1 _ huS _ hxS
    have h3 := (hC i u₀ (hsub u₀ huΓ.1 huv) x hx').2
    have h4 := dD_triangle (huv.trans_lt h₁) h01 hx1
    rw [dd_symm (S.collar i u₀) 0, he' u₀ huv] at h4
    have h5 : (1 + η) * dd (S.collar i u₀) (S.collar i x) ≤ (1 + η) * (e + dd 0 (S.collar i x)) :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    have h6 : (1 + η) * e ≤ 2 * e := mul_le_mul_of_nonneg_right (by linarith) he0
    linarith

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] hS [IsManifold 𝓘(ℂ) 1 X] in
/-- Near the boundary the discs of a fixed radius of the surface are close to those of the
disc. -/
theorem exists_hypDisc_dd_comparison {R η : ℝ} (hR : 1 ≤ R) (hη : 0 < η) : ∃ s < (1 : ℝ), ∀ i,
    ∀ p ∈ S.funnel i s,
    (∀ w ∈ 𝔻, dd (S.collar i p) w < R / (1 + η) → w ∈ S.collar i ''
    ((S.collar i).source ∩ hypDisc S.carrier p R)) ∧
    ∀ q ∈ hypDisc S.carrier p R, q ∈ (S.collar i).source ∧ dd (S.collar i p) (S.collar i q) <
    (1 + η) * R := by
  have hne : (Finset.univ : Finset (Fin S.numEnds)).Nonempty :=
    ⟨⟨0, S.numEnds_pos⟩, Finset.mem_univ _⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  choose t ht h using fun i ↦ S.hypDisc_collar hH i hR0 hη (t₀ := 1 / 2) (by norm_num)
  refine ⟨Finset.univ.sup' hne t, (Finset.sup'_lt_iff hne).2 fun i _ ↦ (ht i).2,
    fun i p hp ↦ ?_⟩
  have hp' : p ∈ S.funnel i (t i) :=
    ⟨hp.1, (Finset.le_sup' t (Finset.mem_univ i)).trans_lt hp.2.1, hp.2.2⟩
  obtain ⟨h1, h2, h3, -⟩ := h i p hp' R ⟨hR0, le_rfl⟩
  have hsrc : (S.collar i).source ∩ hypDisc S.carrier p R = hypDisc S.carrier p R :=
    inter_eq_right.2 fun q hq ↦ (h1 hq).1
  refine ⟨fun w hw hwR ↦ ?_, fun q hq ↦ ⟨(h1 hq).1, (h3 ⟨q, hq, rfl⟩).2⟩⟩
  rw [hsrc]
  exact h2 ⟨mem_ball_zero_iff.1 hw, hwR⟩

omit [PreconnectedSpace X] in
/-- A uniformly separated set has a bounded number of points in the discs of a fixed radius. -/
private theorem exists_encard_le_of_separated {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) (a : ℝ) :
    ∃ N : ℕ, ∀ z ∈ S.carrier, (Λ ∩ hypDisc S.carrier z a).encard ≤ N := by
  obtain ⟨ε, hε, hdisj⟩ := hs
  set ρ := min ε 1
  have hρ0 : 0 < ρ := lt_min hε one_pos
  obtain ⟨A, hA⟩ := S.exists_isHypArea hS
  have hsmall : ∀ l, hypDisc S.carrier l ρ ⊆ hypDisc S.carrier l ε := fun l w hw ↦
    ⟨hw.1, hw.2.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  set a' := max a 0 + 1 with ha'
  have ha'0 : 0 < a' := by positivity
  obtain ⟨B₁, hB₁, h₁⟩ := exists_area_hypDisc_bounds S hS hH hA hρ0
  obtain ⟨B₂, -, h₂⟩ := exists_area_hypDisc_bounds S hS hH hA ha'0
  refine ⟨⌈B₁ * B₂⌉₊, fun z hz ↦ ?_⟩
  have key : ∀ F : Finset X, (F : Set X) ⊆ Λ ∩ hypDisc S.carrier z a →
      F.card ≤ ⌈B₁ * B₂⌉₊ := by
    intro F hF
    have hsub : ∀ l ∈ F, hypDisc S.carrier l ρ ⊆ hypDisc S.carrier z a' := by
      intro l hl w hw
      obtain ⟨-, -, hzl⟩ := hF hl
      refine ⟨hw.1, (hypEDist_triangle z l w).trans_lt ?_⟩
      rw [ha', ENNReal.ofReal_add (le_max_right _ _) zero_le_one]
      exact ENNReal.add_lt_add
        (hzl.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        (hw.2.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    have hd : (F : Set X).PairwiseDisjoint fun l ↦ hypDisc S.carrier l ρ := fun l hl l' hl' h ↦
      (hdisj (hF hl).1 (hF hl').1 h).mono (hsmall l) (hsmall l')
    have hsum : ∑ l ∈ F, A (hypDisc S.carrier l ρ) ≤ B₂ := by
      rw [← measure_biUnion_finset hd fun l _ ↦
        (isOpen_hypDisc S.isOpen_carrier hH l ρ).measurableSet]
      exact (measure_mono (iUnion₂_subset hsub)).trans (h₂ z hz).2
    have hlow : (F.card : ℝ≥0∞) * (B₁ : ℝ≥0∞)⁻¹ ≤ B₂ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun l hl ↦ ?_).trans hsum
      exact (h₁ l (hΛ (hF hl).1)).1
    have hB0 : (B₁ : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans_le hB₁).ne'
    have h : (F.card : ℝ≥0∞) ≤ B₁ * B₂ := by
      have := mul_le_mul_left hlow (B₁ : ℝ≥0∞)
      rwa [mul_assoc, ENNReal.inv_mul_cancel hB0 ENNReal.coe_ne_top, mul_one, mul_comm] at this
    have h' : (F.card : ℝ≥0) ≤ B₁ * B₂ := by exact_mod_cast h
    exact_mod_cast h'.trans (Nat.le_ceil _)
  by_contra h
  obtain ⟨t, ht, htc⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 h))
  have htf : t.Finite := finite_of_encard_eq_coe (k := ⌈B₁ * B₂⌉₊ + 1) (by simpa using htc)
  have h1 := key htf.toFinset (by simpa using ht)
  rw [htf.encard_eq_coe_toFinset_card] at htc
  have h2 : htf.toFinset.card = ⌈B₁ * B₂⌉₊ + 1 := by exact_mod_cast htc
  lia

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] hS in
/-- The points of a uniformly separated set are at a positive distance from each other. -/
private theorem exists_le_dS_of_separated {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) :
    ∃ ρ > (0 : ℝ), ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' → ρ ≤ dS S l l' := by
  obtain ⟨ε, hε, hdisj⟩ := hs
  set ρ := min ε 1
  have hρ0 : 0 < ρ := lt_min hε one_pos
  have hfin := (dS_finite_continuous_triangle S hH).1
  have hsmall : ∀ l, hypDisc S.carrier l ρ ⊆ hypDisc S.carrier l ε := fun l w hw ↦
    ⟨hw.1, hw.2.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  refine ⟨ρ, hρ0, ?_⟩
  intro l hl l' hl' h
  refine le_of_not_gt fun hlt ↦ ?_
  have h1 : l' ∈ hypDisc S.carrier l ρ := by
    refine ⟨hΛ hl', ?_⟩
    rw [← ENNReal.ofReal_toReal (hfin l (hΛ hl) l' (hΛ hl'))]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ0).2 hlt
  have h2 : l' ∈ hypDisc S.carrier l' ρ :=
    ⟨hΛ hl', by rw [hypEDist_self]; exact ENNReal.ofReal_pos.2 hρ0⟩
  exact disjoint_left.1 (hdisj hl hl' h) (hsmall _ h1) (hsmall _ h2)

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] hS in
/-- A set with a bounded number of points in the unit discs has finitely many points in every
compact subset of the surface. -/
private theorem finite_inter_of_encard_le {Λ K : Set X} {N : ℕ}
    (hN : ∀ z ∈ S.carrier, (Λ ∩ hypDisc S.carrier z 1).encard ≤ N) (hKS : K ⊆ S.carrier)
    (hK : IsCompact K) : (Λ ∩ K).Finite := by
  obtain ⟨T, hTK, hT, hcov⟩ := hK.elim_finite_subcover_image (b := K)
    (c := fun z ↦ hypDisc S.carrier z 1) (fun z _ ↦ isOpen_hypDisc S.isOpen_carrier hH z 1)
    fun z hz ↦ mem_iUnion₂.2 ⟨z, hz, hKS hz, by rw [hypEDist_self]; simp⟩
  refine (hT.biUnion fun z hz ↦ finite_of_encard_le_coe (hN z (hKS (hTK hz)))).subset ?_
  intro l hl
  obtain ⟨z, hz, h⟩ := mem_iUnion₂.1 (hcov hl.2)
  exact mem_iUnion₂.2 ⟨z, hz, hl.1, h⟩

omit hS hH [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A circle at hyperbolic distance at least `1` from the circle of radius `s`. -/
private theorem exists_radius_one_le_dd {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ s', s < s' ∧ s' < 1 ∧
      ∀ a b : ℂ, ‖a‖ ≤ s → s' ≤ ‖b‖ → ‖b‖ < 1 → 1 ≤ dd a b := by
  have hsm : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hs1⟩
  set s' := Real.tanh (Real.artanh s + 1) with hs'
  have hs'1 : s' < 1 := Real.tanh_lt_one _
  have has' : Real.artanh s' = Real.artanh s + 1 := Real.artanh_tanh _
  have hss' : s < s' := by
    have h : Real.tanh (Real.artanh s) = s := Real.tanh_artanh hsm
    refine h.symm.trans_lt ?_
    rw [hs', ← Real.artanh_lt_artanh_iff ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh, Real.artanh_tanh]
    exact lt_add_one _
  refine ⟨s', hss', hs'1, fun a b ha hb hb1 ↦ ?_⟩
  have h1 := dD_triangle (a := 0) (by simp) (ha.trans_lt hs1) hb1
  rw [dD_zero_left, dD_zero_left] at h1
  have h2 : Real.artanh ‖a‖ ≤ Real.artanh s :=
    Real.artanh_le_artanh (by linarith [norm_nonneg a]) hs1 ha
  have h3 : Real.artanh s' ≤ Real.artanh ‖b‖ :=
    Real.artanh_le_artanh (by linarith) hb1 hb
  linarith

omit hS hH [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Finitely many points of the disc are at a positive distance from each other. -/
private theorem exists_le_dd_of_finite {T : Set ℂ} (hTf : T.Finite) (hT1 : ∀ a ∈ T, ‖a‖ < 1) :
    ∃ δ > (0 : ℝ), ∀ a ∈ T, ∀ b ∈ T, a ≠ b → δ ≤ dd a b := by
  have hne : (insert 1 ((fun x : ℂ × ℂ ↦ dd x.1 x.2) '' (T.offDiag))).Finite :=
    (hTf.offDiag.image _).insert _
  obtain ⟨δ, hδ, hmin⟩ := exists_min_image _ id hne (insert_nonempty _ _)
  refine ⟨δ, ?_, fun a ha b hb h ↦
    hmin _ (mem_insert_of_mem _ ⟨(a, b), ⟨ha, hb, h⟩, rfl⟩)⟩
  rcases mem_insert_iff.1 hδ with rfl | ⟨⟨a, b⟩, ⟨ha, hb, h⟩, rfl⟩
  · exact one_pos
  refine (dD_nonneg a b).lt_of_ne fun h0 ↦ h ?_
  have h' : TauCeti.hyperbolicDist a b = 0 := by
    have : 2 * TauCeti.hyperbolicDist a b = 0 := h0.symm
    linarith
  exact (TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball (mem_ball_zero_iff.2 (hT1 a ha))
    (mem_ball_zero_iff.2 (hT1 b hb))).1 h'

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  hS hH in
/-- In one collar the images of a set whose points are apart, and finite in the compact sets, are
separated for the distance of the disc. -/
private theorem exists_le_dd_pts {Λ : Set X} {s₀ s sN ρ : ℝ} (i : Fin S.numEnds)
    (h₀ : S.inner i < s₀) (hs₀s : s₀ < s) (hsNs : sN < s) (hs1 : s < 1) (hρ0 : 0 < ρ)
    (h4 : ∀ i, ∀ p ∈ S.funnel i sN, ∀ q ∈ S.funnel i sN,
      (dS S p q ≤ 1 ∨ dd (S.collar i p) (S.collar i q) ≤ 1) →
        dd (S.collar i p) (S.collar i q) ≤ (1 + 1) * dS S p q ∧
        dS S p q ≤ (1 + 1) * dd (S.collar i p) (S.collar i q))
    (hsep : ∀ l ∈ Λ, ∀ l' ∈ Λ, l ≠ l' → ρ ≤ dS S l l')
    (hfinK : ∀ K ⊆ S.carrier, IsCompact K → (Λ ∩ K).Finite) :
    ∃ δ > (0 : ℝ), ∀ a ∈ S.pts i s₀ Λ, ∀ b ∈ S.pts i s₀ Λ, a ≠ b → δ ≤ dd a b := by
  have hs0 : 0 < s := (S.inner_mem i).1.trans (h₀.trans hs₀s)
  obtain ⟨s', hss', hs'1, hfar⟩ := exists_radius_one_le_dd hs0 hs1
  set T := S.collar i '' (Λ ∩ collarBand S i s₀ s')
  have hTf : T.Finite :=
    (hfinK _ (collarBand_subset_carrier S i s₀ hs'1)
      (isCompact_collarBand S i h₀ hs'1.le)).image _
  have hT1 : ∀ a ∈ T, ‖a‖ < 1 := by
    rintro _ ⟨l, hl, rfl⟩
    exact hl.2.2.2.trans_lt hs'1
  obtain ⟨δ, hδ0, hδ⟩ := exists_le_dd_of_finite hTf hT1
  refine ⟨min (min 1 (ρ / 2)) δ, lt_min (lt_min one_pos (by positivity)) hδ0, ?_⟩
  rintro _ ⟨l, ⟨hl, hlf⟩, rfl⟩ _ ⟨l', ⟨hl', hlf'⟩, rfl⟩ hne
  have hll : l ≠ l' := fun h ↦ hne (by rw [h])
  have hmemT : ∀ x ∈ Λ, x ∈ S.funnel i s₀ → ‖S.collar i x‖ ≤ s' → S.collar i x ∈ T :=
    fun x hx hxf h ↦ ⟨x, ⟨hx, hxf.1, hxf.2.1.le, h⟩, rfl⟩
  by_cases hboth : s < ‖S.collar i l‖ ∧ s < ‖S.collar i l'‖
  · refine (min_le_left _ _).trans ?_
    by_cases h1 : dd (S.collar i l) (S.collar i l') ≤ 1
    · have h := (h4 i l ⟨hlf.1, hsNs.trans hboth.1, hlf.2.2⟩ l'
        ⟨hlf'.1, hsNs.trans hboth.2, hlf'.2.2⟩ (Or.inr h1)).2
      have h' := hsep l hl l' hl' hll
      exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (not_le.1 h1).le
  · rw [not_and_or, not_lt, not_lt] at hboth
    rcases hboth with h | h
    · by_cases h' : s' ≤ ‖S.collar i l'‖
      · exact (min_le_left _ _).trans <| (min_le_left _ _).trans (hfar _ _ h h' hlf'.2.2)
      exact (min_le_right _ _).trans <| hδ _ (hmemT l hl hlf (h.trans hss'.le)) _
        (hmemT l' hl' hlf' (not_le.1 h').le) hne
    · by_cases h' : s' ≤ ‖S.collar i l‖
      · rw [dd_symm]
        exact (min_le_left _ _).trans <| (min_le_left _ _).trans (hfar _ _ h h' hlf.2.2)
      exact (min_le_right _ _).trans <| hδ _ (hmemT l hl hlf (not_le.1 h').le) _
        (hmemT l' hl' hlf' (h.trans hss'.le)) hne

omit [PreconnectedSpace X] in
/-- A uniformly separated set has a bounded number of points in the discs of a fixed
radius, and its images in the collars are separated for the distance of the disc. -/
theorem exists_card_le_and_separated {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hs : IsUniformlySeparated S.carrier Λ) :
    (∀ a : ℝ, ∃ N : ℕ, ∀ z ∈ S.carrier, (Λ ∩ hypDisc S.carrier z a).encard ≤ N) ∧
    ∀ s₀ < (1 : ℝ), (∀ i, S.inner i < s₀) → ∃ δ > (0 : ℝ), ∀ i, ∀ a ∈ S.pts i s₀ Λ,
    ∀ b ∈ S.pts i s₀ Λ,
      a ≠ b → δ ≤ dd a b := by
  have hcount := exists_encard_le_of_separated S hS hH hΛ hs
  refine ⟨hcount, fun s₀ hs₀ h₀ ↦ ?_⟩
  obtain ⟨ρ, hρ0, hsep⟩ := exists_le_dS_of_separated S hH hΛ hs
  obtain ⟨N, hN⟩ := hcount 1
  obtain ⟨sN, hsN, h4⟩ := exists_dS_dd_comparison_small S hH one_pos
  obtain ⟨s, hs, hs1⟩ := exists_between (max_lt hsN hs₀)
  obtain ⟨hsNs, hs₀s⟩ := max_lt_iff.1 hs
  have hi := fun i ↦ exists_le_dd_pts S i (h₀ i) hs₀s hsNs hs1 hρ0 h4 hsep
    fun K hKS hK ↦ finite_inter_of_encard_le S hH hN hKS hK
  choose δ hδ0 hδ using hi
  have hne : (Finset.univ : Finset (Fin S.numEnds)).Nonempty :=
    ⟨⟨0, S.numEnds_pos⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun i _ ↦ hδ0 i,
    fun i a ha b hb h ↦ (Finset.inf'_le δ (Finset.mem_univ i)).trans (hδ i a ha b hb h)⟩

end PartA

end FRS.Density
