/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Blaschke.Tools
public import FiniteRiemannSurfaces.Collar
public import FiniteRiemannSurfaces.Lemma3
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# The cover of a finite surface used for the periods (blueprint M06, part B)

The closure of `S` is covered by finitely many small chart balls in `S` and by one collar set
around each boundary curve, such that two balls that meet lie in a common chart ball in `S`.
-/

@[expose] public section

open Set Metric Filter Topology TauCeti
open scoped Manifold ComplexConjugate Uniformity

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The set `t < |ζ|` of the collar `i`; it contains the boundary curve if `t < 1`. -/
def FiniteSurface.outer (S : FiniteSurface X) (i : Fin S.numEnds) (t : ℝ) : Set X :=
  {x ∈ (S.collar i).source | t < ‖S.collar i x‖}

/-- The data of the cover: chart balls `B a`, the radius `t` of the collar sets, a radius `t'`
of slightly larger annuli, and branches `L a i` of the logarithm of the collar coordinate. -/
structure CollarCover (S : FiniteSurface X) where
  /-- The inner radius of the sets around the boundary curves. -/
  t : ℝ
  /-- The inner radius of the annuli that contain the balls which meet these sets. -/
  t' : ℝ
  /-- The annuli are inside the collars. -/
  inner_lt : ∀ i, S.inner i < t'
  /-- The annuli are larger than the sets around the curves. -/
  t'_lt : t' < t
  /-- The sets around the curves contain the boundary. -/
  t_lt : t < 1
  /-- The number of balls. -/
  m : ℕ
  /-- The balls. -/
  B : Fin m → Set X
  /-- The branches of the logarithm. -/
  L : Fin m → Fin S.numEnds → X → ℂ
  /-- A bound of the branches. -/
  M : ℝ
  /-- Each member is a chart ball. -/
  chartBall : ∀ a, IsChartBall (B a)
  /-- The balls are in `S`. -/
  subset : ∀ a, B a ⊆ S.carrier
  /-- The balls and the collar sets cover the closure of `S`. -/
  cover : closure S.carrier ⊆ (⋃ a, B a) ∪ ⋃ i, S.outer i t
  /-- A ball that meets a collar set is in the annulus. -/
  subset_funnel : ∀ a i, (B a ∩ S.outer i t).Nonempty → B a ⊆ S.funnel i t'
  /-- The branches are holomorphic. -/
  holo : ∀ a i, (B a ∩ S.outer i t).Nonempty → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (L a i) (B a)
  /-- They are logarithms of the collar coordinate. -/
  exp_eq : ∀ a i, (B a ∩ S.outer i t).Nonempty → ∀ x ∈ B a, Complex.exp (L a i x) = S.collar i x
  /-- They are bounded. -/
  norm_le : ∀ a i, (B a ∩ S.outer i t).Nonempty → ∀ x ∈ B a, ‖L a i x‖ ≤ M
  /-- Two balls that meet lie in a common chart ball in `S`. -/
  star : ∀ a b, (B a ∩ B b).Nonempty → ∃ D, IsChartBall D ∧ D ⊆ S.carrier ∧ B a ⊆ D ∧ B b ⊆ D
  /-- Two branches differ by an integral multiple of `2πi`. -/
  branch : ∀ a b i, (B a ∩ S.outer i t).Nonempty → (B b ∩ S.outer i t).Nonempty →
    (B a ∩ B b).Nonempty → ∃ k : ℤ, ∀ x ∈ B a ∩ B b,
      L a i x - L b i x = k * (2 * Real.pi * Complex.I)

/-- Every neighbourhood of a point contains a chart ball around it. -/
private theorem exists_isChartBall_subset [IsManifold 𝓘(ℂ) 1 X] {x : X} {N : Set X} (hN : IsOpen N)
    (hx : x ∈ N) : ∃ D, IsChartBall D ∧ x ∈ D ∧ D ⊆ N := by
  set e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' N) := e.isOpen_inter_preimage_symm hN
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hO (e x)
    ⟨e.map_source hxs, by rwa [mem_preimage, e.left_inv hxs]⟩
  refine ⟨e.symm '' ball (e x) δ, ⟨e, IsManifold.chart_mem_maximalAtlas x, e x, δ, hδ,
    fun z hz ↦ (hb hz).1, rfl⟩, ⟨e x, mem_ball_self hδ, e.left_inv hxs⟩, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact (hb hz).2

/-- A branch of the logarithm on a disc that stays in an annulus. -/
private theorem exists_log_ball {c : ℂ} {δ : ℝ} (hδ : δ < ‖c‖) (hc : c ≠ 0) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball c δ) ∧ (∀ z ∈ ball c δ, Complex.exp (l z) = z) ∧
      ∀ z ∈ ball c δ, |(l z).im| ≤ 2 * Real.pi := by
  have h1 : ∀ z ∈ ball c δ, z / c ∈ Complex.slitPlane := by
    intro z hz
    have h2 : ‖z / c - 1‖ < 1 := by
      rw [div_sub_one hc, norm_div, div_lt_one (norm_pos_iff.2 hc), ← dist_eq_norm]
      exact (mem_ball.1 hz).trans hδ
    simpa using Complex.mem_slitPlane_of_norm_lt_one h2
  refine ⟨fun z ↦ Complex.log c + Complex.log (z / c), fun z hz ↦ ?_, fun z hz ↦ ?_, fun z _ ↦ ?_⟩
  · exact (((differentiableAt_id.div_const c).clog (h1 z hz)).const_add _).differentiableWithinAt
  · have hz0 : z / c ≠ 0 := Complex.slitPlane_ne_zero (h1 z hz)
    rw [Complex.exp_add, Complex.exp_log hc, Complex.exp_log hz0, mul_div_cancel₀ _ hc]
  · rw [Complex.add_im, Complex.log_im, Complex.log_im, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (Complex.abs_arg_le_pi _) (Complex.abs_arg_le_pi _))

/-- The chart balls which are used to compare the data on the balls of the cover: they are in `S`,
and if they meet the set around a boundary curve they lie in the annulus and carry a bounded
branch of the logarithm. -/
private structure IsGoodBall (S : FiniteSurface X) (t t' : ℝ) (D : Set X) : Prop where
  /-- It is a chart ball. -/
  chartBall : IsChartBall D
  /-- It is in `S`. -/
  subset : D ⊆ S.carrier
  /-- The annulus and the branch of the logarithm at a boundary curve. -/
  end_ : ∀ i, (D ∩ S.outer i t).Nonempty → D ⊆ S.funnel i t' ∧
    ∃ l : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) l D ∧ (∀ x ∈ D, Complex.exp (l x) = S.collar i x) ∧
      ∀ x ∈ D, ‖l x‖ ≤ -Real.log t' + 2 * Real.pi

variable [IsManifold 𝓘(ℂ) 1 X]

/-- Each point of the core is in a good ball. -/
private theorem exists_isGoodBall [T2Space X] (S : FiniteSurface X) {t t' : ℝ}
    (ht' : ∀ i, S.inner i < t') (htt : t' < t) {x : X} (hx : x ∈ S.core t) :
    ∃ D, IsGoodBall S t t' D ∧ x ∈ D := by
  have ht'0 : 0 < t' := (S.inner_mem ⟨0, S.numEnds_pos⟩).1.trans (ht' _)
  have hinv : ∀ i, 1 < (S.inner i)⁻¹ := fun i ↦
    (one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2
  by_cases h : ∃ i, x ∈ (S.collar i).source ∧ t' < ‖S.collar i x‖
  · obtain ⟨i, hxs, hxt⟩ := h
    set e := S.collar i
    set c := e x
    have hc1 : ‖c‖ < 1 := (S.mem_carrier_iff i x hxs).1 hx.1
    have hc0 : c ≠ 0 := norm_pos_iff.1 (ht'0.trans hxt)
    set δ := min (‖c‖ - t') (1 - ‖c‖)
    have hδ : 0 < δ := lt_min (sub_pos.2 hxt) (sub_pos.2 hc1)
    have hann : ∀ z ∈ ball c δ, t' < ‖z‖ ∧ ‖z‖ < 1 := by
      intro z hz
      have h1 : |‖z‖ - ‖c‖| < δ :=
        (abs_norm_sub_norm_le z c).trans_lt (by rwa [← dist_eq_norm])
      rw [abs_lt] at h1
      have := min_le_left (‖c‖ - t') (1 - ‖c‖)
      have := min_le_right (‖c‖ - t') (1 - ‖c‖)
      constructor <;> linarith
    have htar : ball c δ ⊆ e.target := fun z hz ↦ by
      rw [S.collar_target]
      exact ⟨(ht' i).trans (hann z hz).1, (hann z hz).2.trans (hinv i)⟩
    have hmem : ∀ y ∈ e.symm '' ball c δ, y ∈ e.source ∧ e y ∈ ball c δ := by
      rintro y ⟨z, hz, rfl⟩
      exact ⟨e.map_target (htar hz), by rwa [e.right_inv (htar hz)]⟩
    have hfun : e.symm '' ball c δ ⊆ S.funnel i t' := fun y hy ↦
      ⟨(hmem y hy).1, hann _ (hmem y hy).2⟩
    have hD : IsChartBall (e.symm '' ball c δ) := ⟨e, S.collar_mem i, c, δ, hδ, htar, rfl⟩
    have hxD : x ∈ e.symm '' ball c δ := ⟨c, mem_ball_self hδ, e.left_inv hxs⟩
    refine ⟨_, ⟨hD, fun y hy ↦ ?_, fun j hj ↦ ?_⟩, hxD⟩
    · exact (S.mem_carrier_iff i y (hmem y hy).1).2 (hann _ (hmem y hy).2).2
    have hij : i = j := by
      by_contra hij
      obtain ⟨y, hyD, hyj⟩ := hj
      exact (S.disjoint_collar hij).ne_of_mem (hmem y hyD).1 hyj.1 rfl
    subst hij
    obtain ⟨l, hl, hexp, him⟩ := exists_log_ball (c := c) (δ := δ)
      ((min_le_left _ _).trans_lt (by linarith)) hc0
    refine ⟨hfun, l ∘ e, fun y hy ↦ ?_, fun y hy ↦ hexp _ (hmem y hy).2, fun y hy ↦ ?_⟩
    · have he' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y :=
        ((contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
          one_ne_zero).mdifferentiableAt (e.open_source.mem_nhds (hmem y hy).1)
      have hl' := (hl.differentiableAt (isOpen_ball.mem_nhds (hmem y hy).2)).mdifferentiableAt
      exact (hl'.comp y he').mdifferentiableWithinAt
    · have h1 := hann _ (hmem y hy).2
      have hre : (l (e y)).re = Real.log ‖e y‖ := by
        rw [← Real.log_exp (l (e y)).re, ← Complex.norm_exp, hexp _ (hmem y hy).2]
      have h2 : Real.log t' < Real.log ‖e y‖ := Real.log_lt_log ht'0 h1.1
      have h3 : Real.log ‖e y‖ < 0 := Real.log_neg (ht'0.trans h1.1) h1.2
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (him _ (hmem y hy).2))
      change |(l (e y)).re| ≤ _
      rw [hre, abs_of_neg h3]
      linarith
  · -- away from the ends
    set Q : Set X := ⋃ i, (S.collar i).symm '' {z : ℂ | t ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
    have hsub : ∀ i, {z : ℂ | t ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ⊆ (S.collar i).target := fun i z hz ↦ by
      rw [S.collar_target]
      exact ⟨(ht' i).trans (htt.trans_le hz.1), hz.2.trans_lt (hinv i)⟩
    have hQc : IsClosed Q := by
      refine (isCompact_iUnion fun i ↦ ?_).isClosed
      refine IsCompact.image_of_continuousOn ?_ ((S.collar i).continuousOn_symm.mono (hsub i))
      refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz ↦ by
        simpa using hz.2
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hQmem : ∀ i, ∀ y ∈ (S.collar i).source, t ≤ ‖S.collar i y‖ → ‖S.collar i y‖ ≤ 1 →
        y ∈ Q := fun i y hy h1 h2 ↦
      mem_iUnion.2 ⟨i, S.collar i y, ⟨h1, h2⟩, (S.collar i).left_inv hy⟩
    have hxQ : x ∉ Q := by
      intro hxQ
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hxQ
      refine h ⟨i, hzx ▸ (S.collar i).map_target (hsub i hz), ?_⟩
      rw [← hzx, (S.collar i).right_inv (hsub i hz)]
      exact htt.trans_le hz.1
    obtain ⟨D, hD, hxD, hDN⟩ := exists_isChartBall_subset
      (S.isOpen_carrier.inter hQc.isOpen_compl) ⟨hx.1, hxQ⟩
    refine ⟨D, ⟨hD, fun y hy ↦ (hDN hy).1, fun i hi ↦ ?_⟩, hxD⟩
    obtain ⟨y, hyD, hyi⟩ := hi
    have h1 := (S.mem_carrier_iff i y hyi.1).1 (hDN hyD).1
    exact ((hDN hyD).2 (hQmem i y hyi.1 hyi.2.le h1.le)).elim

/-- **The cover** (M06, part B). -/
theorem nonempty_collarCover [CompactSpace X] [T2Space X] (S : FiniteSurface X) :
    Nonempty (CollarCover S) := by
  classical
  have : Nonempty (Fin S.numEnds) := ⟨⟨0, S.numEnds_pos⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max S.inner
  set ρ := S.inner i₀
  have hρ1 : ρ < 1 := (S.inner_mem i₀).2
  set t' := ρ + (1 - ρ) / 3 with ht'def
  set t := ρ + 2 * (1 - ρ) / 3 with htdef
  have ht' : ∀ i, S.inner i < t' := fun i ↦ (hi₀ i).trans_lt (by rw [ht'def]; linarith)
  have htt : t' < t := by rw [ht'def, htdef]; linarith
  have ht1 : t < 1 := by rw [htdef]; linarith
  have hK : IsCompact (S.core t) := S.isCompact_core isClosed_closure.isCompact ht1
  -- a Lebesgue number for the good balls
  let : UniformSpace X := uniformSpaceOfCompactR1
  obtain ⟨V, hV, hVD⟩ := lebesgue_number_lemma
    (U := fun D : {D // IsGoodBall S t t' D} ↦ D.val) hK (fun D ↦ D.property.chartBall.isOpen)
    fun x hx ↦ by
      obtain ⟨D, hD, hxD⟩ := exists_isGoodBall S ht' htt hx
      exact mem_iUnion.2 ⟨⟨D, hD⟩, hxD⟩
  obtain ⟨W, hW, hWs, hWV⟩ := comp_comp_symm_mem_uniformity_sets hV
  have hsmall : ∀ y ∈ S.core t, ∃ E, IsChartBall E ∧ y ∈ E ∧ E ⊆ S.carrier ∧
      E ⊆ SetRel.ball W y := by
    intro y hy
    obtain ⟨N, hNW, hN, hyN⟩ := mem_nhds_iff.1 (SetRel.ball_mem_nhds y hW)
    obtain ⟨E, hE, hyE, hEN⟩ := exists_isChartBall_subset (hN.inter S.isOpen_carrier) ⟨hyN, hy.1⟩
    exact ⟨E, hE, hyE, fun z hz ↦ (hEN hz).2, fun z hz ↦ hNW (hEN hz).1⟩
  choose E hEc hyE hES hEW using hsmall
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' E fun y hy ↦ (hEc y hy).isOpen.mem_nhds (hyE y hy)
  set c : Fin s.card → S.core t := fun a ↦ (s.equivFin.symm a).val 
  set B : Fin s.card → Set X := fun a ↦ E (c a).val (c a).property with hB
  have hstar : ∀ a b, (B a ∩ B b).Nonempty → ∃ D, IsGoodBall S t t' D ∧ B a ⊆ D ∧ B b ⊆ D := by
    rintro a b ⟨p, hpa, hpb⟩
    obtain ⟨⟨D, hD⟩, hDV⟩ := hVD (c a).val (c a).property
    have hrefl : ∀ q, (q, q) ∈ W := fun q ↦ refl_mem_uniformity hW
    have h1 : (p, (c a).val) ∈ W := hEW (c a).val (c a).property hpa
    have h2 : (p, (c b).val) ∈ W := hEW (c b).val (c b).property hpb
    refine ⟨D, hD, fun q hq ↦ hDV (hWV ?_), fun q hq ↦ hDV (hWV ?_)⟩
    · have h3 : (q, (c a).val) ∈ W := hEW (c a).val (c a).property hq
      exact ⟨(c a).val, ⟨(c a).val, h3, hrefl _⟩, hrefl _⟩
    · have h3 : (q, (c b).val) ∈ W := hEW (c b).val (c b).property hq
      exact ⟨p, ⟨(c b).val, h3, hWs.symm _ _ h2⟩, h1⟩
  have hne' : ∀ a, (B a).Nonempty := fun a ↦ ⟨_, hyE (c a).val (c a).property⟩
  have hbr : ∀ a i, ∃ l : X → ℂ, (B a ∩ S.outer i t).Nonempty → B a ⊆ S.funnel i t' ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) l (B a) ∧ (∀ x ∈ B a, Complex.exp (l x) = S.collar i x) ∧
      ∀ x ∈ B a, ‖l x‖ ≤ -Real.log t' + 2 * Real.pi := by
    intro a i
    by_cases h : (B a ∩ S.outer i t).Nonempty
    swap
    · exact ⟨0, fun h' ↦ (h h').elim⟩
    obtain ⟨D, hD, haD, -⟩ := hstar a a (by simpa using hne' a)
    obtain ⟨hf, l, hl, hexp, hb⟩ := hD.end_ i (h.mono (inter_subset_inter_left _ haD))
    exact ⟨l, fun _ ↦ ⟨haD.trans hf, hl.mono haD, fun x hx ↦ hexp x (haD hx),
      fun x hx ↦ hb x (haD hx)⟩⟩
  choose L hL using hbr
  refine ⟨{
    t := t, t' := t', inner_lt := ht', t'_lt := htt, t_lt := ht1, m := s.card, B := B, L := L
    M := -Real.log t' + 2 * Real.pi
    chartBall := fun a ↦ hEc _ _
    subset := fun a ↦ hES _ _
    cover := ?_
    subset_funnel := fun a i h ↦ (hL a i h).1
    holo := fun a i h ↦ (hL a i h).2.1
    exp_eq := fun a i h ↦ (hL a i h).2.2.1
    norm_le := fun a i h ↦ (hL a i h).2.2.2
    star := fun a b h ↦ ?_
    branch := fun a b i ha hb hab ↦ ?_ }⟩
  · intro x hx
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · by_cases hxc : x ∈ S.core t
      · left
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hxc)
        refine mem_iUnion.2 ⟨s.equivFin ⟨y, hy⟩, ?_⟩
        have : c (s.equivFin ⟨y, hy⟩) = y := by simp [c]
        change x ∈ E (c _).val (c _).property
        convert hxy
      · right
        obtain ⟨i, hi⟩ := mem_iUnion.1 (by_contra fun h ↦ hxc ⟨hx, h⟩ : x ∈ ⋃ i, S.funnel i t)
        exact mem_iUnion.2 ⟨i, hi.1, hi.2.1⟩
    · right
      rw [S.frontier_eq] at hx
      obtain ⟨i, hi, h1⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, hi, show t < ‖S.collar i x‖ by rw [h1]; exact ht1⟩
  · obtain ⟨D, hD, haD, hbD⟩ := hstar a b h
    exact ⟨D, hD.chartBall, hD.subset, haD, hbD⟩
  · obtain ⟨D, hD, haD, hbD⟩ := hstar a b hab
    obtain ⟨-, l, hl, hexp, -⟩ := hD.end_ i (ha.mono (inter_subset_inter_left _ haD))
    have hconst : ∀ a, (B a ∩ S.outer i t).Nonempty → B a ⊆ D →
        ∃ k : ℤ, ∀ x ∈ B a, L a i x - l x = k * (2 * Real.pi * Complex.I) := by
      intro a ha haD
      refine exists_eq_int_mul_two_pi_I (hEc _ _).isPreconnected (hne' a)
        (((hL a i ha).2.1.continuousOn).sub (hl.continuousOn.mono haD)) fun x hx ↦
        Complex.exp_eq_one_iff.1 ?_
      rw [Complex.exp_sub, (hL a i ha).2.2.1 x hx, hexp x (haD hx), ← hexp x (haD hx),
        div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := hconst a ha haD
    obtain ⟨k', hk'⟩ := hconst b hb hbD
    refine ⟨k - k', fun x hx ↦ ?_⟩
    push_cast
    linear_combination hk x hx.1 - hk' x hx.2

end FRS
