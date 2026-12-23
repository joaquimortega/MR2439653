/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.Basic
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Distances in the ends: tools (blueprint M14, part A)

The distance of the disc, the bands of a collar, and the comparison of the distance of the surface
with that of the disc for two points of a funnel.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ### The distance `dd` of the disc -/

/-- The distance of the disc is nonnegative. -/
theorem dD_nonneg (a b : ℂ) : 0 ≤ dd a b :=
  mul_nonneg zero_le_two (TauCeti.hyperbolicDist_nonneg _ _)

/-- The triangle inequality in the disc. -/
theorem dD_triangle {a b c : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) :
    dd a c ≤ dd a b + dd b c := by
  rw [dd, dd, dd, ← mul_add]
  exact mul_le_mul_of_nonneg_left (TauCeti.hyperbolicDist_triangle (mem_ball_zero_iff.2 ha)
    (mem_ball_zero_iff.2 hc) (mem_ball_zero_iff.2 hb)) zero_le_two

/-- The distance from the origin. -/
theorem dD_zero_left (a : ℂ) : dd 0 a = 2 * Real.artanh ‖a‖ := by
  rw [dd, TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]

/-- Two points of the disc of modulus at most `s` are at bounded distance. -/
theorem dD_le_of_norm_le {a b : ℂ} {s : ℝ} (hs : s < 1) (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) :
    dd a b ≤ 4 * Real.artanh s := by
  have h : ∀ c : ℂ, ‖c‖ ≤ s → dd 0 c ≤ 2 * Real.artanh s := fun c hc ↦ by
    rw [dD_zero_left]
    exact mul_le_mul_of_nonneg_left
      (Real.artanh_le_artanh (by linarith [norm_nonneg c]) hs hc) zero_le_two
  have h1 := dD_triangle (b := 0) (ha.trans_lt hs) (by simp) (hb.trans_lt hs)
  rw [dd_symm a 0] at h1
  linarith [h a ha, h b hb]

/-- A chain inequality for a function which satisfies the triangle inequality on a set. -/
theorem le_sum_chain {α : Type*} {D : α → α → ℝ} {Q : Set α}
    (h0 : ∀ a ∈ Q, D a a ≤ 0) (htri : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, D a c ≤ D a b + D b c)
    {f : ℕ → α} {n : ℕ} (hf : ∀ k ≤ n, f k ∈ Q) :
    D (f 0) (f n) ≤ ∑ k ∈ Finset.range n, D (f k) (f (k + 1)) := by
  induction n with
  | zero => simpa using h0 _ (hf 0 le_rfl)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (htri _ (hf 0 (Nat.zero_le _)) _ (hf n n.le_succ) _ (hf _ le_rfl)).trans
      (add_le_add_left (ih fun k hk ↦ hf k (hk.trans n.le_succ)) _)

/-! ### Funnels and bands of a collar -/

variable (S : FiniteSurface X)

/-- The closed band `a ≤ |ζ| ≤ b` of the collar `i`. -/
def collarBand (i : Fin S.numEnds) (a b : ℝ) : Set X :=
  {x ∈ (S.collar i).source | a ≤ ‖S.collar i x‖ ∧ ‖S.collar i x‖ ≤ b}

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- A point of the annulus of a collar. -/
theorem collar_symm_mem (i : Fin S.numEnds) {ζ : ℂ} (h1 : S.inner i < ‖ζ‖)
    (h2 : ‖ζ‖ ≤ 1) :
    (S.collar i).symm ζ ∈ (S.collar i).source ∧ S.collar i ((S.collar i).symm ζ) = ζ := by
  have hi := S.inner_mem i
  have h : ζ ∈ (S.collar i).target := by
    rw [S.collar_target i]
    exact ⟨h1, h2.trans_lt ((one_lt_inv₀ hi.1).2 hi.2)⟩
  exact ⟨(S.collar i).map_target h, (S.collar i).right_inv h⟩

omit [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] in
/-- The closed bands are compact. -/
theorem isCompact_collarBand (i : Fin S.numEnds) {a b : ℝ} (ha : S.inner i < a) (hb : b ≤ 1) :
    IsCompact (collarBand S i a b) := by
  set K : Set ℂ := {ζ | a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ b}
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun ζ hζ ↦ ?_
    simpa using hζ.2
  have hKt : K ⊆ (S.collar i).target := fun ζ hζ ↦ by
    rw [S.collar_target i]
    have hi := S.inner_mem i
    exact ⟨ha.trans_le hζ.1, (hζ.2.trans hb).trans_lt ((one_lt_inv₀ hi.1).2 hi.2)⟩
  have : collarBand S i a b = (S.collar i).symm '' K := by
    ext x
    constructor
    · exact fun hx ↦ ⟨S.collar i x, hx.2, (S.collar i).left_inv hx.1⟩
    · rintro ⟨ζ, hζ, rfl⟩
      refine ⟨(S.collar i).map_target (hKt hζ), ?_⟩
      rw [(S.collar i).right_inv (hKt hζ)]
      exact hζ
  rw [this]
  exact hKc.image_of_continuousOn ((S.collar i).continuousOn_symm.mono hKt)

omit [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] in
/-- A band `a ≤ |ζ| ≤ b` with `b < 1` lies in the surface. -/
theorem collarBand_subset_carrier (i : Fin S.numEnds) (a : ℝ) {b : ℝ} (hb : b < 1) :
    collarBand S i a b ⊆ S.carrier :=
  fun x hx ↦ (S.mem_carrier_iff i x hx.1).2 (hx.2.2.trans_lt hb)

omit [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A path in the surface which starts in a funnel and leaves it reaches the circle which bounds
the funnel, at a first time. -/
theorem exists_first_exit (i : Fin S.numEnds) {s : ℝ} (hs : S.inner i < s) {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) S.carrier) (h0 : γ 0 ∈ S.funnel i s)
    (h1 : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∉ S.funnel i s) :
    ∃ a ∈ Icc (0 : ℝ) 1, ‖S.collar i (γ a)‖ = s ∧
      (∀ t ∈ Icc 0 a, γ t ∈ (S.collar i).source ∧ s ≤ ‖S.collar i (γ t)‖) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ S.funnel i s → a ≤ t := by
  set K := Icc (0 : ℝ) 1 ∩ γ ⁻¹' (S.funnel i s)ᶜ
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc (FiniteSurface.isOpen_funnel s).isClosed_compl)
    inter_subset_left
  have hKne : K.Nonempty := h1
  obtain ⟨haI, haf⟩ := hKc.sInf_mem hKne
  set a := sInf K
  have ha0 : 0 < a := haI.1.lt_of_ne fun h ↦ haf (h ▸ h0)
  have hbefore : Ico 0 a ⊆ Icc (0 : ℝ) 1 ∩ γ ⁻¹' collarBand S i s 1 := fun t ht ↦ by
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans haI.2⟩
    have htf : γ t ∈ S.funnel i s := by
      by_contra h
      exact (csInf_le hKc.bddBelow ⟨htI, h⟩).not_gt ht.2
    exact ⟨htI, htf.1, htf.2.1.le, htf.2.2.le⟩
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' collarBand S i s 1) :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_collarBand S i hs le_rfl).isClosed
  have hall : Icc 0 a ⊆ Icc (0 : ℝ) 1 ∩ γ ⁻¹' collarBand S i s 1 := by
    rw [← closure_Ico ha0.ne]
    exact hclosed.closure_subset_iff.2 hbefore
  have hb := (hall ⟨haI.1, le_rfl⟩).2
  refine ⟨a, haI, ?_, fun t ht ↦ ⟨(hall ht).2.1, (hall ht).2.2.1⟩,
    fun t ht htf ↦ csInf_le hKc.bddBelow ⟨ht, htf⟩⟩
  have hlt : ‖S.collar i (γ a)‖ < 1 := (S.mem_carrier_iff i _ hb.1).1 (hm haI)
  exact le_antisymm (not_lt.1 fun h ↦ haf ⟨hb.1, h, hlt⟩) hb.2.1

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The properties of the real distance `dS` on the surface. -/
theorem dS_metric (hH : HasFunction (closure S.carrier)) :
    (∀ p, dS S p p = 0) ∧ (∀ p q, dS S p q = dS S q p) ∧ (∀ p q, 0 ≤ dS S p q) ∧
      ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, ∀ x ∈ S.carrier, dS S p x ≤ dS S p q + dS S q x := by
  refine ⟨fun p ↦ by simp [dS, hypEDist_self], fun p q ↦ by rw [dS, dS, hypEDist_comm],
    fun p q ↦ ENNReal.toReal_nonneg, fun p hp q hq x hx ↦ ?_⟩
  have hfin := (dS_finite_continuous_triangle S hH).1
  rw [dS, dS, dS, ← ENNReal.toReal_add (hfin p hp q hq) (hfin q hq x hx)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin p hp q hq, hfin q hq x hx⟩)
    (hypEDist_triangle p q x)

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The distance is bounded on the pairs of points of a compact subset of the surface. -/
theorem exists_dS_le (hH : HasFunction (closure S.carrier)) {K : Set X} (hK : IsCompact K)
    (hKS : K ⊆ S.carrier) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ K, ∀ y ∈ K, dS S x y ≤ D := by
  have hc : ContinuousOn (fun x : X × X ↦ dS S x.1 x.2) (K ×ˢ K) :=
    (dS_finite_continuous_triangle S hH).2.1.mono (prod_mono hKS hKS)
  obtain ⟨D, hD⟩ := (hK.prod hK).bddAbove_image hc
  exact ⟨max D 0, le_max_right _ _, fun x hx y hy ↦
    (hD ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans (le_max_left _ _)⟩

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A path of the annulus which is `1`-Lipschitz for the distance of the disc gives a bound of the
distance of the surface, when the ratio of the two distances is controlled at small scales. -/
theorem dS_le_of_path (hH : HasFunction (closure S.carrier)) (i : Fin S.numEnds)
    {η sN : ℝ} (hη : 0 ≤ 1 + η) (hsN : S.inner i < sN)
    (h4 : ∀ p ∈ S.funnel i sN, ∀ q ∈ S.funnel i sN, dd (S.collar i p) (S.collar i q) ≤ 1 →
      dS S p q ≤ (1 + η) * dd (S.collar i p) (S.collar i q))
    {σ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hσ : ∀ t ∈ Icc a b, sN < ‖σ t‖ ∧ ‖σ t‖ < 1)
    (hlip : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, dd (σ t) (σ t') ≤ |t - t'|) :
    dS S ((S.collar i).symm (σ a)) ((S.collar i).symm (σ b)) ≤ (1 + η) * (b - a) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b - a < n := exists_nat_gt _
  have hn0 : (0 : ℝ) < n := (sub_nonneg.2 hab).trans_lt hn
  set c : ℕ → ℝ := fun k ↦ a + (b - a) * (k / n) with hc
  have hcI : ∀ k ≤ n, c k ∈ Icc a b := fun k hk ↦ by
    have h1 : (k : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hk)
    have h2 : (0 : ℝ) ≤ k / n := by positivity
    have h3 := mul_le_of_le_one_right (sub_nonneg.2 hab) h1
    have h4 := mul_nonneg (sub_nonneg.2 hab) h2
    constructor <;> simp only [hc] <;> linarith
  set f : ℕ → X := fun k ↦ (S.collar i).symm (σ (c k)) with hf
  have hmem : ∀ k ≤ n, f k ∈ S.funnel i sN ∧ S.collar i (f k) = σ (c k) := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := hσ _ (hcI k hk)
    obtain ⟨h3, h5⟩ := collar_symm_mem S i (hsN.trans h1) h2.le
    refine ⟨⟨h3, ?_⟩, h5⟩
    simp only [hf]
    rw [h5]
    exact ⟨h1, h2⟩
  have hmet := dS_metric S hH
  have hstep : ∀ k ∈ Finset.range n, dS S (f k) (f (k + 1)) ≤ (1 + η) * ((b - a) / n) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hd : dd (σ (c k)) (σ (c (k + 1))) ≤ (b - a) / n := by
      refine (hlip _ (hcI k hk.le) _ (hcI (k + 1) hk)).trans_eq ?_
      have : c k - c (k + 1) = -((b - a) / n) := by
        simp only [hc, Nat.cast_add, Nat.cast_one]
        ring
      rw [this, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.2 hab) hn0.le)]
    have h := h4 _ (hmem k hk.le).1 _ (hmem (k + 1) hk).1
    rw [(hmem k hk.le).2, (hmem (k + 1) hk).2] at h
    exact (h (hd.trans ((div_le_one hn0).2 hn.le))).trans (mul_le_mul_of_nonneg_left hd hη)
  have h := le_sum_chain (D := dS S) (Q := S.carrier) (fun p _ ↦ (hmet.1 p).le) hmet.2.2.2
    (f := f) (n := n) fun k hk ↦ FiniteSurface.funnel_subset_carrier sN (hmem k hk).1
  have h0 : c 0 = a := by simp [hc]
  have h1 : c n = b := by simp [hc, div_self hn0.ne']
  refine (le_of_eq (by simp only [hf, h0, h1])).trans (h.trans ?_)
  refine (Finset.sum_le_sum hstep).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- A path of a funnel, cut into pieces of length at most `1`, gives a bound of the distance of
the disc between the images of its ends. -/
theorem dd_le_of_path (i : Fin S.numEnds) {η sN δ : ℝ}
    (h4 : ∀ p ∈ S.funnel i sN, ∀ q ∈ S.funnel i sN, dS S p q ≤ 1 →
      dd (S.collar i p) (S.collar i q) ≤ (1 + η) * dS S p q)
    {γ : ℝ → X} (hδ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, |t - t'| < δ →
      dS S (γ t) (γ t') ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hγ : ∀ t ∈ Icc a b, γ t ∈ S.funnel i sN)
    {n : ℕ} (hn : 0 < n) (hnδ : 1 / (n : ℝ) < δ) :
    dd (S.collar i (γ a)) (S.collar i (γ b))
      ≤ (1 + η) * ∑ k ∈ Finset.range n,
          dS S (γ (a + (b - a) * (k / n))) (γ (a + (b - a) * ((k + 1 : ℕ) / n))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set c : ℕ → ℝ := fun k ↦ a + (b - a) * (k / n) with hc
  have hcI : ∀ k ≤ n, c k ∈ Icc a b := fun k hk ↦ by
    have h1 : (k : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hk)
    have h2 : (0 : ℝ) ≤ k / n := by positivity
    have h3 := mul_le_of_le_one_right (sub_nonneg.2 hab) h1
    have h4 := mul_nonneg (sub_nonneg.2 hab) h2
    constructor <;> simp only [hc] <;> linarith
  have h01 : ∀ k ≤ n, c k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨ha.trans (hcI k hk).1, (hcI k hk).2.trans hb⟩
  have h := le_sum_chain (D := dd) (Q := {z : ℂ | ‖z‖ < 1}) (fun z _ ↦ (dd_self z).le)
    (fun x hx y hy z hz ↦ dD_triangle hx hy hz) (f := fun k ↦ S.collar i (γ (c k))) (n := n)
    fun k hk ↦ (hγ _ (hcI k hk)).2.2
  have h0 : c 0 = a := by simp [hc]
  have h1 : c n = b := by simp [hc, div_self hn0.ne']
  rw [h0, h1] at h
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  refine h4 _ (hγ _ (hcI k hk.le)) _ (hγ _ (hcI (k + 1) hk)) ?_
  refine hδ _ (h01 k hk.le) _ (h01 (k + 1) hk) (lt_of_le_of_lt ?_ hnδ)
  have : c k - c (k + 1) = -((b - a) / n) := by
    simp only [hc, Nat.cast_add, Nat.cast_one]
    ring
  rw [this, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.2 hab) hn0.le)]
  gcongr
  linarith

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Upper bound of the distance between two points of a funnel close to the boundary. -/
theorem dS_le_funnel (hH : HasFunction (closure S.carrier)) (i : Fin S.numEnds)
    {η sN s D : ℝ} (hη : 0 ≤ 1 + η) (hsN : S.inner i < sN) (hs : sN < s)
    (h4 : ∀ p ∈ S.funnel i sN, ∀ q ∈ S.funnel i sN, dd (S.collar i p) (S.collar i q) ≤ 1 →
      dS S p q ≤ (1 + η) * dd (S.collar i p) (S.collar i q))
    (hD : ∀ u v, u ∈ (S.collar i).source → v ∈ (S.collar i).source → ‖S.collar i u‖ = s →
      ‖S.collar i v‖ = s → dS S u v ≤ D) (hD0 : 0 ≤ D)
    {p q : X} (hp : p ∈ (S.collar i).source) (hq : q ∈ (S.collar i).source)
    (hp1 : s ≤ ‖S.collar i p‖) (hp2 : ‖S.collar i p‖ < 1) (hq1 : s ≤ ‖S.collar i q‖)
    (hq2 : ‖S.collar i q‖ < 1) :
    dS S p q ≤ (1 + η) * (dd (S.collar i p) (S.collar i q) + 1) + D := by
  set z := S.collar i p
  set w := S.collar i q
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hp2
  have hdist : hypEDist (ball (0 : ℂ) 1) z w < ENNReal.ofReal (dd z w + 1) := by
    rw [hypEDist_ball_zero_one hp2 hq2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [dD_nonneg z w])).2
      (lt_add_one (dd z w))
  obtain ⟨L, hL, σ, h1, h2, h3, h5, h6⟩ := exists_almost_geodesic hzb hdist
  have hlip : ∀ t ∈ Icc 0 L, ∀ t' ∈ Icc 0 L, dd (σ t) (σ t') ≤ |t - t'| := fun t ht t' ht' ↦ by
    have h := h6 t ht t' ht'
    rw [hypEDist_ball_zero_one (mem_ball_zero_iff.1 (h2 ht))
      (mem_ball_zero_iff.1 (h2 ht'))] at h
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 h
  have hmet := dS_metric S hH
  have hpz : (S.collar i).symm (σ 0) = p := by rw [h3]; exact (S.collar i).left_inv hp
  have hqw : (S.collar i).symm (σ L) = q := by rw [h5]; exact (S.collar i).left_inv hq
  have hLd : (1 + η) * L ≤ (1 + η) * (dd z w + 1) := mul_le_mul_of_nonneg_left hL.2.le hη
  -- the pieces of the path which stay in the annulus
  have hpiece : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L → (∀ t ∈ Icc a b, s ≤ ‖σ t‖) →
      dS S ((S.collar i).symm (σ a)) ((S.collar i).symm (σ b)) ≤ (1 + η) * (b - a) := by
    intro a b ha hab hb h
    have hsub : Icc a b ⊆ Icc 0 L := Icc_subset_Icc ha hb
    exact dS_le_of_path S hH i hη hsN h4 hab
      (fun t ht ↦ ⟨hs.trans_le (h t ht), mem_ball_zero_iff.1 (h2 (hsub ht))⟩)
      fun t ht t' ht' ↦ hlip t (hsub ht) t' (hsub ht')
  by_cases hstay : ∀ t ∈ Icc 0 L, s ≤ ‖σ t‖
  · have h := hpiece 0 L le_rfl hL.1 le_rfl hstay
    rw [hpz, hqw, sub_zero] at h
    linarith
  push Not at hstay
  obtain ⟨t₀, ht₀, ht₀s⟩ := hstay
  have hn : ContinuousOn (fun t ↦ ‖σ t‖) (Icc 0 L) := h1.norm
  set T := Icc 0 L ∩ (fun t ↦ ‖σ t‖) ⁻¹' Iic s
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hTne : T.Nonempty := ⟨t₀, ht₀, ht₀s.le⟩
  obtain ⟨haI, has⟩ := hTc.sInf_mem hTne
  obtain ⟨hbI, hbs⟩ := hTc.sSup_mem hTne
  set a := sInf T
  set b := sSup T
  have hab : a ≤ b := csInf_le_csSup hTne hTc.bddBelow hTc.bddAbove
  have h0s : s ≤ ‖σ 0‖ := by rw [h3]; exact hp1
  have hLs : s ≤ ‖σ L‖ := by rw [h5]; exact hq1
  have haeq : ‖σ a‖ = s := by
    refine le_antisymm has (not_lt.1 fun h ↦ ?_)
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc' haI.1 (hn.mono (Icc_subset_Icc_right haI.2))
      ⟨h.le, h0s⟩
    have htT : t ∈ T := ⟨⟨ht.1, ht.2.trans haI.2⟩, hts.le⟩
    have : t = a := le_antisymm ht.2 (csInf_le hTc.bddBelow htT)
    rw [this] at hts
    exact h.ne hts
  have hbeq : ‖σ b‖ = s := by
    refine le_antisymm hbs (not_lt.1 fun h ↦ ?_)
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hbI.2 (hn.mono (Icc_subset_Icc_left hbI.1))
      ⟨h.le, hLs⟩
    have htT : t ∈ T := ⟨⟨hbI.1.trans ht.1, ht.2⟩, hts.le⟩
    have : t = b := le_antisymm (le_csSup hTc.bddAbove htT) ht.1
    rw [this] at hts
    exact h.ne hts
  have hfirst : ∀ t ∈ Icc 0 a, s ≤ ‖σ t‖ := fun t ht ↦ by
    rcases ht.2.eq_or_lt with h | h
    · rw [h, haeq]
    · refine le_of_not_ge fun hle ↦ h.not_ge ?_
      exact csInf_le hTc.bddBelow ⟨⟨ht.1, ht.2.trans haI.2⟩, hle⟩
  have hlast : ∀ t ∈ Icc b L, s ≤ ‖σ t‖ := fun t ht ↦ by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hbeq]
    · refine le_of_not_ge fun hle ↦ h.not_ge ?_
      exact le_csSup hTc.bddAbove ⟨⟨hbI.1.trans ht.1, ht.2⟩, hle⟩
  have hcirc : ∀ t ∈ Icc 0 L, ‖σ t‖ = s → (S.collar i).symm (σ t) ∈ (S.collar i).source ∧
      S.collar i ((S.collar i).symm (σ t)) = σ t ∧ (S.collar i).symm (σ t) ∈ S.carrier := by
    intro t ht hts
    have hlt : ‖σ t‖ < 1 := mem_ball_zero_iff.1 (h2 ht)
    obtain ⟨h7, h8⟩ := collar_symm_mem S i (hsN.trans (hs.trans_le hts.ge)) hlt.le
    exact ⟨h7, h8, (S.mem_carrier_iff i _ h7).2 (by rw [h8]; exact hlt)⟩
  obtain ⟨hu, huz, huS⟩ := hcirc a haI haeq
  obtain ⟨hv, hvz, hvS⟩ := hcirc b hbI hbeq
  have hpS : p ∈ S.carrier := (S.mem_carrier_iff i _ hp).2 hp2
  have hqS : q ∈ S.carrier := (S.mem_carrier_iff i _ hq).2 hq2
  have huv := hD _ _ hu hv (by rw [huz, haeq]) (by rw [hvz, hbeq])
  have h01 := hpiece 0 a le_rfl haI.1 haI.2 hfirst
  have h02 := hpiece b L hbI.1 hbI.2 le_rfl hlast
  rw [hpz, sub_zero] at h01
  rw [hqw] at h02
  have ht1 := hmet.2.2.2 _ hpS _ huS _ hqS
  have ht2 := hmet.2.2.2 _ huS _ hvS _ hqS
  have : (1 + η) * a + (1 + η) * (L - b) ≤ (1 + η) * L := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hη
  linarith

/-- If all the sums of `d` over the partitions of `[0, 1]` are at most `M`, then so is the sum of
the sums over `m` equal pieces of `[0, a]` and of `[b, 1]`. -/
private theorem sum_two_pieces_le {d : ℝ → ℝ → ℝ} (hd : ∀ s t, 0 ≤ d s t) {M : ℝ}
    (h6 : ∀ (n : ℕ) (τ : ℕ → ℝ), Monotone τ → τ 0 = 0 → τ n = 1 →
      ∑ k ∈ Finset.range n, d (τ k) (τ (k + 1)) ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {m : ℕ} (hm0 : 0 < m) :
    (∑ k ∈ Finset.range m, d (a * (k / m)) (a * ((k + 1 : ℕ) / m))) +
      ∑ k ∈ Finset.range m, d (b + (1 - b) * (k / m)) (b + (1 - b) * ((k + 1 : ℕ) / m)) ≤ M := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  -- the partition made of the two pieces and the jump from `a` to `b`
  set τ : ℕ → ℝ := fun k ↦ if k ≤ m then a * (k / m)
    else if k ≤ m + 1 + m then b + (1 - b) * ((k - (m + 1) : ℕ) / m) else 1 with hτ
  have hτ1 : ∀ k ≤ m, τ k = a * (k / m) := fun k hk ↦ ite_eq_left hk
  have hτ2 : ∀ k ≤ m, τ (m + 1 + k) = b + (1 - b) * (k / m) := fun k hk ↦ by
    simp only [hτ]
    rw [ite_eq_right (by lia), ite_eq_left (by lia), Nat.add_sub_cancel_left]
  have hmono : Monotone τ := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rcases lt_trichotomy k m with hk | hk | hk
    · rw [hτ1 k hk.le, hτ1 (k + 1) hk]
      have := ha
      gcongr
      exact k.le_succ
    · have h0 := hτ2 0 m.zero_le
      rw [add_zero, Nat.cast_zero, zero_div, mul_zero, add_zero] at h0
      rw [hτ1 k hk.le, hk, h0, div_self hm', mul_one]
      exact hab
    · obtain ⟨j, rfl⟩ : ∃ j, k = m + 1 + j := ⟨k - (m + 1), by lia⟩
      rcases lt_trichotomy j m with hj | hj | hj
      · rw [hτ2 j hj.le, show m + 1 + j + 1 = m + 1 + (j + 1) by ring, hτ2 (j + 1) hj]
        have := sub_nonneg.2 hb
        gcongr
        exact j.le_succ
      · rw [hτ2 j hj.le, hj, div_self hm', mul_one, add_sub_cancel]
        simp only [hτ]
        rw [ite_eq_right (by lia), ite_eq_right (by lia)]
      · simp only [hτ]
        rw [ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia),
          ite_eq_right (by lia)]
  have hτend : τ (m + 1 + m) = 1 := by
    rw [hτ2 m le_rfl, div_self hm', mul_one, add_sub_cancel]
  have hsum := h6 (m + 1 + m) τ hmono (by simp [hτ1 0 m.zero_le]) hτend
  rw [Finset.sum_range_add, Finset.sum_range_succ] at hsum
  have e1 : ∑ k ∈ Finset.range m, d (τ k) (τ (k + 1))
      = ∑ k ∈ Finset.range m, d (a * (k / m)) (a * ((k + 1 : ℕ) / m)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [hτ1 k hk.le, hτ1 (k + 1) hk]
  have e2 : ∑ k ∈ Finset.range m, d (τ (m + 1 + k)) (τ (m + 1 + k + 1))
      = ∑ k ∈ Finset.range m,
          d (b + (1 - b) * (k / m)) (b + (1 - b) * ((k + 1 : ℕ) / m)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [add_assoc (m + 1) k, hτ2 k hk.le, hτ2 (k + 1) hk]
  rw [e1, e2] at hsum
  linarith [hd (τ m) (τ (m + 1))]

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Along a path in the surface the points with close times are at distance at most `1`. -/
private theorem exists_dS_le_one_of_path (hH : HasFunction (closure S.carrier)) {γ : ℝ → X}
    (h1 : ContinuousOn γ (Icc 0 1)) (h2 : MapsTo γ (Icc 0 1) S.carrier) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, |t - t'| < δ →
      dS S (γ t) (γ t') ≤ 1 := by
  have hc : ContinuousOn (fun x : ℝ × ℝ ↦ dS S (γ x.1) (γ x.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    (dS_finite_continuous_triangle S hH).2.1.comp (h1.prodMap h1) (h2.prodMap h2)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) 1 one_pos
  have hmet := dS_metric S hH
  refine ⟨δ, hδ0, fun t ht t' ht' h ↦ ?_⟩
  have h' := hδ (t, t') ⟨ht, ht'⟩ (t, t) ⟨ht, ht⟩ (by
    rw [Prod.dist_eq]
    simpa [Real.dist_eq, abs_sub_comm t', hδ0] using h)
  simp only [hmet.1, Real.dist_eq, sub_zero] at h'
  exact (le_abs_self _).trans h'.le

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Lower bound of the distance between two points of a funnel close to the boundary: the distance
of the disc is bounded by that of the surface. -/
theorem dd_le_funnel (hH : HasFunction (closure S.carrier)) (i : Fin S.numEnds)
    {η sN s : ℝ} (hη : 0 ≤ 1 + η) (hsN : S.inner i < sN) (hs : sN < s) (hs1 : s < 1)
    (h4 : ∀ p ∈ S.funnel i sN, ∀ q ∈ S.funnel i sN, dS S p q ≤ 1 →
      dd (S.collar i p) (S.collar i q) ≤ (1 + η) * dS S p q)
    {p q : X} (hp : p ∈ (S.collar i).source) (hq : q ∈ (S.collar i).source)
    (hp1 : s ≤ ‖S.collar i p‖) (hp2 : ‖S.collar i p‖ < 1) (hq1 : s ≤ ‖S.collar i q‖)
    (hq2 : ‖S.collar i q‖ < 1) :
    dd (S.collar i p) (S.collar i q) ≤ (1 + η) * (dS S p q + 1) + 4 * Real.artanh s := by
  have hpS : p ∈ S.carrier := (S.mem_carrier_iff i _ hp).2 hp2
  have hqS : q ∈ S.carrier := (S.mem_carrier_iff i _ hq).2 hq2
  obtain ⟨γ, h1, h2, h3, h5, h6⟩ := exists_path_sum_dS_le S hH hpS hqS one_pos
  have hmet := dS_metric S hH
  obtain ⟨δ, hδ0, hunif⟩ := exists_dS_le_one_of_path S hH h1 h2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ0
  have hn' : 1 / ((n + 1 : ℕ) : ℝ) < δ := by exact_mod_cast hn
  set m := n + 1
  have hm0 : 0 < m := n.succ_pos
  have hm' : (m : ℝ) ≠ 0 := by positivity
  -- choose a slightly smaller circle, which the two points do not touch
  obtain ⟨s₁, hs₁, hs₁'⟩ := exists_between hs
  by_cases hstay : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S.funnel i s₁
  · have h := dd_le_of_path S i h4 hunif le_rfl zero_le_one le_rfl
      (fun t ht ↦ ⟨(hstay t ht).1, hs₁.trans (hstay t ht).2.1, (hstay t ht).2.2⟩) hm0 hn'
    have hsum := h6 m (fun k ↦ (k : ℝ) / m) (fun a b hab ↦ by dsimp only; gcongr) (by simp)
      (div_self hm')
    simp only [sub_zero, one_mul, zero_add, Nat.cast_add, Nat.cast_one] at h hsum
    rw [h3, h5] at h
    have := mul_le_mul_of_nonneg_left hsum hη
    have : 0 ≤ Real.artanh s :=
      Real.artanh_nonneg ((S.inner_mem i).1.trans (hsN.trans hs)).le
    linarith
  push Not at hstay
  obtain ⟨t₀, ht₀, ht₀f⟩ := hstay
  have hpf : p ∈ S.funnel i s₁ := ⟨hp, hs₁'.trans_le hp1, hp2⟩
  have hqf : q ∈ S.funnel i s₁ := ⟨hq, hs₁'.trans_le hq1, hq2⟩
  obtain ⟨a, haI, haeq, hafirst, hamin⟩ := exists_first_exit S i (hsN.trans hs₁) h1 h2
    (h3 ▸ hpf) ⟨t₀, ht₀, ht₀f⟩
  have hflip : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨b', hbI, hbeq, hbfirst, -⟩ := exists_first_exit S i (hsN.trans hs₁) (γ := γ ∘ (1 - ·))
    (h1.comp (by fun_prop) hflip) (h2.comp hflip) (by simpa [h5] using hqf)
    ⟨1 - t₀, hflip ht₀, by simpa using ht₀f⟩
  simp only [Function.comp_apply] at hbeq hbfirst
  set b := 1 - b'
  have hbI' : b ∈ Icc (0 : ℝ) 1 := hflip hbI
  have hlast : ∀ t ∈ Icc b 1, γ t ∈ (S.collar i).source ∧ s₁ ≤ ‖S.collar i (γ t)‖ := by
    intro t ht
    have h := hbfirst (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [sub_sub_cancel] at h
  have hab : a ≤ b := hamin b hbI' fun h ↦ h.2.1.ne' hbeq
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (S.collar i).source → s₁ ≤ ‖S.collar i (γ t)‖ →
      γ t ∈ S.funnel i sN := fun t htI ht hts ↦
    ⟨ht, hs₁.trans_le hts, (S.mem_carrier_iff i _ ht).1 (h2 htI)⟩
  have hfa : ∀ t ∈ Icc 0 a, γ t ∈ S.funnel i sN := fun t ht ↦
    hF t ⟨ht.1, ht.2.trans haI.2⟩ (hafirst t ht).1 (hafirst t ht).2
  have hfb : ∀ t ∈ Icc b 1, γ t ∈ S.funnel i sN := fun t ht ↦
    hF t ⟨hbI'.1.trans ht.1, ht.2⟩ (hlast t ht).1 (hlast t ht).2
  have h01 := dd_le_of_path S i h4 hunif le_rfl haI.1 haI.2 hfa hm0 hn'
  have h02 := dd_le_of_path S i h4 hunif hbI'.1 hbI'.2 le_rfl hfb hm0 hn'
  simp only [sub_zero, zero_add] at h01
  rw [h3] at h01
  rw [h5] at h02
  have hsum := sum_two_pieces_le (d := fun s t ↦ dS S (γ s) (γ t)) (fun _ _ ↦ hmet.2.2.1 _ _)
    h6 haI.1 hab hbI'.2 hm0
  have hD : dd (S.collar i (γ a)) (S.collar i (γ b)) ≤ 4 * Real.artanh s :=
    dD_le_of_norm_le hs1 (haeq.trans_le hs₁'.le) (hbeq.trans_le hs₁'.le)
  have hna := (hfa a ⟨haI.1, le_rfl⟩).2.2
  have hnb := (hfb b ⟨le_rfl, hbI'.2⟩).2.2
  have ht1 := dD_triangle hp2 hna hq2
  have ht2 := dD_triangle hna hnb hq2
  have htot : (1 + η) * ∑ k ∈ Finset.range m, dS S (γ (a * (k / m))) (γ (a * ((k + 1 : ℕ) / m)))
      + (1 + η) * ∑ k ∈ Finset.range m,
          dS S (γ (b + (1 - b) * (k / m))) (γ (b + (1 - b) * ((k + 1 : ℕ) / m)))
        ≤ (1 + η) * (dS S p q + 1) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hη
  linarith

end FRS.Density
