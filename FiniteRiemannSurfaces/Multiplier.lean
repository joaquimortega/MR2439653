/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Multiplier.Glue
public import FiniteRiemannSurfaces.Disc.Tools

/-!
# Lemma 5: multipliers on the surface (blueprint M09)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- Conclusion of Lemma 5. -/
def HasMultipliers (V : Set X) (φ : X → ℝ) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧
    (∃ C : ℝ, ∀ x ∈ V, ‖f x‖ ≤ C * Real.exp (φ x)) ∧
    (∀ ε > 0, ∃ c > 0, ∀ x ∈ V, (∀ w ∈ V, f w = 0 → ENNReal.ofReal ε ≤ hypEDist V x w) →
      c * Real.exp (φ x) ≤ ‖f x‖) ∧
    IsUniformlySeparated V {w ∈ V | f w = 0} ∧ ∀ x ∈ K, f x ≠ 0

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-- Finitely many positive numbers have a positive lower bound. -/
private theorem exists_pos_le {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨j, hj⟩ := Finite.exists_min f
    exact ⟨f j, hf j, hj⟩

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] in
/-- A radius `σ < 1` beyond a given compact subset of the surface, in the collar `i`. -/
private theorem exists_radius (S : FiniteSurface X) (i : Fin S.numEnds) {K : Set X}
    (hK : IsCompact K) (hKS : K ⊆ S.carrier) {t : ℝ} (ht : t < 1) :
    ∃ σ : ℝ, (1 + S.inner i) / 2 < σ ∧ t < σ ∧ σ < 1 ∧
      ∀ x ∈ K, x ∈ (S.collar i).source → ‖S.collar i x‖ < σ := by
  have hchc : ContinuousOn (fun x ↦ ‖S.collar i x‖) (S.collar i).source :=
    (S.collar i).continuousOn.norm
  have hin := S.inner_mem i
  set Q : Set X := (S.collar i).symm '' {ζ | (1 + S.inner i) / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1}
  have hann : {ζ : ℂ | (1 + S.inner i) / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} ⊆ (S.collar i).target := by
    intro ζ hζ
    rw [S.collar_target i]
    refine ⟨lt_of_lt_of_le ?_ hζ.1, hζ.2.trans_lt ((one_lt_inv₀ hin.1).2 hin.2)⟩
    linarith [hin.2]
  have hQ : IsCompact Q := by
    refine IsCompact.image_of_continuousOn ?_ ((S.collar i).continuousOn_symm.mono hann)
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz ↦ by
      simpa using hz.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hQs : Q ⊆ (S.collar i).source := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (S.collar i).map_target (hann hζ)
  obtain ⟨d, hd0, hd1⟩ := (hK.inter_right hQ.isClosed).exists_forall_le' (a := (0 : ℝ))
    (f := fun x ↦ 1 - ‖S.collar i x‖)
    (continuousOn_const.sub (hchc.mono (inter_subset_right.trans hQs)))
    (fun x hx ↦ sub_pos.2 ((S.mem_carrier_iff i x (hQs hx.2)).1 (hKS hx.1)))
  set m := max (max ((1 + S.inner i) / 2) t) (1 - d)
  have hm1 : m < 1 := max_lt (max_lt (by linarith [hin.2]) ht) (by linarith)
  have h1 : (1 + S.inner i) / 2 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : t ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : 1 - d ≤ m := le_max_right _ _
  refine ⟨(m + 1) / 2, by linarith, by linarith, by linarith, fun x hxK hx ↦ ?_⟩
  rcases lt_or_ge ‖S.collar i x‖ ((1 + S.inner i) / 2) with h | h
  · linarith
  have hxS := (S.mem_carrier_iff i x hx).1 (hKS hxK)
  have hxQ : x ∈ Q := ⟨S.collar i x, ⟨h, hxS.le⟩, (S.collar i).left_inv hx⟩
  have := hd1 x ⟨hxK, hxQ⟩
  linarith

/-- A function on the disc whose zeros are hyperbolically separated has nonzero values in every
annulus at the boundary. -/
private theorem exists_ne_zero_of_separated {σ δ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hδ : 0 < δ)
    {f : ℂ → ℂ} (hsep : ∀ w ∈ ball (0 : ℂ) 1, ∀ w' ∈ ball (0 : ℂ) 1, f w = 0 → f w' = 0 →
      w ≠ w' → δ ≤ TauCeti.hyperbolicDist w w') :
    ∃ ζ : ℂ, σ / 2 < ‖ζ‖ ∧ ‖ζ‖ < 1 ∧ f ζ ≠ 0 := by
  by_contra! h0
  set u : ℂ := (((σ + 1) / 2 : ℝ) : ℂ)
  have hu : ‖u‖ = (σ + 1) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hσ0])]
  have hu1 : ‖u‖ < 1 := by rw [hu]; linarith [hσ1]
  have hA : ∀ᶠ v in 𝓝 u, σ / 2 < ‖v‖ ∧ ‖v‖ < 1 := by
    refine (continuous_norm.continuousAt.eventually_const_lt ?_).and
      (continuous_norm.continuousAt.eventually_lt_const hu1)
    change σ / 2 < ‖u‖
    rw [hu]; linarith [hσ0]
  have hcont : ContinuousAt (fun v ↦ TauCeti.hyperbolicDist u v) u := by
    have h1u : 1 - (starRingEnd ℂ) u * u ≠ 0 := sub_ne_zero.2 fun h ↦ by
      have := congrArg norm h
      rw [norm_one, norm_mul, RCLike.norm_conj] at this
      nlinarith [norm_nonneg u]
    have hd : ContinuousAt (fun v : ℂ ↦ ‖u - v‖ / ‖1 - (starRingEnd ℂ) v * u‖) u := by
      have h1 : Continuous fun v : ℂ ↦ ‖u - v‖ := by fun_prop
      have h2 : Continuous fun v : ℂ ↦ ‖1 - (starRingEnd ℂ) v * u‖ :=
        (continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm
      exact h1.continuousAt.div h2.continuousAt (norm_ne_zero_iff.2 h1u)
    have h0' : ‖u - u‖ / ‖1 - (starRingEnd ℂ) u * u‖ = 0 := by
      rw [sub_self, norm_zero, zero_div]
    have ha' : ContinuousAt Real.artanh (‖u - u‖ / ‖1 - (starRingEnd ℂ) u * u‖) := by
      rw [h0']
      exact (Real.differentiableAt_artanh (by norm_num)).continuousAt
    have e : (fun v ↦ TauCeti.hyperbolicDist u v)
        = fun v ↦ Real.artanh (‖u - v‖ / ‖1 - (starRingEnd ℂ) v * u‖) := by
      funext v
      rw [TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
    rw [e]
    exact ContinuousAt.comp (f := fun v : ℂ ↦ ‖u - v‖ / ‖1 - (starRingEnd ℂ) v * u‖) ha' hd
  have hsmall : ∀ᶠ v in 𝓝 u, TauCeti.hyperbolicDist u v < δ := by
    refine hcont.eventually_lt_const ?_
    change TauCeti.hyperbolicDist u u < δ
    rw [TauCeti.hyperbolicDist_self]
    exact hδ
  obtain ⟨v, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hA.and hsmall).filter_mono
    (nhdsWithin_le_nhds (s := {u}ᶜ))).and self_mem_nhdsWithin).exists
  have huA := hA.self_of_nhds
  exact h3.not_ge (hsep u (mem_ball_zero_iff.2 hu1) v (mem_ball_zero_iff.2 h2)
    (h0 u huA.1 huA.2) (h0 v h1 h2) (Ne.symm h4))

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The parameter of a point far from the zeros of the glued function `F` is far from all the
zeros of the multiplier `f` of the end, also from those which are not zeros of `F`. -/
private theorem le_dist_zero (S : FiniteSurface X) (i : Fin S.numEnds) {α α' β c ε : ℝ}
    (hα0 : 0 < α) (hinα : S.inner i < α) (hα' : α < α') (hαβ : α < β) (hα'β : α' < β)
    (hβ1 : β < 1) (hc : 0 < c)
    (hdist : ∀ x ∈ S.funnel i α, ∀ y ∈ S.funnel i α,
      TauCeti.hyperbolicDist (S.collar i x) (S.collar i y) ≤ c → hypEDist S.carrier x y
        ≤ ENNReal.ofReal (c⁻¹ * TauCeti.hyperbolicDist (S.collar i x) (S.collar i y)))
    {f : ℂ → ℂ} (hzf : ∀ ζ : ℂ, α < ‖ζ‖ → ‖ζ‖ < β → f ζ ≠ 0) {F : X → ℂ} {x : X}
    (hi : x ∈ (S.collar i).source) (h3 : α' ≤ ‖S.collar i x‖)
    (h4 : ‖S.collar i x‖ < 1)
    (hF : ∀ y, y ∈ (S.collar i).source ∧ β ≤ ‖S.collar i y‖ → ∀ {ω}, S.collar i y = ω →
      ω ∈ ball (0 : ℂ) 1 → f ω = 0 → F y = 0)
    (hz : ∀ w ∈ S.carrier, F w = 0 → ENNReal.ofReal ε ≤ hypEDist S.carrier x w) :
    ∀ ω ∈ ball (0 : ℂ) 1, f ω = 0 →
      min (Real.artanh α' - Real.artanh α) (min c (c * ε))
        ≤ TauCeti.hyperbolicDist (S.collar i x) ω := by
  set ζ := S.collar i x
  have hζ1 : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h4
  intro ω hω hω0
  have hω1 : ‖ω‖ < 1 := mem_ball_zero_iff.1 hω
  rcases le_or_gt β ‖ω‖ with hb | hb
  · have hωt : ω ∈ (S.collar i).target := by
      rw [S.collar_target i]
      exact ⟨(hinα.trans hαβ).trans_le hb,
        hω1.trans ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
    set y := (S.collar i).symm ω
    have hy : y ∈ (S.collar i).source := (S.collar i).map_target hωt
    have hψy : S.collar i y = ω := (S.collar i).right_inv hωt
    have hyS : y ∈ S.carrier := (S.mem_carrier_iff i y hy).2 (hψy.symm ▸ hω1)
    have hFy : F y = 0 := hF y ⟨hy, hψy.symm ▸ hb⟩ hψy hω hω0
    refine (min_le_right _ _).trans (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨hlt1, hlt2⟩ := lt_min_iff.1 hlt
    have hxf : x ∈ S.funnel i α := ⟨hi, hα'.trans_le h3, h4⟩
    have hyf : y ∈ S.funnel i α := ⟨hy, hψy.symm ▸ hαβ.trans_le hb, hψy.symm ▸ hω1⟩
    have h5 := hdist x hxf y hyf (hψy.symm ▸ hlt1.le)
    rw [hψy] at h5
    have h6 := (hz y hyS hFy).trans h5
    have h7 : 0 ≤ TauCeti.hyperbolicDist ζ ω := TauCeti.hyperbolicDist_nonneg _ _
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.2 hc.le) h7),
      inv_mul_eq_div, le_div_iff₀ hc, mul_comm] at h6
    exact h6.not_gt hlt2
  · refine (min_le_left _ _).trans ?_
    have hωα : ‖ω‖ ≤ α := le_of_not_gt fun h ↦ hzf ω h hb hω0
    have htri := TauCeti.hyperbolicDist_triangle (z := ζ) (w := 0) (u := ω)
      hζ1 (mem_ball_self one_pos) hω
    rw [TauCeti.hyperbolicDist_zero_right, TauCeti.hyperbolicDist_zero_right] at htri
    have h1 : Real.artanh α' ≤ Real.artanh ‖ζ‖ :=
      Real.strictMonoOn_artanh.monotoneOn ⟨by linarith, hα'β.trans hβ1⟩
        ⟨by linarith [norm_nonneg ζ], h4⟩ h3
    have h2 : Real.artanh ‖ω‖ ≤ Real.artanh α :=
      Real.strictMonoOn_artanh.monotoneOn ⟨by linarith [norm_nonneg ω], hω1⟩
        ⟨by linarith, hαβ.trans hβ1⟩ hωα
    linarith

omit [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The zeros of a function which near the ends are zeros of separated functions, beyond a thin
annulus, are uniformly separated. -/
private theorem isUniformlySeparated_zeros (S : FiniteSurface X)
    (hc : IsCompact (closure S.carrier)) (hf : HasFunction (closure S.carrier))
    (α β δ : Fin S.numEnds → ℝ) (f : Fin S.numEnds → ℂ → ℂ) (F : X → ℂ)
    (hα1 : ∀ i, α i ∈ Ioo (S.inner i) 1) (hαβ : ∀ i, α i < β i) (hδ : ∀ i, 0 < δ i)
    (hfsep : ∀ i, ∀ w ∈ ball (0 : ℂ) 1, ∀ w' ∈ ball (0 : ℂ) 1, f i w = 0 → f i w' = 0 →
      w ≠ w' → δ i ≤ TauCeti.hyperbolicDist w w')
    (hzero : ∀ x ∈ S.carrier, F x = 0 → ∃ i, x ∈ (S.collar i).source ∧
      β i ≤ ‖S.collar i x‖ ∧ ‖S.collar i x‖ < 1 ∧ f i (S.collar i x) = 0) :
    IsUniformlySeparated S.carrier {w ∈ S.carrier | F w = 0} := by
  choose c₀ hc₀ hdist using fun i ↦ S.hypEDist_funnel hc hf i (hα1 i)
  have hends : ∀ p : Fin S.numEnds × Fin S.numEnds, ∃ c > (0 : ℝ), p.1 ≠ p.2 →
      ∀ x ∈ S.funnel p.1 (α p.1), ∀ y ∈ S.funnel p.2 (α p.2),
        ENNReal.ofReal c ≤ hypEDist S.carrier x y := fun p ↦ by
    by_cases h : p.1 = p.2
    · exact ⟨1, one_pos, fun h' ↦ absurd h h'⟩
    obtain ⟨c, hc0, hc'⟩ := S.hypEDist_ends hf h (hα1 p.1)
    exact ⟨c, hc0, fun _ ↦ hc'⟩
  choose ce hce0 hce using hends
  obtain ⟨d₁, hd₁, hd₁'⟩ := exists_pos_le ce hce0
  obtain ⟨d₂, hd₂, hd₂'⟩ := exists_pos_le (fun i ↦ min 1 (c₀ i * δ i)) fun i ↦
    lt_min one_pos (mul_pos (hc₀ i) (hδ i))
  set d := min d₁ d₂
  have hd0 : 0 < d := lt_min hd₁ hd₂
  have hfar : ∀ x ∈ S.carrier, F x = 0 → ∀ y ∈ S.carrier, F y = 0 → x ≠ y →
      ENNReal.ofReal d ≤ hypEDist S.carrier x y := by
    intro x hx hx0 y hy hy0 hxy
    obtain ⟨i, hi, hib, hi1, hi0⟩ := hzero x hx hx0
    obtain ⟨j, hj, hjb, hj1, hj0⟩ := hzero y hy hy0
    have hxf : x ∈ S.funnel i (α i) := ⟨hi, (hαβ i).trans_le hib, hi1⟩
    have hyf : y ∈ S.funnel j (α j) := ⟨hj, (hαβ j).trans_le hjb, hj1⟩
    rcases eq_or_ne i j with rfl | hij
    · have hne' : S.collar i x ≠ S.collar i y := fun h ↦
        hxy ((S.collar i).injOn hi hj h)
      have h1 := hfsep i _ (mem_ball_zero_iff.2 hi1) _ (mem_ball_zero_iff.2 hj1) hi0 hj0 hne'
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hdist i x hxf y hyf).1
      exact ((min_le_right _ _).trans (hd₂' i)).trans
        (min_le_min le_rfl (mul_le_mul_of_nonneg_left h1 (hc₀ i).le))
    · exact (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (hd₁' (i, j)))).trans
        (hce (i, j) hij x hxf y hyf)
  refine ⟨d / 2, half_pos hd0, fun x hx y hy hxy ↦ ?_⟩
  refine disjoint_left.2 fun z hzx hzy ↦ (hfar x hx.1 hx.2 y hy.1 hy.2 hxy).not_gt ?_
  calc hypEDist S.carrier x y
      ≤ hypEDist S.carrier x z + hypEDist S.carrier z y := hypEDist_triangle _ _ _
    _ < ENNReal.ofReal (d / 2) + ENNReal.ofReal (d / 2) := by
      refine ENNReal.add_lt_add hzx.2 ?_
      rw [hypEDist_comm]
      exact hzy.2
    _ = ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_add (half_pos hd0).le (half_pos hd0).le, add_halves]

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [BorelSpace X] in
/-- Outside the funnels of radius `ρ i < 1` the surface lies in a compact subset of it. -/
theorem exists_compact_compl_funnels (hc : IsCompact (closure S.carrier))
    {ρ : Fin S.numEnds → ℝ} (hρ : ∀ i, ρ i < 1) :
    ∃ K ⊆ S.carrier, IsCompact K ∧ ∀ x ∈ S.carrier, x ∉ K → ∃ j, x ∈ S.funnel j (ρ j) := by
  set U : Set X := ⋃ i, (S.collar i).source ∩ S.collar i ⁻¹' {ζ | ρ i < ‖ζ‖}
  have hU : IsOpen U := isOpen_iUnion fun i ↦
    (S.collar i).isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm)
  refine ⟨closure S.carrier \ U, ?_, hc.diff hU, fun x hx hxK ↦ ?_⟩
  · rintro x ⟨hx, hx'⟩
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · exact hx
    rw [S.frontier_eq, mem_iUnion] at hx
    obtain ⟨i, h1, h2⟩ := hx
    refine (hx' (mem_iUnion_of_mem i ⟨h1, ?_⟩)).elim
    change ρ i < ‖S.collar i x‖
    rw [h2]
    exact hρ i
  · have : x ∈ U := by_contra fun h ↦ hxK ⟨subset_closure hx, h⟩
    obtain ⟨j, hj, hjρ⟩ := mem_iUnion.1 this
    exact ⟨j, hj, hjρ, (S.mem_carrier_iff j x hj).1 hx⟩

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The upper bound of the glued function: near the ends from that of the multipliers of the
discs, in the core because the weight is bounded there. -/
private theorem exists_norm_le_exp {C M₀ : ℝ} (hC0 : 0 < C) {α' C₁ C₂ : Fin S.numEnds → ℝ}
    (hC₁ : ∀ i, 0 < C₁ i) {f : Fin S.numEnds → ℂ → ℂ} {φ' : Fin S.numEnds → ℂ → ℝ} {F : X → ℂ}
    (hsplit : ∀ x ∈ S.carrier, (∃ i, x ∈ (S.collar i).source ∧ α' i ≤ ‖S.collar i x‖ ∧
      ‖S.collar i x‖ < 1) ∨ ∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i)
    (hFe : ∀ i, ∀ x ∈ (S.collar i).source, α' i ≤ ‖S.collar i x‖ → ‖S.collar i x‖ < 1 →
      ‖F x‖ ≤ C * ‖f i (S.collar i x)‖)
    (hFc : ∀ x ∈ S.carrier, (∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i) → ‖F x‖ ≤ C)
    (hfu : ∀ i, ∀ ζ ∈ ball (0 : ℂ) 1, ‖f i ζ‖ ≤ C₁ i * Real.exp (φ' i ζ))
    (hfun : ∀ i x, x ∈ (S.collar i).source → α' i ≤ ‖S.collar i x‖ → ‖S.collar i x‖ < 1 →
      |φ' i (S.collar i x) - φ x| ≤ C₂ i)
    (hcore : ∀ x ∈ S.carrier, (∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i) →
      |φ x| ≤ M₀) :
    ∃ A : ℝ, ∀ x ∈ S.carrier, ‖F x‖ ≤ A * Real.exp (φ x) := by
  set A : ℝ := C * Real.exp M₀ + ∑ i, C * C₁ i * Real.exp (C₂ i)
  have h1 : 0 ≤ C * Real.exp M₀ := by positivity
  have h2 : ∀ i, 0 ≤ C * C₁ i * Real.exp (C₂ i) := fun i ↦
    mul_nonneg (mul_nonneg hC0.le (hC₁ i).le) (Real.exp_nonneg _)
  refine ⟨A, fun x hx ↦ ?_⟩
  rcases hsplit x hx with ⟨i, hi, h3, h4⟩ | h
  · have hAi : C * C₁ i * Real.exp (C₂ i) ≤ A := by
      have := Finset.single_le_sum (f := fun i ↦ C * C₁ i * Real.exp (C₂ i))
        (fun j _ ↦ h2 j) (Finset.mem_univ i)
      linarith
    have hφx : φ' i (S.collar i x) ≤ C₂ i + φ x := by
      linarith [(abs_le.1 (hfun i x hi h3 h4)).2]
    calc ‖F x‖ ≤ C * ‖f i (S.collar i x)‖ := hFe i x hi h3 h4
      _ ≤ C * (C₁ i * Real.exp (C₂ i + φ x)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0.le
        exact (hfu i _ (mem_ball_zero_iff.2 h4)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hφx) (hC₁ i).le)
      _ = C * C₁ i * Real.exp (C₂ i) * Real.exp (φ x) := by rw [Real.exp_add]; ring
      _ ≤ A * Real.exp (φ x) := mul_le_mul_of_nonneg_right hAi (Real.exp_nonneg _)
  · have hAc : C * Real.exp M₀ ≤ A :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ h2 i)
    have h1 : 1 ≤ Real.exp M₀ * Real.exp (φ x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [(abs_le.1 (hcore x hx h)).1])
    calc ‖F x‖ ≤ C := hFc x hx h
      _ ≤ C * (Real.exp M₀ * Real.exp (φ x)) := le_mul_of_one_le_right hC0.le h1
      _ = C * Real.exp M₀ * Real.exp (φ x) := by ring
      _ ≤ A * Real.exp (φ x) := mul_le_mul_of_nonneg_right hAc (Real.exp_nonneg _)

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] in
/-- The lower bound of the glued function away from its zeros. -/
private theorem exists_le_norm_of_far (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {C M₀ : ℝ} (hC0 : 0 < C)
    {α α' β C₂ : Fin S.numEnds → ℝ} (hinα : ∀ i, S.inner i < α i)
    (hα' : ∀ i, α i < α' i ∧ α' i < β i) (hβ1 : ∀ i, β i < 1)
    {f : Fin S.numEnds → ℂ → ℂ} {φ' : Fin S.numEnds → ℂ → ℝ} {F : X → ℂ}
    {c₁ : Fin S.numEnds → ℝ → ℝ} (hc₁ : ∀ i, ∀ ε > 0, 0 < c₁ i ε)
    (hsplit : ∀ x ∈ S.carrier, (∃ i, x ∈ (S.collar i).source ∧ α' i ≤ ‖S.collar i x‖ ∧
      ‖S.collar i x‖ < 1) ∨ ∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i)
    (hFe : ∀ i, ∀ x ∈ (S.collar i).source, α' i ≤ ‖S.collar i x‖ → ‖S.collar i x‖ < 1 →
      C⁻¹ * ‖f i (S.collar i x)‖ ≤ ‖F x‖ ∧ ‖F x‖ ≤ C * ‖f i (S.collar i x)‖)
    (hFc : ∀ x ∈ S.carrier, (∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i) →
      C⁻¹ ≤ ‖F x‖)
    (hzf : ∀ i, ∀ ζ : ℂ, α i < ‖ζ‖ → ‖ζ‖ < β i → f i ζ ≠ 0)
    (hfl : ∀ i, ∀ ε > 0, ∀ z ∈ ball (0 : ℂ) 1,
      (∀ w ∈ ball (0 : ℂ) 1, f i w = 0 → ε ≤ TauCeti.hyperbolicDist z w) →
        c₁ i ε * Real.exp (φ' i z) ≤ ‖f i z‖)
    (hfun : ∀ i x, x ∈ (S.collar i).source → α' i ≤ ‖S.collar i x‖ → ‖S.collar i x‖ < 1 →
      |φ' i (S.collar i x) - φ x| ≤ C₂ i)
    (hcore : ∀ x ∈ S.carrier, (∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i) →
      |φ x| ≤ M₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ x ∈ S.carrier,
      (∀ w ∈ S.carrier, F w = 0 → ENNReal.ofReal ε ≤ hypEDist S.carrier x w) →
        c * Real.exp (φ x) ≤ ‖F x‖ := by
  have hα0 : ∀ i, 0 < α i := fun i ↦ (S.inner_mem i).1.trans (hinα i)
  have hαβ : ∀ i, α i < β i := fun i ↦ (hα' i).1.trans (hα' i).2
  have hα1 : ∀ i, α i ∈ Ioo (S.inner i) 1 := fun i ↦ ⟨hinα i, (hαβ i).trans (hβ1 i)⟩
  choose c₀ hc₀ hdist using fun i ↦ S.hypEDist_funnel hc hf i (hα1 i)
  have hart : ∀ i, 0 < Real.artanh (α' i) - Real.artanh (α i) := fun i ↦ by
    have hα0 := hα0 i
    refine sub_pos.2 (Real.strictMonoOn_artanh ?_ ?_ (hα' i).1)
    · exact ⟨by linarith, (hα1 i).2⟩
    · exact ⟨by linarith [(hα' i).1], (hα' i).2.trans (hβ1 i)⟩
  set e : Fin S.numEnds → ℝ := fun i ↦
    min (Real.artanh (α' i) - Real.artanh (α i)) (min (c₀ i) (c₀ i * ε))
  have he : ∀ i, 0 < e i := fun i ↦
    lt_min (hart i) (lt_min (hc₀ i) (mul_pos (hc₀ i) hε))
  obtain ⟨c, hc0, hc'⟩ := exists_pos_le
    (fun i ↦ C⁻¹ * c₁ i (e i) * Real.exp (-(C₂ i))) fun i ↦
      mul_pos (mul_pos (inv_pos.2 hC0) (hc₁ i _ (he i))) (Real.exp_pos _)
  refine ⟨min c (C⁻¹ * Real.exp (-M₀)), lt_min hc0 (by positivity), fun x hx hz ↦ ?_⟩
  rcases hsplit x hx with ⟨i, hi, h3, h4⟩ | h
  swap
  · have h1 : Real.exp (-M₀) * Real.exp (φ x) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by linarith [(abs_le.1 (hcore x hx h)).2])
    calc min c (C⁻¹ * Real.exp (-M₀)) * Real.exp (φ x)
        ≤ C⁻¹ * Real.exp (-M₀) * Real.exp (φ x) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)
      _ ≤ C⁻¹ := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right (inv_nonneg.2 hC0.le) h1
      _ ≤ ‖F x‖ := hFc x hx h
  set ζ := S.collar i x
  have hζ1 : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h4
  have hfar : ∀ ω ∈ ball (0 : ℂ) 1, f i ω = 0 → e i ≤ TauCeti.hyperbolicDist ζ ω := by
    intro ω hω hω0
    refine le_dist_zero S i ((hα0 i)) (hinα i) (hα' i).1 (hαβ i) (hα' i).2
      (hβ1 i) (hc₀ i)
      (fun x hx y hy h ↦ (hdist i x hx y hy).2 h) (hzf i) hi h3 h4
      (fun y hy w hyw hw hw0 ↦ ?_) hz ω hω hω0
    have hy1 : ‖S.collar i y‖ < 1 := hyw ▸ mem_ball_zero_iff.1 hw
    have := (hFe i y hy.1 ((hα' i).2.le.trans hy.2) hy1).2
    rw [hyw, hw0, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  have hlow' := hfl i (e i) (he i) ζ hζ1 hfar
  have hφx : φ x - C₂ i ≤ φ' i ζ := by linarith [(abs_le.1 (hfun i x hi h3 h4)).1]
  calc min c (C⁻¹ * Real.exp (-M₀)) * Real.exp (φ x)
      ≤ C⁻¹ * c₁ i (e i) * Real.exp (-(C₂ i)) * Real.exp (φ x) :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hc' i)) (Real.exp_nonneg _)
    _ = C⁻¹ * (c₁ i (e i) * Real.exp (φ x - C₂ i)) := by
      rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ C⁻¹ * ‖f i ζ‖ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hlow') (inv_nonneg.2 hC0.le)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hφx) (hc₁ i _ (he i)).le
    _ ≤ ‖F x‖ := (hFe i x hi h3 h4).1

omit [MeasurableSpace X] [BorelSpace X] in
/-- M09, G4 in the general form: `φ` is a weight only near the ends. -/
theorem hasMultipliers_of_ends (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) (hd : HasCompactDbar S.carrier)
    (hφ : ContinuousOn φ S.carrier)
    (h : ∀ i, ∃ (φ' : ℂ → ℝ) (μ' : Measure ℂ) (t C : ℝ), IsDiscWeight φ' μ' ∧ t < 1 ∧
      ∀ x ∈ S.funnel i t, |φ' (S.collar i x) - φ x| ≤ C) : HasMultipliers S.carrier φ := by
  classical
  intro K hKS hK
  choose φ' μ' t C₂ hw ht hC₂ using h
  choose a b ha hlow hup using fun i ↦ (hw i).bounds
  have hmult := fun i ↦ exists_multiplier_disc (a := a i) (b := b i) (ha i)
  choose δ C₁ c₁ hδ hC₁ hc₁ hmult using hmult
  choose f hfd hfu hfl _ hfsep using fun i ↦
    hmult i (φ' i) (μ' i) (hw i).weight (hlow i) (hup i)
  -- step 1: radii beyond the given compact set
  have hσ := fun i ↦ exists_radius S i hK hKS (ht i)
  choose σ hσ1 hσ2 hσ3 hσ4 using hσ
  have hσin : ∀ i, S.inner i < σ i := fun i ↦
    lt_trans (by linarith [(S.inner_mem i).2]) (hσ1 i)
  have hσ0 : ∀ i, 0 < σ i := fun i ↦ (S.inner_mem i).1.trans (hσin i)
  -- step 2: annuli without zeros of the multipliers
  have hne : ∀ i, ∃ ζ : ℂ, σ i / 2 < ‖ζ‖ ∧ ‖ζ‖ < 1 ∧ f i ζ ≠ 0 := fun i ↦
    exists_ne_zero_of_separated (hσ0 i) (hσ3 i) (hδ i) (hfsep i)
  have hann : ∀ i, ∃ α β : ℝ, σ i ≤ α ∧ α < β ∧ β ≤ (1 + σ i) / 2 ∧
      ∀ ζ : ℂ, α < ‖ζ‖ → ‖ζ‖ < β → f i ζ ≠ 0 := fun i ↦
    exists_zeroFree_annulus (a := σ i / 2) (by linarith [hσ0 i]) (by linarith [hσ0 i])
      (by linarith [hσ3 i]) (by linarith [hσ3 i])
      ((hfd i).mono fun z hz ↦ mem_ball_zero_iff.2 hz.2) (hne i)
  choose α β hσα hαβ hβ hzf using hann
  set α' : Fin S.numEnds → ℝ := fun i ↦ (2 * α i + β i) / 3
  have hα' : ∀ i, α i < α' i ∧ α' i < β i := fun i ↦ by
    simp only [α']
    constructor <;> linarith [hαβ i]
  have hβ1 : ∀ i, β i < 1 := fun i ↦ (hβ i).trans_lt (by linarith [hσ3 i])
  have hinα : ∀ i, S.inner i < α i := fun i ↦ (hσin i).trans_le (hσα i)
  have hα1 : ∀ i, α i ∈ Ioo (S.inner i) 1 := fun i ↦
    ⟨hinα i, (hαβ i).trans (hβ1 i)⟩
  obtain ⟨F, hFd, C, hC1, hFe, hFc⟩ := exists_glue hd hc hf α α' β f
    (fun i ↦ ⟨hinα i, (hα' i).1, (hα' i).2, hβ1 i⟩)
    (fun i ↦ (hfd i).mono fun z hz ↦ mem_ball_zero_iff.2 hz.2) hzf
  have hC0 : 0 < C := one_pos.trans_le hC1
  -- every point is in an end part or in the core
  have hsplit : ∀ x ∈ S.carrier, (∃ i, x ∈ (S.collar i).source ∧ α' i ≤ ‖S.collar i x‖ ∧
      ‖S.collar i x‖ < 1) ∨ ∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i := by
    intro x hx
    by_cases h : ∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i
    · exact Or.inr h
    push Not at h
    obtain ⟨i, hi, h⟩ := h
    exact Or.inl ⟨i, hi, h, (S.mem_carrier_iff i x hi).1 hx⟩
  have hzero : ∀ x ∈ S.carrier, F x = 0 → ∃ i, x ∈ (S.collar i).source ∧
      β i ≤ ‖S.collar i x‖ ∧ ‖S.collar i x‖ < 1 ∧ f i (S.collar i x) = 0 := by
    intro x hx h0
    rcases hsplit x hx with ⟨i, hi, h1, h2⟩ | h
    · have := (hFe i x hi h1 h2).1
      rw [h0, norm_zero] at this
      have hf0 : f i (S.collar i x) = 0 := by
        have := nonpos_of_mul_nonpos_right this (inv_pos.2 hC0)
        exact norm_le_zero_iff.1 this
      refine ⟨i, hi, le_of_not_gt fun h ↦ ?_, h2, hf0⟩
      exact hzf i _ ((hα' i).1.trans_le h1) h hf0
    · have := (hFc x hx h).1
      rw [h0, norm_zero] at this
      exact absurd this (not_le.2 (inv_pos.2 hC0))
  -- the core is relatively compact
  obtain ⟨K₀, hK₀S, hK₀, hK₀f⟩ := exists_compact_compl_funnels (S := S) hc
    fun i ↦ (hα' i).2.trans (hβ1 i)
  obtain ⟨M₀, hM₀⟩ := hK₀.exists_bound_of_continuousOn (hφ.mono hK₀S)
  have hcore : ∀ x ∈ S.carrier, (∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i) →
      |φ x| ≤ M₀ := fun x hx h ↦ by
    refine hM₀ x (by_contra fun h' ↦ ?_)
    obtain ⟨i, hi⟩ := hK₀f x hx h'
    exact lt_asymm (h i hi.1) hi.2.1
  have hfun : ∀ i x, x ∈ (S.collar i).source → α' i ≤ ‖S.collar i x‖ → ‖S.collar i x‖ < 1 →
      |φ' i (S.collar i x) - φ x| ≤ C₂ i := fun i x hx h1 h2 ↦
    hC₂ i x ⟨hx, ((hσ2 i).trans_le (hσα i)).trans ((hα' i).1.trans_le h1), h2⟩
  refine ⟨F, hFd, ?_, ?_, ?_, ?_⟩
  · exact exists_norm_le_exp hC0 hC₁ hsplit (fun i x hi h1 h2 ↦ (hFe i x hi h1 h2).2)
      (fun x hx h ↦ (hFc x hx h).2) hfu hfun hcore
  · exact fun ε hε ↦ exists_le_norm_of_far hc hf hC0 hinα hα' hβ1 hc₁ hsplit hFe
      (fun x hx h ↦ (hFc x hx h).1) hzf hfl hfun hcore hε
  · -- the zeros are separated
    exact isUniformlySeparated_zeros S hc hf α β δ f F hα1 hαβ hδ hfsep hzero
  · -- no zeros in the compact set
    intro x hxK h0
    obtain ⟨i, hi, hib, -, -⟩ := hzero x (hKS hxK) h0
    exact lt_irrefl _ (((hσ4 i x hxK hi).trans_le ((hσα i).trans (hαβ i).le)).trans_le hib)

/-- **Lemma 5.** -/
theorem lemma5 (h : IsGoodPair S φ μ) : HasMultipliers S.carrier φ := by
  refine hasMultipliers_of_ends h.isCompact_closure h.hasFunction h.compactDbar
    (h.weight.continuousOn S.isOpen_carrier) fun i ↦ ?_
  obtain ⟨φ', μ', h'⟩ := exists_isAssociatedWeight S h.hasFunction h.weight
    h.bounded i
  have hin := S.inner_mem i
  obtain ⟨C, hC⟩ := h'.abs_sub_le ((1 + S.inner i) / 2) ⟨by linarith [hin.2], by linarith [hin.2]⟩
  exact ⟨φ', μ', _, C, h'.toIsDiscWeight, by linarith [hin.2], hC⟩

end FRS
