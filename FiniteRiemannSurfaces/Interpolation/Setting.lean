/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Interpolation.CutOffStub
public import FiniteRiemannSurfaces.Interpolation.Tools

/-!
# The hypotheses of Proposition 7 for a norm (blueprint M11)

The far parts of the ends, the structure `IsInterpSetting`, and the lemma I4
(`IsInterpN.insert`): an interpolating set stays interpolating if one point is added.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

/-! ### Distance to the centre in the ends -/

/-- The distance of a point of the disc to the centre. -/
theorem two_mul_hyperbolicDist_zero (ζ : ℂ) :
    2 * TauCeti.hyperbolicDist 0 ζ = 2 * Real.artanh ‖ζ‖ := by
  rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]

/-- A point farther from the centre than `t` has modulus larger than `t`. -/
theorem lt_norm_of_two_mul_hyperbolicDist_lt {t : ℝ} {ζ : ℂ} (ht : 0 ≤ t) (ht1 : t < 1)
    (hζ : ‖ζ‖ < 1) (h : 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < 2 * TauCeti.hyperbolicDist 0 ζ) :
    t < ‖ζ‖ := by
  rw [two_mul_hyperbolicDist_zero, two_mul_hyperbolicDist_zero, Complex.norm_real,
    Real.norm_of_nonneg ht] at h
  refine lt_of_not_ge fun hle ↦ h.not_ge (mul_le_mul_of_nonneg_left ?_ two_pos.le)
  exact Real.strictMonoOn_artanh.monotoneOn
    ⟨(neg_one_lt_zero).trans_le (norm_nonneg _), hζ⟩ ⟨by linarith, ht1⟩ hle

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The cut-off takes values in `[0, 1]`. -/
theorem FiniteSurface.norm_cutOff_le (S : FiniteSurface X) (i : Fin S.numEnds) (s T : ℝ) (x : X) :
    ‖(S.cutOff i s T x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, FiniteSurface.cutOff, Real.norm_of_nonneg
    (indicator_nonneg (fun _ _ ↦ Real.smoothTransition.nonneg _) x)]
  exact indicator_le' (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ Real.smoothTransition.le_one _)
    (fun _ _ ↦ zero_le_one) x

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- Off the funnel `{t < |ψ| < 1}` the cut-off vanishes, if it starts beyond the radius `t`. -/
theorem FiniteSurface.cutOff_of_notMem_funnel {S : FiniteSurface X} {i : Fin S.numEnds} {s t T : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) (hs : 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s) (hT : 0 ≤ T)
    {x : X} (hx : x ∉ S.funnel i t) : S.cutOff i s T x = 0 := by
  refine indicator_apply_eq_zero.2 fun h ↦ Real.smoothTransition.zero_of_nonpos ?_
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_not_gt fun hlt ↦ hx ?_)) hT
  exact ⟨h.1, lt_norm_of_two_mul_hyperbolicDist_lt ((S.inner_mem i).1.trans ht.1).le ht.2 h.2.2
    (hs.trans hlt), h.2.2⟩

omit [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [BorelSpace X] in
/-- The indicator commutes with the multiplication by a constant. -/
theorem indicator_complex_smul (V : Set X) (c : ℂ) (f : X → ℂ) :
    V.indicator (c • f) = c • V.indicator f := by
  funext x
  by_cases hx : x ∈ V <;> simp [hx]

/-- The part of the end `i` at distance more than `s` from the centre of the disc. -/
def farEnd (S : FiniteSurface X) (i : Fin S.numEnds) (s : ℝ) : Set X :=
  {x ∈ S.funnel i (S.inner i) | s < 2 * TauCeti.hyperbolicDist 0 (S.collar i x)}

/-- Plancherel-Polya near the ends. Trivial for the sup norm. -/
def HasPP (S : FiniteSurface X) (N : (X → ℂ) → ℝ≥0∞) (Λ : Set X) (D : (X → ℂ) → ℝ≥0∞) : Prop :=
  ∀ i, ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ≥0, ∀ s, 2 * TauCeti.hyperbolicDist 0 (t : ℂ) ≤ s →
    ∀ u : X → ℂ, MeasOn S.carrier u → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (farEnd S i s) →
      D ((Λ ∩ farEnd S i (s + 1)).indicator u) ≤ C * N u

/-- The hypotheses of Proposition 7 for a norm. -/
structure IsInterpSetting (S : FiniteSurface X) (N : (X → ℂ) → ℝ≥0∞) (Λ : Set X)
    (D : (X → ℂ) → ℝ≥0∞) : Prop where
  isCompact_closure : IsCompact (closure S.carrier)
  hasFunction : HasFunction (closure S.carrier)
  blaschke : HasBlaschke S.carrier
  norm : IsWeightedNorm S.carrier N
  dbar : ∃ C, HasDbarN S.carrier N C
  multiplier : HasFiniteMultiplier S.carrier N
  subset : Λ ⊆ S.carrier
  separated : IsUniformlySeparated S.carrier Λ
  data : IsDataNorm Λ D
  pp : HasPP S N Λ D

/-! ### Lemmas on the ends, I3 and I4 -/

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- Far enough from the centre, one is in the funnel `{t < |ψ| < 1}`. -/
theorem farEnd_subset_funnel {i : Fin S.numEnds} {t s : ℝ} (ht : t ∈ Ioo (S.inner i) 1)
    (hs : 2 * TauCeti.hyperbolicDist 0 (t : ℂ) ≤ s) : farEnd S i s ⊆ S.funnel i t := by
  rintro x ⟨hx, h⟩
  exact ⟨hx.1, lt_norm_of_two_mul_hyperbolicDist_lt ((S.inner_mem i).1.trans ht.1).le ht.2
    hx.2.2 (hs.trans_lt h), hx.2.2⟩

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The complement of the far ends is contained in a core, which is compact. -/
theorem exists_isCompact_diff_farEnd (hc : IsCompact (closure S.carrier))
    (s : Fin S.numEnds → ℝ) :
    ∃ K ⊆ S.carrier, IsCompact K ∧ ∀ x ∈ S.carrier, x ∉ K → ∃ i, x ∈ farEnd S i (s i) := by
  have hb : ∀ i, max (S.inner i) (Real.tanh (s i / 2)) < 1 := fun i ↦
    max_lt (S.inner_mem i).2 (Real.tanh_lt_one _)
  obtain ⟨t, ht1, -, htb⟩ := exists_lt_one_forall_lt hb (a := 0) one_pos
  refine ⟨S.core t, sdiff_subset, S.isCompact_core hc ht1, fun x hx hxK ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, x ∈ S.funnel i t := by
    by_contra h
    exact hxK ⟨hx, fun hu ↦ h (mem_iUnion.1 hu)⟩
  refine ⟨i, ⟨hi.1, ((le_max_left _ _).trans_lt (htb i)).trans hi.2.1, hi.2.2⟩, ?_⟩
  have h1 : Real.tanh (s i / 2) < ‖S.collar i x‖ :=
    ((le_max_right _ _).trans_lt (htb i)).trans hi.2.1
  have h2 := Real.strictMonoOn_artanh ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    ⟨(neg_one_lt_zero).trans_le (norm_nonneg _), hi.2.2⟩ h1
  rw [Real.artanh_tanh] at h2
  rw [two_mul_hyperbolicDist_zero]
  linarith

/-- The norm of the data of a holomorphic function of finite norm is finite. -/
theorem IsInterpSetting.data_lt_top {N D : (X → ℂ) → ℝ≥0∞} (h : IsInterpSetting S N Λ D)
    {g : X → ℂ} (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g S.carrier)
    (hgN : N (S.carrier.indicator g) < ⊤) : D (Λ.indicator g) < ⊤ := by
  classical
  choose t ht using fun i ↦ exists_between (S.inner_mem i).2
  choose C hC using fun i ↦ h.pp i (t i) (ht i)
  set s : Fin S.numEnds → ℝ := fun i ↦ 2 * TauCeti.hyperbolicDist 0 (t i : ℂ)
  have hm : MeasOn S.carrier (S.carrier.indicator g) :=
    measOn_of_holo S.isOpen_carrier (hg.congr fun x hx ↦ indicator_of_mem hx _)
  have hfar : ∀ i, D ((Λ ∩ farEnd S i (s i + 1)).indicator (S.carrier.indicator g)) < ⊤ := by
    intro i
    refine (hC i (s i) le_rfl _ hm ?_).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hgN)
    have hsub : farEnd S i (s i) ⊆ S.carrier := fun x hx ↦
      S.funnel_subset_carrier _ hx.1
    exact (hg.mono hsub).congr fun x hx ↦ indicator_of_mem (hsub hx) _
  obtain ⟨K, hKS, hKc, hK⟩ := exists_isCompact_diff_farEnd h.isCompact_closure
    fun i ↦ s i + 1
  have hF := h.separated.finite_inter_of_isCompact S.isOpen_carrier h.hasFunction hKc hKS
  set F := hF.toFinset
  let G : Fin S.numEnds ⊕ X → X → ℂ := Sum.elim
    (fun i ↦ (Λ ∩ farEnd S i (s i + 1)).indicator (S.carrier.indicator g))
    fun l ↦ g l • indicator {l} 1
  refine (h.data.le_sum (Finset.univ.disjSum F) (g := G) fun x hx ↦ ?_).trans_lt
    (ENNReal.sum_lt_top.2 fun a ha ↦ ?_)
  · rw [indicator_of_mem hx]
    have key : ∀ a ∈ Finset.univ.disjSum F, G a x = g x → ‖g x‖ ≤
        ∑ a ∈ Finset.univ.disjSum F, ‖G a x‖ := fun a ha e ↦ by
      rw [← e]
      exact Finset.single_le_sum (f := fun a ↦ ‖G a x‖) (fun _ _ ↦ norm_nonneg _) ha
    by_cases hxK : x ∈ K
    · refine key (.inr x) (Finset.inr_mem_disjSum.2 (hF.mem_toFinset.2 ⟨hx, hxK⟩)) ?_
      simp [G]
    · obtain ⟨i, hi⟩ := hK x (h.subset hx) hxK
      refine key (.inl i) (Finset.inl_mem_disjSum.2 (Finset.mem_univ _)) ?_
      change (Λ ∩ farEnd S i (s i + 1)).indicator (S.carrier.indicator g) x = g x
      rw [indicator_of_mem (show x ∈ Λ ∩ farEnd S i (s i + 1) from ⟨hx, hi⟩),
        indicator_of_mem (h.subset hx)]
  · rcases a with i | l
    · exact hfar i
    have hl : l ∈ Λ := (hF.mem_toFinset.1 (Finset.inr_mem_disjSum.1 ha)).1
    exact (h.data.smul_le (g l) _ trivial).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top (h.data.finite_single l hl))

/-- **I4**: an interpolating set stays interpolating if one point of `Λ` is added. -/
theorem IsInterpN.insert {N D : (X → ℂ) → ℝ≥0∞} (h : IsInterpSetting S N Λ D) {Λ' : Set X}
    (hΛ' : Λ' ⊆ Λ) {p : X} (hp : p ∈ Λ) (hI : IsInterpN S.carrier N Λ' D) :
    IsInterpN S.carrier N (Insert.insert p Λ') D := by
  by_cases hpΛ : p ∈ Λ'
  · rwa [insert_eq_of_mem hpΛ]
  have hpS := h.subset hp
  have hSo := S.isOpen_carrier
  have hmeas : ∀ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier →
      MeasOn S.carrier (S.carrier.indicator f) := fun f hf ↦
    measOn_of_holo hSo (hf.congr fun x hx ↦ indicator_of_mem hx _)
  obtain ⟨F₀, hF₀, hF₀N, hF₀p⟩ := h.multiplier {p} (singleton_subset_iff.2 hpS)
    isCompact_singleton
  have hF₀S : N (S.carrier.indicator F₀) < ⊤ := by
    refine (h.norm.mono _ _ (hmeas F₀ hF₀) fun x hx ↦ ?_).trans_lt hF₀N
    rw [indicator_of_mem hx]
  obtain ⟨b, hb, hbp, ⟨C, hC⟩, hbc⟩ := h.blaschke p hpS
  -- the points of `Λ'` are far from `p`
  obtain ⟨ε, hε, hd⟩ := h.separated
  obtain ⟨c, hc, hbl⟩ := hbc ε hε
  have hbΛ : ∀ l ∈ Λ', c ≤ ‖b l‖ := by
    intro l hl
    have hlS := h.subset (hΛ' hl)
    refine hbl l hlS (le_of_not_gt fun hlt ↦ ?_)
    have hne : p ≠ l := fun e ↦ hpΛ (e ▸ hl)
    exact (show Disjoint (hypDisc S.carrier p ε) (hypDisc S.carrier l ε) from
      hd hp (hΛ' hl) hne).le_bot ⟨⟨hlS, hlt⟩,
      ⟨hlS, by rw [hypEDist_self]; exact ENNReal.ofReal_pos.2 hε⟩⟩
  have hb0 : ∀ l ∈ Λ', b l ≠ 0 := fun l hl ↦ norm_pos_iff.1 (hc.trans_le (hbΛ l hl))
  have hv : D (Λ'.indicator fun x ↦ F₀ x / b x) < ⊤ := by
    refine lt_of_le_of_lt (b := D (((c⁻¹ : ℝ) : ℂ) • Λ.indicator F₀)) ?_
      ((h.data.smul_le _ _ trivial).trans_lt
        (ENNReal.mul_lt_top eNorm_lt_top (h.data_lt_top hF₀ hF₀S)))
    refine h.data.mono _ _ trivial fun x hx ↦ ?_
    rw [Pi.smul_apply, indicator_of_mem hx, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    by_cases hx' : x ∈ Λ'
    · rw [indicator_of_mem hx', norm_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hc (hbΛ x hx')
    · rw [indicator_of_notMem hx', norm_zero]
      exact mul_nonneg (inv_nonneg.2 hc.le) (norm_nonneg _)
  obtain ⟨f₁, hf₁, hf₁N, hf₁v⟩ := hI _ hv
  -- `G` vanishes on `Λ'` and not at `p`
  set G : X → ℂ := fun x ↦ F₀ x - b x * f₁ x with hG
  have hGd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G S.carrier := fun x hx ↦
    (hF₀ x hx).sub ((hb x hx).mul (hf₁ x hx))
  have hG0 : ∀ l ∈ Λ', G l = 0 := fun l hl ↦ by
    simp only [hG, hf₁v l hl, mul_div_cancel₀ _ (hb0 l hl), sub_self]
  have hGp : G p ≠ 0 := by simpa [hG, hbp] using hF₀p p rfl
  -- finiteness of the norms
  have hadd : ∀ (f g : X → ℂ) (a : ℂ), MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier →
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g S.carrier → N (S.carrier.indicator f) < ⊤ →
      N (S.carrier.indicator g) < ⊤ → ∀ u : X → ℂ, MeasOn S.carrier u →
      (∀ x ∈ S.carrier, ‖u x‖ ≤ ‖f x‖ + ‖a‖ * ‖g x‖) → N u < ⊤ := by
    intro f g a hf hg hfN hgN u hu hle
    have hag : MeasOn S.carrier (a • S.carrier.indicator g) := by
      unfold MeasOn
      rw [indicator_complex_smul]
      exact (hmeas g hg).const_smul a
    have hle' : N u ≤ ∑ j : Fin 2, N (![S.carrier.indicator f, a • S.carrier.indicator g] j) := by
      refine h.norm.le_sum _ hu (fun j _ ↦ ?_) fun x hx ↦ ?_
      · fin_cases j
        exacts [hmeas f hf, hag]
      · simpa [Fin.sum_univ_two, indicator_of_mem hx] using hle x hx
    rw [Fin.sum_univ_two] at hle'
    exact hle'.trans_lt (ENNReal.add_lt_top.2 ⟨hfN,
      (h.norm.smul_le a _ (hmeas g hg)).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hgN)⟩)
  have hGN : N (S.carrier.indicator G) < ⊤ := by
    refine hadd F₀ f₁ (C : ℂ) hF₀ hf₁ hF₀S hf₁N _ (hmeas G hGd) fun x hx ↦ ?_
    rw [indicator_of_mem hx]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((hC x hx).trans (Real.le_norm_self _)) (norm_nonneg _)
  intro w hw
  have hw' : D (Λ'.indicator w) < ⊤ := by
    refine lt_of_le_of_lt (h.data.mono _ _ trivial fun x _ ↦ ?_) hw
    exact norm_indicator_le_of_subset (subset_insert _ _) _ _
  obtain ⟨f, hf, hfN, hfw⟩ := hI w hw'
  set a := (w p - f p) / G p with ha
  have hFd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ f x + a * G x) S.carrier := fun x hx ↦
    (hf x hx).add (mdifferentiableWithinAt_const.mul (hGd x hx))
  refine ⟨fun x ↦ f x + a * G x, hFd, ?_, fun l hl ↦ ?_⟩
  · refine hadd f G a hf hGd hfN hGN _ (hmeas _ hFd) fun x hx ↦ ?_
    rw [indicator_of_mem hx, ← norm_mul]
    exact norm_add_le _ _
  · rcases mem_insert_iff.1 hl with rfl | hl
    · change f l + a * G l = w l
      rw [ha, div_mul_cancel₀ _ hGp, add_sub_cancel]
    · change f l + a * G l = w l
      rw [hG0 l hl, mul_zero, add_zero, hfw l hl]

end FRS
