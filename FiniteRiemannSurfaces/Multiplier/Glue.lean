/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.GoodPair
public import FiniteRiemannSurfaces.Multiplier.Annulus

/-!
# Gluing functions given near the ends (blueprint M09, G3)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X}

omit [MeasurableSpace X] [BorelSpace X] in
/-- A Cousin problem on the two-set covers of the collars: functions `h i` given on thin annuli
and bounded by `1` are differences of bounded holomorphic functions near the end and in the
core. The bound does not depend on the functions. -/
private theorem exists_splitting (hd : HasCompactDbar S.carrier)
    (hc : IsCompact (closure S.carrier)) (hf : HasFunction (closure S.carrier))
    (a b : Fin S.numEnds → ℝ) (hab : ∀ i, S.inner i < a i ∧ a i < b i ∧ b i < 1) :
    ∃ C : ℝ, ∃ O : Set X, IsOpen O ∧
      (∀ x ∈ S.carrier, x ∈ O ∨ ∃ i, x ∈ (S.collar i).source ∧ a i < ‖S.collar i x‖) ∧
      (∀ x ∈ S.carrier, (∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < b i) → x ∈ O) ∧
      ∀ h : Fin S.numEnds → ℂ → ℂ,
        (∀ i ζ, a i < ‖ζ‖ → ‖ζ‖ < b i → DifferentiableAt ℂ (h i) ζ ∧ ‖h i ζ‖ ≤ 1) →
        ∃ (G₀ : X → ℂ) (G : Fin S.numEnds → X → ℂ),
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G₀ (O ∩ S.carrier) ∧
          (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G i)
            ((S.collar i).source ∩ S.collar i ⁻¹' {ζ | a i < ‖ζ‖} ∩ S.carrier)) ∧
          (∀ x ∈ O ∩ S.carrier, ‖G₀ x‖ ≤ C) ∧
          (∀ i, ∀ x ∈ (S.collar i).source, a i < ‖S.collar i x‖ → x ∈ S.carrier →
            ‖G i x‖ ≤ C) ∧
          ∀ i, ∀ x ∈ (S.collar i).source, a i < ‖S.collar i x‖ → x ∈ O → x ∈ S.carrier →
            ‖S.collar i x‖ < b i ∧ G i x - G₀ x = h i (S.collar i x) := by
  classical
  have ha1 : ∀ i, a i < 1 := fun i ↦ (hab i).2.1.trans (hab i).2.2
  have hia : ∀ i, S.inner i < a i := fun i ↦ (hab i).1
  -- the cover
  set V : Fin S.numEnds → Set X := fun i ↦
    (S.collar i).source ∩ S.collar i ⁻¹' {ζ | a i < ‖ζ‖}
  set W : Fin S.numEnds → Set X := fun i ↦ (S.collar i).symm '' {ζ | b i ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1}
  have hann : ∀ i, {ζ : ℂ | b i ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} ⊆ (S.collar i).target := fun i ζ hζ ↦ by
    rw [S.collar_target i]
    exact ⟨((hia i).trans (hab i).2.1).trans_le hζ.1,
      hζ.2.trans_lt ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
  have hWc : ∀ i, IsCompact (W i) := fun i ↦ by
    refine IsCompact.image_of_continuousOn ?_ ((S.collar i).continuousOn_symm.mono (hann i))
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz ↦ by simpa using hz.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hW : ∀ i, ∀ x ∈ (S.collar i).source, b i ≤ ‖S.collar i x‖ → ‖S.collar i x‖ ≤ 1 →
      x ∈ W i := fun i x hx h1 h2 ↦ ⟨S.collar i x, ⟨h1, h2⟩, (S.collar i).left_inv hx⟩
  have hVo : ∀ i, IsOpen (V i) := fun i ↦
    (S.collar i).isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm)
  set U : Option (Fin S.numEnds) → Set X := fun o ↦ o.elim (⋃ i, W i)ᶜ V
  have hUo : ∀ o, IsOpen (U o) := fun o ↦ by
    cases o with
    | none => exact (isClosed_iUnion_of_finite fun i ↦ (hWc i).isClosed).isOpen_compl
    | some i => exact hVo i
  have hfr1 : ∀ x ∈ frontier S.carrier, ∃ i, x ∈ (S.collar i).source ∧ ‖S.collar i x‖ = 1 := by
    intro x hx
    rw [S.frontier_eq, mem_iUnion] at hx
    exact hx
  have hcov : closure S.carrier ⊆ ⋃ o, U o := fun x hx ↦ by
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · by_cases h : x ∈ ⋃ i, W i
      · obtain ⟨i, ζ, hζ, rfl⟩ := mem_iUnion.1 h
        refine mem_iUnion.2 ⟨some i, (S.collar i).map_target (hann i hζ), ?_⟩
        change a i < ‖S.collar i ((S.collar i).symm ζ)‖
        rw [(S.collar i).right_inv (hann i hζ)]
        exact ((hab i).2.1).trans_le hζ.1
      · exact mem_iUnion.2 ⟨none, h⟩
    · obtain ⟨i, h1, h2⟩ := hfr1 x hx
      exact mem_iUnion.2 ⟨some i, h1, show a i < ‖S.collar i x‖ by rw [h2]; exact ha1 i⟩
  have hdisj : ∀ i j x, x ∈ V i → x ∈ V j → i = j := fun i j x hi hj ↦ by
    by_contra h
    exact (S.disjoint_collar h).ne_of_mem hi.1 hj.1 rfl
  have hfr : ∀ o o', o ≠ o' → U o ∩ U o' ∩ frontier S.carrier = ∅ := by
    have hnone : ∀ x ∈ U none, x ∉ frontier S.carrier := fun x hx h ↦ by
      obtain ⟨i, h1, h2⟩ := hfr1 x h
      refine hx (mem_iUnion.2 ⟨i, hW i x h1 ?_ h2.le⟩)
      rw [h2]
      exact (hab i).2.2.le
    intro o o' h
    refine eq_empty_of_forall_notMem fun x ⟨⟨h1, h2⟩, h3⟩ ↦ ?_
    cases o with
    | none => exact hnone x h1 h3
    | some i =>
      cases o' with
      | none => exact hnone x h2 h3
      | some j => exact h (congrArg some (hdisj i j x h1 h2))
  obtain ⟨C₀, hC₀⟩ := exists_bounded_cousin S.isOpen_carrier hc hf hd hUo hcov hfr
  refine ⟨C₀, U none, hUo none, fun x hx ↦ ?_, fun x _ h ↦ ?_, fun h hh ↦ ?_⟩
  · obtain ⟨o, ho⟩ := mem_iUnion.1 (hcov (subset_closure hx))
    cases o with
    | none => exact Or.inl ho
    | some i => exact Or.inr ⟨i, ho.1, ho.2⟩
  · intro hW'
    obtain ⟨i, ζ, hζ, rfl⟩ := mem_iUnion.1 hW'
    have := h i ((S.collar i).map_target (hann i hζ))
    rw [(S.collar i).right_inv (hann i hζ)] at this
    exact lt_irrefl _ (this.trans_le hζ.1)
  -- the cocycle
  set w : Option (Fin S.numEnds) → X → ℂ :=
    fun o x ↦ o.elim 0 fun i ↦ h i (S.collar i x)
  have hmem : ∀ i x, x ∈ U (some i) → x ∈ U none → x ∈ S.carrier →
      a i < ‖S.collar i x‖ ∧ ‖S.collar i x‖ < b i := fun i x h1 h2 h3 ↦ by
    refine ⟨h1.2, lt_of_not_ge fun h ↦ h2 (mem_iUnion.2 ⟨i, hW i x h1.1 h ?_⟩)⟩
    exact ((S.mem_carrier_iff i x h1.1).1 h3).le
  have hchart : ∀ i, ∀ x ∈ (S.collar i).source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (S.collar i) x :=
    fun i x hx ↦ ((contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
      one_ne_zero).mdifferentiableAt ((S.collar i).open_source.mem_nhds hx)
  have hcomp : ∀ i (φ : ℂ → ℂ) (x : X), x ∈ (S.collar i).source →
      DifferentiableAt ℂ φ (S.collar i x) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ φ (S.collar i y)) x :=
    fun i φ x hx hφ ↦ hφ.mdifferentiableAt.comp x (hchart i x hx)
  have hwd : ∀ i x, x ∈ (S.collar i).source → a i < ‖S.collar i x‖ → ‖S.collar i x‖ < b i →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (w (some i)) x := fun i x hx h1 h2 ↦
    hcomp i (h i) x hx (hh i _ h1 h2).1
  have hwd' : ∀ o o', o ≠ o' → ∀ x ∈ U o ∩ U o' ∩ S.carrier,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (w o) x ∧ ‖w o x - w o' x‖ ≤ 1 := by
    have key : ∀ i, ∀ x ∈ U (some i), x ∈ U none → x ∈ S.carrier →
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (w (some i)) x ∧ ‖w (some i) x‖ ≤ 1 := by
      intro i x h1 h2 h3
      obtain ⟨h4, h5⟩ := hmem i x h1 h2 h3
      exact ⟨hwd i x h1.1 h4 h5, (hh i _ h4 h5).2⟩
    intro o o' h x ⟨⟨h1, h2⟩, h3⟩
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl h
      | some i =>
        refine ⟨mdifferentiableAt_const, ?_⟩
        have e : w none x - w (some i) x = -w (some i) x := zero_sub _
        rw [e, norm_neg]
        exact (key i x h2 h1 h3).2
    | some i =>
      cases o' with
      | none =>
        have e : w (some i) x - w none x = w (some i) x := sub_zero _
        rw [e]
        exact key i x h1 h2 h3
      | some j => exact absurd (congrArg some (hdisj i j x h1 h2)) h
  obtain ⟨G, hGd, hGb, hGc⟩ := hC₀ (fun o o' x ↦ w o x - w o' x) (fun o o' ↦ by
      rcases eq_or_ne o o' with rfl | h
      · exact (mdifferentiableOn_const (c := (0 : ℂ))).congr fun x _ ↦ sub_self _
      · intro x hx
        refine ((hwd' o o' h x hx).1.sub ?_).mdifferentiableWithinAt
        exact (hwd' o' o h.symm x ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩).1)
    (fun o o' x hx ↦ by
      rcases eq_or_ne o o' with rfl | h
      · simp
      · exact (hwd' o o' h x hx).2)
    (fun _ _ _ _ _ ↦ by ring)
  have hmemU : ∀ i x, x ∈ (S.collar i).source → a i < ‖S.collar i x‖ → x ∈ U (some i) :=
    fun i x h1 h2 ↦ ⟨h1, h2⟩
  refine ⟨G none, fun i ↦ G (some i), hGd none, fun i ↦ hGd (some i), hGb none,
    fun i x h1 h2 h3 ↦ hGb (some i) x ⟨hmemU i x h1 h2, h3⟩, fun i x h1 h2 h3 h4 ↦ ?_⟩
  refine ⟨(hmem i x (hmemU i x h1 h2) h3 h4).2, ?_⟩
  have := hGc (some i) none x ⟨⟨hmemU i x h1 h2, h3⟩, h4⟩
  rw [this]
  exact sub_zero _

/-- Powers of `r` are bounded above and below for `r` in finitely many intervals `[α i, 1)`. -/
private theorem exists_zpow_bounds {n : ℕ} (α' : Fin n → ℝ) (hα'0 : ∀ i, 0 < α' i)
    (k : Fin n → ℤ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ i (r : ℝ), α' i ≤ r → r < 1 →
      D⁻¹ ≤ r ^ (-(k i)) ∧ r ^ (-(k i)) ≤ D := by
  set D : ℝ := 1 + ∑ i, (α' i ^ (k i).natAbs)⁻¹
  have hD1 : 1 ≤ D := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ inv_nonneg.2 (pow_nonneg (hα'0 i).le _))
  refine ⟨D, hD1, fun i r h1 h2 ↦ ?_⟩
  have hr : 0 < r := (hα'0 i).trans_le h1
  set n := (k i).natAbs
  have hn : α' i ^ n ≤ r ^ n := pow_le_pow_left₀ (hα'0 i).le h1 _
  have hrn : r ^ n ≤ 1 := pow_le_one₀ hr.le h2.le
  have hp : 0 < α' i ^ n := pow_pos (hα'0 i) _
  have hDn : (α' i ^ n)⁻¹ ≤ D := by
    have := Finset.single_le_sum (f := fun i ↦ (α' i ^ (k i).natAbs)⁻¹)
      (fun j _ ↦ inv_nonneg.2 (pow_nonneg (hα'0 j).le _)) (Finset.mem_univ i)
    linarith
  have hinv : D⁻¹ ≤ α' i ^ n := inv_le_of_inv_le₀ hp hDn
  have h1r : 1 ≤ (r ^ n)⁻¹ := (one_le_inv₀ (pow_pos hr _)).2 hrn
  rcases Int.natAbs_eq (k i) with h | h
  · have e : r ^ (-(k i)) = (r ^ n)⁻¹ := by rw [h, zpow_neg, zpow_natCast]
    rw [e]
    exact ⟨(inv_le_one_of_one_le₀ hD1).trans h1r, (inv_anti₀ hp hn).trans hDn⟩
  · have e : r ^ (-(k i)) = r ^ n := by rw [h, neg_neg, zpow_natCast]
    rw [e]
    exact ⟨hinv.trans hn, hrn.trans hD1⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Gluing functions given near the ends into one holomorphic function on the surface, comparable
to them near the ends and to `1` in the core: a Cousin II problem. -/
theorem exists_glue (hd : HasCompactDbar S.carrier) (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier))
    (α α' β : Fin S.numEnds → ℝ) (g : Fin S.numEnds → ℂ → ℂ)
    (hα : ∀ i, S.inner i < α i ∧ α i < α' i ∧ α' i < β i ∧ β i < 1)
    (hg : ∀ i, DifferentiableOn ℂ (g i) {ζ | α i < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (h0 : ∀ i, ∀ ζ : ℂ, α i < ‖ζ‖ → ‖ζ‖ < β i → g i ζ ≠ 0) :
    ∃ F : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F S.carrier ∧ ∃ C : ℝ, 1 ≤ C ∧
      (∀ i, ∀ x ∈ (S.collar i).source, α' i ≤ ‖S.collar i x‖ → ‖S.collar i x‖ < 1 →
        C⁻¹ * ‖g i (S.collar i x)‖ ≤ ‖F x‖ ∧ ‖F x‖ ≤ C * ‖g i (S.collar i x)‖) ∧
      ∀ x ∈ S.carrier, (∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i) →
        C⁻¹ ≤ ‖F x‖ ∧ ‖F x‖ ≤ C := by
  classical
  have hα0 : ∀ i, 0 < α i := fun i ↦ (S.inner_mem i).1.trans (hα i).1
  have hsub : ∀ i, {ζ : ℂ | α i < ‖ζ‖ ∧ ‖ζ‖ < β i} ⊆ {ζ : ℂ | α i < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
    fun i ζ hζ ↦ ⟨hζ.1, hζ.2.trans (hα i).2.2.2⟩
  choose k L hL hgL using fun i ↦ exists_zpow_mul_exp (hα0 i) ((hg i).mono (hsub i)) (h0 i)
  set a : Fin S.numEnds → ℝ := fun i ↦ (α i + α' i) / 2 with ha_def
  set b : Fin S.numEnds → ℝ := fun i ↦ (α' i + β i) / 2 with hb_def
  have hab : ∀ i, α i < a i ∧ a i < α' i ∧ α' i < b i ∧ b i < β i := fun i ↦ by
    obtain ⟨-, h1, h2, -⟩ := hα i
    simp only [ha_def, hb_def]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hia : ∀ i, S.inner i < a i := fun i ↦ (hα i).1.trans (hab i).1
  obtain ⟨C₀, O, hOo, hOcov, hOcore, hsplit⟩ := exists_splitting hd hc hf a b
    fun i ↦ ⟨hia i, (hab i).2.1.trans (hab i).2.2.1, (hab i).2.2.2.trans (hα i).2.2.2⟩
  -- the bound of the logarithms
  have hLc : ∀ i, ∃ m : ℝ, ∀ ζ : ℂ, a i ≤ ‖ζ‖ → ‖ζ‖ ≤ b i → ‖L i ζ‖ ≤ m := fun i ↦ by
    have hK : IsCompact {ζ : ℂ | a i ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ b i} := by
      refine (isCompact_closedBall (0 : ℂ) (b i)).of_isClosed_subset ?_ fun z hz ↦ by
        simpa using hz.2
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    obtain ⟨m, hm⟩ := hK.exists_bound_of_continuousOn ((hL i).continuousOn.mono
      (fun z hz ↦ ⟨(hab i).1.trans_le hz.1, hz.2.trans_lt (hab i).2.2.2⟩))
    exact ⟨m, fun ζ h1 h2 ↦ hm ζ ⟨h1, h2⟩⟩
  choose m hm using hLc
  set M : ℝ := 1 + ∑ i, |m i|
  have hM : 0 < M := by positivity
  have hmM : ∀ i, m i ≤ M := fun i ↦ by
    have := Finset.single_le_sum (f := fun i ↦ |m i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
    linarith [le_abs_self (m i)]
  have hopenA : ∀ r s : ℝ, IsOpen {ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < s} := fun r s ↦
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  obtain ⟨G₀, G, hG₀d, hGd, hG₀b, hGb, hGc⟩ := hsplit (fun i ζ ↦ L i ζ / M) fun i ζ h1 h2 ↦ by
    refine ⟨((hL i).differentiableAt ((hopenA _ _).mem_nhds
      ⟨(hab i).1.trans h1, h2.trans (hab i).2.2.2⟩)).div_const _, ?_⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le]
    exact (div_le_one hM).2 ((hm i _ h1.le h2.le).trans (hmM i))
  set V : Fin S.numEnds → Set X := fun i ↦
    (S.collar i).source ∩ S.collar i ⁻¹' {ζ | a i < ‖ζ‖}
  have hVo : ∀ i, IsOpen (V i) := fun i ↦
    (S.collar i).isOpen_inter_preimage (isOpen_lt continuous_const continuous_norm)
  have hdisj : ∀ i j x, x ∈ V i → x ∈ V j → i = j := fun i j x hi hj ↦ by
    by_contra h
    exact (S.disjoint_collar h).ne_of_mem hi.1 hj.1 rfl
  have hchart : ∀ i, ∀ x ∈ (S.collar i).source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (S.collar i) x :=
    fun i x hx ↦ ((contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
      one_ne_zero).mdifferentiableAt ((S.collar i).open_source.mem_nhds hx)
  have hcomp : ∀ i (φ : ℂ → ℂ) (x : X), x ∈ (S.collar i).source →
      DifferentiableAt ℂ φ (S.collar i x) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ φ (S.collar i y)) x :=
    fun i φ x hx hφ ↦ hφ.mdifferentiableAt.comp x (hchart i x hx)
  -- the function
  set Fn : X → ℂ := fun x ↦ Complex.exp (-(M * G₀ x))
  set Fe : Fin S.numEnds → X → ℂ := fun i x ↦ S.collar i x ^ (-(k i)) * g i (S.collar i x) *
    Complex.exp (-(M * G i x))
  set F : X → ℂ := fun x ↦ if h : ∃ i, x ∈ V i then Fe h.choose x else Fn x
  have hFV : ∀ i, ∀ x ∈ V i, F x = Fe i x := fun i x hx ↦ by
    have h : ∃ j, x ∈ V j := ⟨i, hx⟩
    simp only [F, dite_eq_left h]
    rw [hdisj _ _ x h.choose_spec hx]
  have hagree : ∀ i x, x ∈ V i → x ∈ O → x ∈ S.carrier → Fe i x = Fn x := by
    intro i x h1 h2 h3
    have h4 : a i < ‖S.collar i x‖ := h1.2
    obtain ⟨h5, hc'⟩ := hGc i x h1.1 h4 h2 h3
    have hz : S.collar i x ≠ 0 :=
      norm_pos_iff.1 ((hα0 i).trans ((hab i).1.trans h4))
    have he := hgL i (S.collar i x) ((hab i).1.trans h4) (h5.trans (hab i).2.2.2)
    have hLG : L i (S.collar i x) = M * G i x - M * G₀ x := by
      have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      rw [← mul_sub, hc', mul_div_cancel₀ _ hMC]
    simp only [Fe, Fn]
    rw [he, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ hz), hLG, ← Complex.exp_add]
    congr 1
    ring
  have hFn' : ∀ x ∈ O ∩ S.carrier, F x = Fn x := fun x hx ↦ by
    by_cases h : ∃ i, x ∈ V i
    · obtain ⟨i, hi⟩ := h
      rw [hFV i x hi, hagree i x hi hx.1 hx.2]
    · simp only [F, dite_eq_right h]
  have hFd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F S.carrier := by
    have hOS : IsOpen (O ∩ S.carrier) := hOo.inter S.isOpen_carrier
    have hexp : Differentiable ℂ fun z : ℂ ↦ Complex.exp (-(M * z)) := by fun_prop
    intro x hx
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    by_cases h : ∃ i, x ∈ V i
    · obtain ⟨i, hi⟩ := h
      have h1 : ‖S.collar i x‖ < 1 := (S.mem_carrier_iff i x hi.1).1 hx
      have h2 : α i < ‖S.collar i x‖ := (hab i).1.trans hi.2
      have hz : S.collar i x ≠ 0 := norm_pos_iff.1 ((hα0 i).trans h2)
      have hd1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun y ↦ S.collar i y ^ (-(k i)) * g i (S.collar i y)) x :=
        hcomp i (fun ζ ↦ ζ ^ (-(k i)) * g i ζ) x hi.1
          ((differentiableAt_zpow.2 (Or.inl hz)).mul
            ((hg i).differentiableAt ((hopenA _ _).mem_nhds ⟨h2, h1⟩)))
      have hd2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ Complex.exp (-(M * G i y))) x :=
        (hexp _).mdifferentiableAt.comp x ((hGd i).mdifferentiableAt
          (((hVo i).inter S.isOpen_carrier).mem_nhds ⟨hi, hx⟩))
      refine (hd1.mul hd2).congr_of_eventuallyEq ?_
      filter_upwards [(hVo i).mem_nhds hi] with y hy
      rw [hFV i y hy]
      rfl
    · have hn : x ∈ O := (hOcov x hx).resolve_right h
      have hd0 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Fn x :=
        (hexp _).mdifferentiableAt.comp x (hG₀d.mdifferentiableAt (hOS.mem_nhds ⟨hn, hx⟩))
      refine hd0.congr_of_eventuallyEq ?_
      filter_upwards [hOS.mem_nhds ⟨hn, hx⟩] with y hy
      exact hFn' y hy
  -- the bounds
  set C₁ : ℝ := max C₀ 0
  set E : ℝ := Real.exp (M * C₁) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hM.le (le_max_right _ _))
  have hexpb : ∀ z : ℂ, ‖z‖ ≤ C₀ →
      E⁻¹ ≤ ‖Complex.exp (-(M * z))‖ ∧ ‖Complex.exp (-(M * z))‖ ≤ E := fun z hz ↦ by
    have h1 : |z.re| ≤ C₁ := (Complex.abs_re_le_norm _).trans (hz.trans (le_max_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hM.le
    rw [← abs_of_pos hM, ← abs_mul, abs_of_pos hM] at h2
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    rw [Complex.norm_exp, hE, ← Real.exp_neg, Complex.neg_re, Complex.re_ofReal_mul]
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hα'0 : ∀ i, 0 < α' i := fun i ↦ (hα0 i).trans (hα i).2.1
  obtain ⟨D, hD1, hDk⟩ := exists_zpow_bounds α' hα'0 k
  have hD0 : 0 < D := one_pos.trans_le hD1
  have hE0 : 0 < E := one_pos.trans_le hE1
  refine ⟨F, hFd, D * E, one_le_mul_of_one_le_of_one_le hD1 hE1, fun i x hx h1 h2 ↦ ?_,
    fun x hx h ↦ ?_⟩
  · have hxV : x ∈ V i := ⟨hx, (hab i).2.1.trans_le h1⟩
    have hxS : x ∈ S.carrier := (S.mem_carrier_iff i x hx).2 h2
    obtain ⟨e1, e2⟩ := hexpb _ (hGb i x hx hxV.2 hxS)
    obtain ⟨d1, d2⟩ := hDk i _ h1 h2
    have hr : 0 ≤ ‖S.collar i x‖ ^ (-(k i)) := zpow_nonneg (norm_nonneg _) _
    have hF : ‖F x‖ = ‖S.collar i x‖ ^ (-(k i)) * ‖Complex.exp (-(M * G i x))‖
        * ‖g i (S.collar i x)‖ := by
      rw [hFV i x hxV]
      simp only [Fe, norm_mul, norm_zpow]
      ring
    rw [hF, mul_inv]
    refine ⟨mul_le_mul_of_nonneg_right ?_ (norm_nonneg _),
      mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)⟩
    · exact mul_le_mul d1 e1 (inv_nonneg.2 hE0.le) hr
    · exact mul_le_mul d2 e2 (norm_nonneg _) hD0.le
  · have hn : x ∈ O := hOcore x hx fun i hi ↦ (h i hi).trans (hab i).2.2.1
    obtain ⟨e1, e2⟩ := hexpb _ (hG₀b x ⟨hn, hx⟩)
    have hDE : E ≤ D * E := le_mul_of_one_le_left hE0.le hD1
    rw [hFn' x ⟨hn, hx⟩]
    exact ⟨(inv_anti₀ hE0 hDE).trans e1, e2.trans hDE⟩

end FRS
