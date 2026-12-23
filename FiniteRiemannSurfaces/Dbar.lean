/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Dbar.Local

/-!
# Theorem 6: weighted estimates for `∂̄` on the surface (blueprint M10)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ}
  {μ : Measure X} {Λ : Set X}

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- Outside the funnels of radius `ρ i < 1` the surface lies in a compact subset of it. -/
private theorem exists_compact_compl_funnels (hc : IsCompact (closure S.carrier))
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

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
/-- Subtracting from `η` the `∂̄` of the solutions `v i` near the ends: the remainder vanishes
where one of the solutions is exact, and its length exceeds that of `η` by at most the errors. -/
private theorem length_sub_sum_dbar {ρ : Fin S.numEnds → ℝ} (hρ : ∀ i, S.inner i < ρ i)
    {η : Form01 X} {v h : Fin S.numEnds → X → ℂ}
    (hv0 : ∀ i, ∀ x ∈ S.carrier, x ∉ S.funnel i (S.inner i) → ∀ e ∈ charts X, x ∈ e.source →
      (Form01.dbar (v i)).coeff e x = 0)
    (hlen : ∀ i, ∀ x ∈ S.funnel i (S.inner i), (η - Form01.dbar (v i)).length S.carrier x
      ≤ η.length S.carrier x + ENNReal.ofReal ‖h i x‖)
    (hzero : ∀ i, ∀ x ∈ S.funnel i (ρ i), (η - Form01.dbar (v i)).coeff (S.collar i) x = 0)
    {x : X} (hx : x ∈ S.carrier) :
    (η - ∑ i, Form01.dbar (v i)).length S.carrier x
        ≤ η.length S.carrier x + ∑ i, ENNReal.ofReal ‖h i x‖ ∧
      ((∃ j, x ∈ S.funnel j (ρ j)) → (η - ∑ i, Form01.dbar (v i)).length S.carrier x = 0) := by
  set ηk := η - ∑ i, Form01.dbar (v i)
  -- near the end `j` only the `j`-th term is present
  have hone : ∀ j, x ∈ S.funnel j (S.inner j) → ∀ e ∈ charts X, x ∈ e.source →
      ηk.coeff e x = (η - Form01.dbar (v j)).coeff e x := by
    intro j hxj e he hxe
    change η.coeff e x - (∑ i, Form01.dbar (v i)).coeff e x
      = η.coeff e x - (Form01.dbar (v j)).coeff e x
    rw [Form01.coeff_sum, Finset.sum_eq_single j _ (by simp)]
    intro i _ hij
    refine hv0 i x hx (fun hx' ↦ ?_) e he hxe
    exact (S.disjoint_collar hij).ne_of_mem hx'.1 hxj.1 rfl
  have hch := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x
  have hxc := mem_chart_source ℂ x
  constructor
  · by_cases hxf : ∃ j, x ∈ S.funnel j (S.inner j)
    · obtain ⟨j, hj⟩ := hxf
      have e : ηk.length S.carrier x = (η - Form01.dbar (v j)).length S.carrier x := by
        rw [Form01.length, Form01.length, hone j hj _ hch hxc]
      rw [e]
      refine (hlen j x hj).trans (add_le_add le_rfl ?_)
      exact Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal ‖h i x‖)
        (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    · have hfar : ηk.coeff (chartAt ℂ x) x = η.coeff (chartAt ℂ x) x := by
        change η.coeff _ x - (∑ i, Form01.dbar (v i)).coeff _ x = _
        rw [Form01.coeff_sum, Finset.sum_eq_zero fun i _ ↦
          hv0 i x hx (not_exists.1 hxf i) _ hch hxc, sub_zero]
      have e : ηk.length S.carrier x = η.length S.carrier x := by
        rw [Form01.length, Form01.length, hfar]
      rw [e]
      exact le_self_add
  · rintro ⟨j, hj⟩
    have hjr := FiniteSurface.funnel_anti (hρ j).le hj
    rw [Form01.length_eq (S.collar_mem j) hj.1, hone j hjr _ (S.collar_mem j) hj.1, hzero j x hj,
      norm_zero, ENNReal.ofReal_zero, ENNReal.zero_div]

/-- If the length of `ξ` is at most that of `η` plus errors `h i` of bounded norm, then the norm
of the length of `ξ` is bounded by that of `η`. -/
private theorem norm_lengthC_le_of_length_le (hc : IsCompact (closure S.carrier))
    (hf : HasFunction (closure S.carrier)) {N : (X → ℂ) → ℝ≥0∞}
    (hN : IsWeightedNorm S.carrier N) {ι : Type} [Fintype ι] {ξ η : Form01 X}
    (hξ : ξ.IsSmoothOn S.carrier) (hη : η.IsSmoothOn S.carrier) {h : ι → X → ℂ} {b : ι → ℝ≥0}
    (hhm : ∀ i, MeasOn S.carrier (h i))
    (hhN : ∀ i, N (h i) ≤ b i * N (η.lengthC S.carrier))
    (hle : ∀ x ∈ S.carrier, ξ.length S.carrier x
      ≤ η.length S.carrier x + ∑ i, ENNReal.ofReal ‖h i x‖) :
    N (ξ.lengthC S.carrier) ≤ (1 + ∑ i, b i : ℝ≥0) * N (η.lengthC S.carrier) := by
  classical
  set H : ι → X → ℂ := fun i x ↦ (‖h i x‖ : ℂ) with hH
  have hHm : ∀ i, MeasOn S.carrier (H i) := fun i ↦ by
    have e : S.carrier.indicator (H i) = fun x ↦ (‖S.carrier.indicator (h i) x‖ : ℂ) := by
      funext x
      by_cases hx : x ∈ S.carrier <;> simp [hx, hH]
    rw [MeasOn, e]
    exact Complex.measurable_ofReal.comp (Measurable.norm (hhm i))
  have hHN : ∀ i, N (H i) ≤ b i * N (η.lengthC S.carrier) := fun i ↦ by
    refine le_trans (hN.mono _ _ (hHm i) fun x _ ↦ ?_) (hhN i)
    simp [hH]
  have h1 : N (ξ.lengthC S.carrier) ≤ N (η.lengthC S.carrier + ∑ i, H i) := by
    refine hN.mono _ _ (measOn_lengthC hc hξ) fun x hx ↦ ?_
    have e : (η.lengthC S.carrier + ∑ i, H i) x
        = (((η.length S.carrier x).toReal + ∑ i, ‖h i x‖ : ℝ) : ℂ) := by
      rw [Pi.add_apply, Finset.sum_apply, Complex.ofReal_add, Complex.ofReal_sum]
      rfl
    have h0 : 0 ≤ (η.length S.carrier x).toReal + ∑ i, ‖h i x‖ :=
      add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    rw [e, Form01.lengthC, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg h0]
    refine ENNReal.toReal_le_of_le_ofReal h0 ((hle x hx).trans_eq ?_)
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), ENNReal.ofReal_toReal (length_ne_top hf η hx),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  refine h1.trans ((hN.add_le _ _ (measOn_lengthC hc hη)
    (MeasOn.sum _ fun i _ ↦ hHm i)).trans ?_)
  rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul, ENNReal.ofNNReal_finsetSum,
    Finset.sum_mul]
  exact add_le_add le_rfl ((hN.sum_le _ fun i _ ↦ hHm i).trans
    (Finset.sum_le_sum fun i _ ↦ hHN i))

/-- **Theorem 6** for a norm. -/
theorem theorem6N (hc : IsCompact (closure S.carrier)) (hf : HasFunction (closure S.carrier))
    (hd : HasCompactDbar S.carrier) {N : (X → ℂ) → ℝ≥0∞} {N' : Fin S.numEnds → (ℂ → ℂ) → ℝ≥0∞}
    (hN : IsWeightedNorm S.carrier N) (hN' : ∀ i, IsWeightedNorm (ball 0 1) (N' i))
    (hcmp : ∀ i, CompareNorm S i N (N' i)) (hdisc : ∀ i, ∃ C, HasDbarN (ball 0 1) (N' i) C)
    (hcore : CoreReduction S.carrier N) (hm : HasFiniteMultiplier S.carrier N) :
    ∃ C, HasDbarN S.carrier N C := by
  classical
  choose ρ hρr hρ1 a b hend using fun i ↦
    exists_end_solution hc hf hN (hN' i) i (hcmp i) (hdisc i)
  obtain ⟨K, hKS, hK, hKf⟩ := exists_compact_compl_funnels (S := S) hc hρ1
  obtain ⟨Cc, hcc⟩ := exists_core_solution hf hd hN hcore hm hKS hK
  refine ⟨∑ i, a i + Cc * (1 + ∑ i, b i), fun η hη hfin ↦ ?_⟩
  set B := N (η.lengthC S.carrier)
  choose v h hv hhm hvN hhN hv0 hlen hzero using fun i ↦ hend i η hη hfin
  set ηk := η - ∑ i, Form01.dbar (v i) with hηk
  have hηks : ηk.IsSmoothOn S.carrier := hη.sub (Form01.IsSmoothOn.sum fun i _ ↦
    Form01.isSmoothOn_dbar S.isOpen_carrier (hv i))
  have hrem := fun x (hx : x ∈ S.carrier) ↦ length_sub_sum_dbar hρr hv0 hlen hzero hx
  have hk0 : ∀ x ∈ S.carrier, x ∉ K → ηk.length S.carrier x = 0 := fun x hx hxK ↦
    (hrem x hx).2 (hKf x hx hxK)
  have hkN : N (ηk.lengthC S.carrier) ≤ (1 + ∑ i, b i : ℝ≥0) * B :=
    norm_lengthC_le_of_length_le hc hf hN hηks hη hhm hhN fun x hx ↦ (hrem x hx).1
  obtain ⟨w, hw, hwsol, hwN⟩ := hcc ηk hηks hk0
    (hkN.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin))
  have hsum : IsSmoothOn S.carrier (∑ i, v i) := by
    have e : (∑ i, v i) = fun x ↦ ∑ i, v i x := by
      funext x
      rw [Finset.sum_apply]
    rw [e]
    exact contMDiffOn_finsetSum fun i _ ↦ hv i
  refine ⟨∑ i, v i + w, ContMDiffOn.add hsum hw, ?_, ?_⟩
  · have := (isDbarSol_sum S.isOpen_carrier Finset.univ
      fun i _ ↦ (hv i).isDbarSol S.isOpen_carrier).add hwsol
    rwa [hηk, add_sub_cancel] at this
  · have hvm : ∀ i, MeasOn S.carrier (v i) := fun i ↦
      measOn_of_continuousOn S.isOpen_carrier (hv i).continuousOn
    refine (hN.add_le _ _ (MeasOn.sum _ fun i _ ↦ hvm i)
      (measOn_of_continuousOn S.isOpen_carrier hw.continuousOn)).trans ?_
    rw [ENNReal.coe_add, add_mul, ENNReal.ofNNReal_finsetSum, Finset.sum_mul, ENNReal.coe_mul,
      mul_assoc]
    exact add_le_add ((hN.sum_le _ fun i _ ↦ hvm i).trans (Finset.sum_le_sum fun i _ ↦ hvN i))
      (hwN.trans (mul_le_mul' le_rfl hkN))

omit [MeasurableSpace X] [BorelSpace X] in
/-- The reduction to bounded data is trivial for the sup norm. -/
theorem coreReduction_supNorm {V : Set X} (hV : IsOpen V) (hf : HasFunction (closure V))
    (hφ : ContinuousOn φ V) : CoreReduction V (supNorm V φ) := by
  intro K hKV hK
  obtain ⟨M, hM⟩ := hK.bddAbove_image (Real.continuous_exp.comp_continuousOn (hφ.mono hKV))
  refine ⟨K, hKV, hK, M.toNNReal, fun η hη h0 _ ↦ ⟨0, η, contMDiffOn_const, hη, ?_, ?_, h0, ?_⟩⟩
  · have e : supNorm V φ 0 = 0 := by simp [supNorm]
    rw [e]
    exact zero_le
  · intro e _ x _
    change η.coeff e x = dbar (fun _ ↦ 0) (e x) + η.coeff e x
    rw [dbar_const, zero_add]
  intro x hx
  by_cases hxK : x ∈ K
  swap
  · rw [h0 x hx hxK]
    exact zero_le
  obtain ⟨M', -, hM'⟩ := hη.exists_length_le hV hf hK hKV
  have hne : η.length V x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM' x hxK)
  set t := (η.length V x).toReal with ht
  have h1 : ENNReal.ofReal (t * Real.exp (-φ x)) ≤ supNorm V φ (η.lengthC V) := by
    refine le_trans (le_of_eq ?_) (le_iSup₂ x hx)
    rw [Form01.lengthC, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have h2 : Real.exp (φ x) ≤ M := hM ⟨x, hxK, rfl⟩
  calc η.length V x = ENNReal.ofReal (Real.exp (φ x) * (t * Real.exp (-φ x))) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ht,
          ENNReal.ofReal_toReal hne]
    _ ≤ ENNReal.ofReal M * supNorm V φ (η.lengthC V) := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal h2) h1

/-- The sup norm estimate on the disc, for the norms. -/
private theorem exists_hasDbarN_disc {φ' : ℂ → ℝ} {μ' : Measure ℂ} (h : IsDiscWeight φ' μ') :
    ∃ C, HasDbarN (ball 0 1) (supNorm (ball 0 1) φ') C := by
  obtain ⟨a, b, ha, hl, hu⟩ := h.bounds
  obtain ⟨C, hC0, hC⟩ := dbar_sup_disc (a := a) (b := b) ha
  refine ⟨(2 * C).toNNReal, fun η hη hfin ↦ ?_⟩
  set Bn := supNorm (ball 0 1) φ' (η.lengthC (ball 0 1))
  set B := Bn.toReal with hB
  obtain ⟨u, hud, hsol, hub⟩ := hC φ' μ' h.weight hl hu _ (contDiffOn_coeff_refl hη) (2 * B)
    (mul_nonneg two_pos.le ENNReal.toReal_nonneg) fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have h1 : ENNReal.ofReal (‖η.lengthC (ball 0 1) z‖ * Real.exp (-φ' z)) ≤ Bn :=
        le_iSup₂ (f := fun z _ ↦ ENNReal.ofReal (‖η.lengthC (ball 0 1) z‖ * Real.exp (-φ' z)))
          z hz
      set c := η.coeff (OpenPartialHomeomorph.refl ℂ) z with hc
      have h2 : ‖η.lengthC (ball 0 1) z‖ = ‖c‖ * (1 - ‖z‖ ^ 2) / 2 := by
        have h3 : 0 ≤ ‖c‖ * (1 - ‖z‖ ^ 2) / 2 := by positivity
        rw [Form01.lengthC, length_ball η hz1, ← hc, ENNReal.toReal_ofReal h3, Complex.norm_real,
          Real.norm_of_nonneg h3]
      rw [h2, ← ENNReal.ofReal_toReal hfin.ne,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← hB, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
      linarith
  refine ⟨u, contMDiffOn_iff_contDiffOn.2 hud, isDbarSol_ball hud hsol, iSup₂_le fun z hz ↦ ?_⟩
  have h1 := hub z hz
  have h2 : ‖u z‖ * Real.exp (-φ' z) ≤ 2 * C * B := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg two_pos.le hC0.le), ENNReal.ofReal_toReal hfin.ne]
  rfl

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- The sup norms of the surface and of the disc of an associated weight are comparable. -/
private theorem compareNorm_supNorm {i : Fin S.numEnds} {φ' : ℂ → ℝ} {μ' : Measure ℂ}
    (h : IsAssociatedWeight S i φ μ φ' μ') :
    CompareNorm S i (supNorm S.carrier φ) (supNorm (ball 0 1) φ') := by
  intro t ht
  obtain ⟨C, hC⟩ := h.abs_sub_le t ht
  refine ⟨(Real.exp C).toNNReal, fun f _ hf0 ↦ ?_⟩
  have hk : ((Real.exp C).toNNReal : ℝ≥0∞) = ENNReal.ofReal (Real.exp C) := rfl
  have hstep : ∀ a s s' : ℝ, 0 ≤ a → s' - s ≤ C →
      ENNReal.ofReal (a * Real.exp (-s))
        ≤ ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (a * Real.exp (-s')) := by
    intro a s s' ha hs
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) ha)
  rw [hk]
  constructor
  · refine iSup₂_le fun ζ _ ↦ ?_
    by_cases hζ : ζ ∈ {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1}
    swap
    · rw [indicator_of_notMem hζ, norm_zero, zero_mul, ENNReal.ofReal_zero]
      exact zero_le
    have hζt : ζ ∈ (S.collar i).target := by
      rw [S.collar_target i]
      exact ⟨ht.1.trans hζ.1, hζ.2.trans ((one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2)⟩
    set x := (S.collar i).symm ζ with hx
    have hxs : x ∈ (S.collar i).source := (S.collar i).map_target hζt
    have hψx : S.collar i x = ζ := (S.collar i).right_inv hζt
    have hxf : x ∈ S.funnel i t := ⟨hxs, by rw [hψx]; exact hζ⟩
    have hxS : x ∈ S.carrier := (S.mem_carrier_iff i x hxs).2 (hψx.symm ▸ hζ.2)
    have h1 := (abs_le.1 (hC x hxf)).1
    rw [hψx] at h1
    rw [indicator_of_mem hζ, Function.comp_apply, ← hx]
    refine (hstep _ _ (φ x) (norm_nonneg _) (by linarith)).trans (mul_le_mul' le_rfl ?_)
    exact le_iSup₂ (f := fun x _ ↦ ENNReal.ofReal (‖f x‖ * Real.exp (-φ x))) x hxS
  · refine iSup₂_le fun x hx ↦ ?_
    by_cases hxf : x ∈ S.funnel i t
    swap
    · rw [hf0 x hx hxf, norm_zero, zero_mul, ENNReal.ofReal_zero]
      exact zero_le
    have h1 := (abs_le.1 (hC x hxf)).2
    refine (hstep _ _ (φ' (S.collar i x)) (norm_nonneg _) h1).trans (mul_le_mul' le_rfl ?_)
    refine le_trans (le_of_eq ?_) (le_iSup₂ (S.collar i x) (mem_ball_zero_iff.2 hxf.2.2))
    rw [indicator_of_mem (show S.collar i x ∈ {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < 1} from hxf.2),
      Function.comp_apply, (S.collar i).left_inv hxf.1]

/-- **Theorem 6.** -/
theorem theorem6 (h : IsGoodPair S φ μ) : ∃ C : ℝ, 0 < C ∧ HasDbarSup S.carrier φ C := by
  have hφ : ContinuousOn φ S.carrier := h.weight.continuousOn S.isOpen_carrier
  choose φ' μ' h' using fun i ↦ exists_isAssociatedWeight S h.hasFunction
    h.weight h.bounded i
  have hm : HasFiniteMultiplier S.carrier (supNorm S.carrier φ) := fun K hKS hK ↦ by
    obtain ⟨f, hf, ⟨C, hC⟩, -, -, h0⟩ := lemma5 h K hKS hK
    refine ⟨f, hf, lt_of_le_of_lt (iSup₂_le fun x hx ↦ ?_) (ENNReal.ofReal_lt_top (r := C)), h0⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hC x hx
  obtain ⟨C, hC⟩ := theorem6N h.isCompact_closure h.hasFunction h.compactDbar
    (isWeightedNorm_supNorm hφ)
    (fun i ↦ isWeightedNorm_supNorm (h' i).weight.continuousOn)
    (fun i ↦ compareNorm_supNorm (h' i))
    (fun i ↦ exists_hasDbarN_disc (h' i).toIsDiscWeight)
    (coreReduction_supNorm S.isOpen_carrier h.hasFunction hφ) hm
  refine ⟨C + 1, by positivity, fun η hη B hB hlen ↦ ?_⟩
  have hN : supNorm S.carrier φ (η.lengthC S.carrier) ≤ ENNReal.ofReal B := by
    refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    rw [Form01.lengthC, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB (Real.exp_nonneg _)) (hlen x hx)
  obtain ⟨u, hu, hsol, huN⟩ := hC η hη (hN.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨u, hu, hsol, fun x hx ↦ ?_⟩
  have h1 : ENNReal.ofReal (‖u x‖ * Real.exp (-φ x)) ≤ ENNReal.ofReal (C * B) := by
    refine (le_iSup₂ (f := fun x _ ↦ ENNReal.ofReal (‖u x‖ * Real.exp (-φ x))) x hx).trans
      (huN.trans ((mul_le_mul' le_rfl hN).trans_eq ?_))
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hB), Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  exact mul_le_mul_of_nonneg_right (by linarith) hB

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] in
/-- M10, D2: a smooth function with small `∂̄` is close to a holomorphic function. -/
theorem HasDbarSup.exists_holomorphic {V : Set X} (hV : IsOpen V) {C : ℝ} (h : HasDbarSup V φ C)
    {p : X → ℂ} (hp : IsSmoothOn V p) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ V, (Form01.dbar p).length V x ≤ ENNReal.ofReal (B * Real.exp (φ x))) :
    ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧
      ∀ x ∈ V, ‖f x - p x‖ ≤ C * B * Real.exp (φ x) := by
  obtain ⟨u, -, hsol, hub⟩ := h _ (Form01.isSmoothOn_dbar hV hp) B hB hb
  refine ⟨p - u, (isDbarSol_zero_iff hV).1 ?_, fun x hx ↦ ?_⟩
  · have := (hp.isDbarSol hV).sub hsol
    rwa [sub_self] at this
  · rw [Pi.sub_apply, sub_sub_cancel_left, norm_neg]
    exact hub x hx

end FRS
