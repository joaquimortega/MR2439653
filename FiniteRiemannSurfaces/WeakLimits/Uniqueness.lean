/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.WeakLimits.Defs
public import FiniteRiemannSurfaces.Disc.Tools
public import TauCeti.Analysis.Complex.Annulus.ThreeCircles
public import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# A sampling set is a uniqueness set for every funnel (blueprint M12, B)

If `Λ` is a sampling set for `A_φ(S)`, then `Λ ∩ funnel` is a uniqueness set for the functions of
`A_φ` of every single funnel (`eq_zero_of_isSampling`). A function of the funnel that vanishes on
`Λ` is cut off and corrected with `∂̄`: the sampling inequality shows that it decays at the end
faster than `e^φ`. With finitely many multipliers the decay is of every order, and then the function
vanishes by the maximum principle.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology AnalysisToolkit
open scoped Manifold ENNReal NNReal ComplexConjugate Laplacian

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-! ### TEMPORARY: the cut-offs of M10, D3

This section copies the statements (and names) of `FiniteRiemannSurfaces/CutOff.lean`, which is
written in another branch. At the merge it must be deleted and replaced by
`public import FiniteRiemannSurfaces.CutOff`. The two theorems with `sorry` are proved there. -/

/-- The thick cut-off of the end `i`, of thickness `T`, which starts at distance `s` of the centre
of the disc. -/
noncomputable def FiniteSurface.cutOff (S : FiniteSurface X) (i : Fin S.numEnds) (s T : ℝ) :
    X → ℝ :=
  (S.funnel i (S.inner i)).indicator fun x ↦
    Real.smoothTransition ((2 * TauCeti.hyperbolicDist 0 (S.collar i x) - s) / T)

section Temporary

variable {S : FiniteSurface X} {i : Fin S.numEnds} {s t T : ℝ} {x : X}

/-- The cut-off takes nonnegative values. -/
theorem FiniteSurface.cutOff_nonneg (S : FiniteSurface X) (i : Fin S.numEnds) (s T : ℝ) (x : X) :
    0 ≤ S.cutOff i s T x :=
  indicator_nonneg (fun _ _ ↦ Real.smoothTransition.nonneg _) x

/-- The cut-off is at most one. -/
theorem FiniteSurface.cutOff_le_one (S : FiniteSurface X) (i : Fin S.numEnds) (s T : ℝ) (x : X) :
    S.cutOff i s T x ≤ 1 :=
  indicator_le' (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ Real.smoothTransition.le_one _)
    (fun _ _ ↦ zero_le_one) x

/-- The cut-off vanishes where the distance to the centre is at most `s`. -/
theorem FiniteSurface.cutOff_eq_zero (hT : 0 ≤ T)
    (h : 2 * TauCeti.hyperbolicDist 0 (S.collar i x) ≤ s) : S.cutOff i s T x = 0 := by
  refine indicator_apply_eq_zero.2 fun _ ↦ Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hT

/-- The cut-off vanishes off the end. -/
theorem FiniteSurface.cutOff_of_notMem (h : x ∉ S.funnel i (S.inner i)) :
    S.cutOff i s T x = 0 :=
  indicator_of_notMem h _

/-- The cut-off is one where the distance to the centre is at least `s + T`. -/
theorem FiniteSurface.cutOff_eq_one (hT : 0 < T) (hx : x ∈ S.funnel i (S.inner i))
    (h : s + T ≤ 2 * TauCeti.hyperbolicDist 0 (S.collar i x)) : S.cutOff i s T x = 1 := by
  rw [FiniteSurface.cutOff, indicator_of_mem hx]
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div hT]
  linarith

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

/-- **TEMPORARY (`sorry`)**, proved in `CutOff.lean` of another branch. M10, D3: the cut-off times a
function holomorphic in the end is smooth on `S`. -/
theorem FiniteSurface.isSmoothOn_cutOff_mul (ht : t ∈ Ioo (S.inner i) 1)
    (hs : 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s) (hT : 0 ≤ T) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (S.funnel i t)) :
    IsSmoothOn S.carrier fun y ↦ (S.cutOff i s T y : ℂ) * f y := sorry

/-- **TEMPORARY (`sorry`)**, proved in `CutOff.lean` of another branch. M10, D3: the length of
`∂̄(χ f)` is at most a constant times `|f| / T`, and it vanishes off the part of the end where the
distance to the centre is at least `s`. The constant does not depend on `s`, `T`, `f`. -/
theorem FiniteSurface.exists_length_dbar_cutOff_mul_le (hc : IsCompact (closure S.carrier))
    (hH : HasFunction (closure S.carrier)) (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ s T : ℝ, 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s → 0 < T →
      ∀ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (S.funnel i t) → ∀ x ∈ S.carrier,
        (Form01.dbar fun y ↦ (S.cutOff i s T y : ℂ) * f y).length S.carrier x
          ≤ {y ∈ S.funnel i t | s ≤ 2 * TauCeti.hyperbolicDist 0 (S.collar i y)}.indicator
            (fun y ↦ ENNReal.ofReal (c / T * ‖f y‖)) x := sorry

end Temporary

/-! ### Elementary facts -/

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- A bound of the weighted supremum norm gives a pointwise bound. -/
private theorem norm_le_of_supNorm_le {V : Set X} {φ : X → ℝ} {f : X → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : supNorm V φ f ≤ ENNReal.ofReal K) {x : X} (hx : x ∈ V) :
    ‖f x‖ ≤ K * Real.exp (φ x) := by
  have h1 : ENNReal.ofReal (‖f x‖ * Real.exp (-φ x)) ≤ ENNReal.ofReal K :=
    (le_iSup₂ (f := fun z (_ : z ∈ V) ↦ ENNReal.ofReal (‖f z‖ * Real.exp (-φ z))) x hx).trans h
  rwa [ENNReal.ofReal_le_ofReal_iff hK, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)] at h1

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- A pointwise bound gives a bound of the weighted supremum norm. -/
private theorem supNorm_le_of_norm_le {V : Set X} {φ : X → ℝ} {f : X → ℂ} {K : ℝ}
    (h : ∀ x ∈ V, ‖f x‖ ≤ K * Real.exp (φ x)) : supNorm V φ f ≤ ENNReal.ofReal K := by
  refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h x hx

/-- A function of `A_φ(V)` is bounded by a constant times `e^φ`. -/
private theorem exists_norm_le_of_memA {V : Set X} {φ : X → ℝ} {f : X → ℂ} (hf : MemA V φ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ V, ‖f x‖ ≤ K * Real.exp (φ x) :=
  ⟨(supNorm V φ f).toReal, ENNReal.toReal_nonneg, fun _ hx ↦
    norm_le_of_supNorm_le ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hf.2.ne).ge hx⟩

/-- The distance to the centre of the disc. -/
private theorem two_mul_dist_zero (ζ : ℂ) :
    2 * TauCeti.hyperbolicDist 0 ζ = 2 * Real.artanh ‖ζ‖ := by
  rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]

/-- The exponential of minus the distance to the centre is at most `1 - |ζ|²`. -/
private theorem exp_neg_dist_le {α r : ℝ} (hα : 0 ≤ α) (h0 : 0 ≤ r) (h1 : r < 1) :
    Real.exp (-(α * (2 * Real.artanh r))) ≤ (1 - r ^ 2) ^ α := by
  have hr : 0 < 1 - r := sub_pos.2 h1
  have hd : 0 < 1 - r ^ 2 := by nlinarith
  rw [Real.rpow_def_of_pos hd, Real.exp_le_exp,
    Real.artanh_eq_half_log ⟨by linarith, h1.le⟩]
  have h2 : Real.log ((1 - r) / (1 + r)) ≤ Real.log (1 - r ^ 2) := by
    refine Real.log_le_log (div_pos hr (by linarith)) ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hr.le (mul_nonneg h0 (by linarith : (0 : ℝ) ≤ r + 2))]
  have h3 : Real.log ((1 - r) / (1 + r)) = -Real.log ((1 + r) / (1 - r)) := by
    rw [← Real.log_inv, inv_div]
  nlinarith [mul_le_mul_of_nonneg_left h2 hα]

/-! ### Step 1: a gain of decay -/

variable [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X]
  {S : FiniteSurface X} {φ : X → ℝ} {μ : Measure X} {Λ : Set X}

/-- Cut off and corrected: if `|f| ≤ M e^φ` from distance `s` on, then `|f| ≤ M/2 e^φ` from distance
`s + T` on, where `T` does not depend on `f`. -/
private theorem exists_halving (h : IsGoodPair S φ μ) (hΛ : IsSampling S.carrier φ Λ)
    (i : Fin S.numEnds) {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ f : X → ℂ, MemA (S.funnel i t) φ f →
      (∀ l ∈ Λ ∩ S.funnel i t, f l = 0) → ∀ s M : ℝ, 2 * TauCeti.hyperbolicDist 0 (t : ℂ) < s →
      0 ≤ M →
      (∀ x ∈ S.funnel i t, s ≤ 2 * Real.artanh ‖S.collar i x‖ → ‖f x‖ ≤ M * Real.exp (φ x)) →
      ∀ x ∈ S.funnel i t, s + T ≤ 2 * Real.artanh ‖S.collar i x‖ →
        ‖f x‖ ≤ M / 2 * Real.exp (φ x) := by
  obtain ⟨Cs, hCs⟩ := hΛ
  obtain ⟨C, hC, hdbar⟩ := theorem6 h
  obtain ⟨c, hc, hlen⟩ := FiniteSurface.exists_length_dbar_cutOff_mul_le h.isCompact_closure
    h.hasFunction i ht
  have hCs0 : (0 : ℝ) ≤ Cs := Cs.coe_nonneg
  set T : ℝ := 2 * (Cs + 1) * C * c + 1 with hTdef
  have hT : 0 < T := by positivity
  refine ⟨T, hT, fun f hf h0 s M hs hM hb x hx hxs ↦ ?_⟩
  set p : X → ℂ := fun y ↦ (S.cutOff i s T y : ℂ) * f y with hp
  have hps : IsSmoothOn S.carrier p :=
    FiniteSurface.isSmoothOn_cutOff_mul ht hs hT.le hf.1
  have hB : 0 ≤ c / T * M := by positivity
  have hpb : ∀ y ∈ S.carrier, (Form01.dbar p).length S.carrier y
      ≤ ENNReal.ofReal (c / T * M * Real.exp (φ y)) := fun y hy ↦ by
    refine (hlen s T hs hT f hf.1 y hy).trans (indicator_apply_le' (fun hy' ↦ ?_) fun _ ↦ zero_le)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hb y hy'.1 ?_) (by positivity)
    rw [← two_mul_dist_zero]
    exact hy'.2
  obtain ⟨g, hg, hgp⟩ := hdbar.exists_holomorphic S.isOpen_carrier hps hB hpb
  set ε : ℝ := C * (c / T * M) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hsmall : (1 + Cs) * ε ≤ M / 2 := by
    have e : (1 + (Cs : ℝ)) * ε = (1 + Cs) * C * c * M / T := by
      rw [hε]
      ring
    rw [e, div_le_iff₀ hT, hTdef]
    nlinarith
  -- the cut-off function is supported in the funnel
  have hsupp : ∀ y, S.cutOff i s T y ≠ 0 → y ∈ S.funnel i t := fun y hy ↦ by
    have h1 : y ∈ S.funnel i (S.inner i) := by
      by_contra h1
      exact hy (FiniteSurface.cutOff_of_notMem h1)
    refine ⟨h1.1, lt_of_not_ge fun h2 ↦ hy (FiniteSurface.cutOff_eq_zero hT.le ?_), h1.2.2⟩
    have ht0 : 0 ≤ t := ((S.inner_mem i).1.trans ht.1).le
    have h3 : Real.artanh ‖S.collar i y‖ ≤ Real.artanh t :=
      Real.strictMonoOn_artanh.monotoneOn
        ⟨lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _), h1.2.2⟩
        ⟨by linarith, ht.2⟩ h2
    rw [two_mul_dist_zero, Complex.norm_real, Real.norm_of_nonneg ht0] at hs
    rw [two_mul_dist_zero]
    linarith
  obtain ⟨K, hK, hfK⟩ := exists_norm_le_of_memA hf
  have hpK : ∀ y, ‖p y‖ ≤ K * Real.exp (φ y) := fun y ↦ by
    by_cases hy : S.cutOff i s T y = 0
    · simp only [hp, hy, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    rw [hp]
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (S.cutOff_nonneg i s T y)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (S.cutOff_le_one i s T y)).trans
      (hfK y (hsupp y hy))
  set g' := S.carrier.indicator g with hg'
  have hg'S : ∀ y ∈ S.carrier, g' y = g y := fun y hy ↦ indicator_of_mem hy g
  have hgmem : MemA S.carrier φ g' := by
    refine ⟨hg.congr hg'S, (supNorm_le_of_norm_le (K := ε + K) fun y hy ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top⟩
    rw [hg'S y hy, add_mul]
    calc ‖g y‖ ≤ ‖g y - p y‖ + ‖p y‖ := by simpa using norm_add_le (g y - p y) (p y)
      _ ≤ ε * Real.exp (φ y) + K * Real.exp (φ y) := add_le_add (hgp y hy) (hpK y)
  have hgΛ : supNorm Λ φ g' ≤ ENNReal.ofReal ε := by
    refine supNorm_le_of_norm_le fun l hl ↦ ?_
    by_cases hlS : l ∈ S.carrier
    swap
    · rw [hg', indicator_of_notMem hlS, norm_zero]
      positivity
    have hpl : p l = 0 := by
      by_cases hy : S.cutOff i s T l = 0
      · simp [hp, hy]
      · simp [hp, h0 l ⟨hl, hsupp l hy⟩]
    have := hgp l hlS
    rwa [hpl, sub_zero, ← hg'S l hlS] at this
  have hgS : supNorm S.carrier φ g' ≤ ENNReal.ofReal (Cs * ε) := by
    rw [ENNReal.ofReal_mul hCs0, ENNReal.ofReal_coe_nnreal]
    exact (hCs g' hgmem).trans (by gcongr)
  have hxS : x ∈ S.carrier := FiniteSurface.funnel_subset_carrier t hx
  have hpx : p x = f x := by
    have h1 : x ∈ S.funnel i (S.inner i) := FiniteSurface.funnel_anti ht.1.le hx
    have h2 : S.cutOff i s T x = 1 := by
      refine FiniteSurface.cutOff_eq_one hT h1 ?_
      rwa [two_mul_dist_zero]
    simp [hp, h2]
  have h1 := norm_le_of_supNorm_le (by positivity) hgS hxS
  rw [hg'S x hxS] at h1
  have h2 := hgp x hxS
  rw [hpx, norm_sub_rev] at h2
  calc ‖f x‖ ≤ ‖f x - g x‖ + ‖g x‖ := by simpa using norm_add_le (f x - g x) (g x)
    _ ≤ ε * Real.exp (φ x) + Cs * ε * Real.exp (φ x) := add_le_add h2 h1
    _ = (1 + Cs) * ε * Real.exp (φ x) := by ring
    _ ≤ M / 2 * Real.exp (φ x) := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le

/-- Step 1: the functions of the funnel that vanish on `Λ` decay by a fixed power of
`1 - |ζ|²` with respect to `e^φ`. -/
private theorem exists_decay (h : IsGoodPair S φ μ) (hΛ : IsSampling S.carrier φ Λ)
    (i : Fin S.numEnds) {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) :
    ∃ α : ℝ, 0 < α ∧ ∀ f : X → ℂ, MemA (S.funnel i t) φ f →
      (∀ l ∈ Λ ∩ S.funnel i t, f l = 0) → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S.funnel i t,
        ‖f x‖ ≤ C * Real.exp (φ x) * (1 - ‖S.collar i x‖ ^ 2) ^ α := by
  obtain ⟨T, hT, hhalf⟩ := exists_halving h hΛ i ht
  have hα : 0 < Real.log 2 / T := div_pos (Real.log_pos one_lt_two) hT
  refine ⟨Real.log 2 / T, hα, fun f hf h0 ↦ ?_⟩
  set α := Real.log 2 / T with hαdef
  have hαT : α * T = Real.log 2 := by rw [hαdef, div_mul_cancel₀ _ hT.ne']
  obtain ⟨K, hK, hfK⟩ := exists_norm_le_of_memA hf
  set s : ℝ := 2 * TauCeti.hyperbolicDist 0 (t : ℂ) + 1
  have hiter : ∀ j : ℕ, ∀ x ∈ S.funnel i t, s + j * T ≤ 2 * Real.artanh ‖S.collar i x‖ →
      ‖f x‖ ≤ K / 2 ^ j * Real.exp (φ x) := by
    intro j
    induction j with
    | zero => exact fun x hx _ ↦ by simpa using hfK x hx
    | succ j ih =>
      intro x hx hxs
      have hjT : 0 ≤ (j : ℝ) * T := by positivity
      rw [pow_succ, ← div_div]
      refine hhalf f hf h0 (s + j * T) (K / 2 ^ j) (by linarith) (by positivity) ih x hx ?_
      push_cast at hxs
      linarith
  refine ⟨2 * K * Real.exp (α * s), by positivity, fun x hx ↦ ?_⟩
  set τ := 2 * Real.artanh ‖S.collar i x‖
  have key : ‖f x‖ ≤ 2 * K * Real.exp (α * s) * Real.exp (φ x) * Real.exp (-(α * τ)) := by
    have e : 2 * K * Real.exp (α * s) * Real.exp (φ x) * Real.exp (-(α * τ))
        = K * Real.exp (φ x) * (2 * Real.exp (α * (s - τ))) := by
      rw [show α * (s - τ) = α * s + -(α * τ) by ring, Real.exp_add]
      ring
    rw [e]
    rcases lt_or_ge τ s with hτs | hτs
    · have h1 : 1 ≤ Real.exp (α * (s - τ)) :=
        Real.one_le_exp (mul_nonneg hα.le (sub_nonneg.2 hτs.le))
      exact (hfK x hx).trans (le_mul_of_one_le_right (by positivity) (by linarith))
    set j := ⌊(τ - s) / T⌋₊
    have hj1 : (j : ℝ) * T ≤ τ - s :=
      (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 hτs) hT.le))
    have hj2 : τ - s < (j + 1) * T := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one _)
    have h1 : (2 ^ j : ℝ)⁻¹ ≤ 2 * Real.exp (α * (s - τ)) := by
      have e2 : ∀ n : ℕ, (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := fun n ↦ by
        rw [Real.exp_natCast_mul, Real.exp_log two_pos]
      rw [e2, ← Real.exp_neg]
      nth_rewrite 2 [← Real.exp_log (two_pos (α := ℝ))]
      rw [← Real.exp_add, Real.exp_le_exp, ← hαT]
      nlinarith [mul_le_mul_of_nonneg_left hj2.le hα.le]
    refine (hiter j x hx (by linarith)).trans ?_
    rw [div_eq_mul_inv, mul_right_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact exp_neg_dist_le hα.le (norm_nonneg _) hx.2.2

/-! ### Weights on the disc -/

/-- `-c log (1 - |ζ|²)` is a weight on the disc, with Laplacian `4c` times the hyperbolic area. -/
private theorem isSubharmonicWeight_log {c : ℝ} (hc : 0 ≤ c) :
    IsSubharmonicWeight (ball 0 1) (fun z ↦ c * -Real.log (1 - ‖z‖ ^ 2))
      (ENNReal.ofReal (4 * c) • hyperbolicArea) := by
  have hu : ContDiffOn ℝ 2 (fun z : ℂ ↦ -Real.log (1 - ‖z‖ ^ 2)) (ball 0 1) := fun z hz ↦
    ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
        (mem_ball_zero_iff.1 hz)).ne').neg.contDiffWithinAt
  have hΔ : ∀ z ∈ ball (0 : ℂ) 1,
      Δ (fun z : ℂ ↦ -Real.log (1 - ‖z‖ ^ 2)) z = 4 * (1 - ‖z‖ ^ 2)⁻¹ ^ 2 := by
    intro z hz
    have h1 : ‖z‖ ^ 2 < 1 :=
      pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero
    set F : ℝ → ℝ := fun t ↦ -Real.log (1 - t)
    have hd : ∀ t < (1 : ℝ), HasDerivAt F (1 - t)⁻¹ t := fun t ht ↦ by
      have := (((hasDerivAt_id t).const_sub 1).log (sub_pos.2 ht).ne').neg
      exact this.congr_deriv (by simp [neg_div])
    have hd2 : HasDerivAt (deriv F) ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) (‖z‖ ^ 2) := by
      have h2 : deriv F =ᶠ[𝓝 (‖z‖ ^ 2)] fun t ↦ (1 - t)⁻¹ := by
        filter_upwards [Iio_mem_nhds h1] with t ht
        exact (hd t ht).deriv
      have h3 := ((hasDerivAt_id (‖z‖ ^ 2)).const_sub 1).inv (sub_pos.2 h1).ne'
      exact (h3.congr_deriv (by simp [inv_pow])).congr_of_eventuallyEq h2
    have hFc : ContDiffAt ℝ 2 F (‖z‖ ^ 2) :=
      ((contDiffAt_const.sub contDiffAt_id).log (sub_pos.2 h1).ne').neg
    have h4 : ∀ (f : ℂ → ℝ) (w : ℂ), Δ f w = 4 * ddbar f w := fun f w ↦ by rw [ddbar]; ring
    rw [h4, show (fun z : ℂ ↦ -Real.log (1 - ‖z‖ ^ 2)) = fun w ↦ F (‖w‖ ^ 2) from rfl,
      ddbar_comp_norm_sq hFc, (hd _ h1).deriv, hd2.deriv]
    have := (sub_pos.2 h1).ne'
    field_simp
    ring
  have hw := isSubharmonicWeight_of_contDiffOn isOpen_ball hu fun z hz ↦ by
    rw [hΔ z hz]; positivity
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2)⁻¹ ^ 2) := by fun_prop
  have hμ : (volume.restrict (ball (0 : ℂ) 1)).withDensity
        (fun z ↦ ENNReal.ofReal (Δ (fun z : ℂ ↦ -Real.log (1 - ‖z‖ ^ 2)) z))
      = (4 : ℝ≥0∞) • hyperbolicArea := by
    rw [hyperbolicArea, ← withDensity_smul _ hm]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [hΔ z hz, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [hμ] at hw
  have e : ENNReal.ofReal (4 * c) • hyperbolicArea
      = c.toNNReal • ((4 : ℝ≥0∞) • hyperbolicArea) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm, mul_smul]
    rfl
  rw [e]
  simpa only [Real.coe_toNNReal c hc] using hw.smul c.toNNReal

/-- M12, B2: if `Δφ₁` is `c` times the hyperbolic area and `Δφ₂` is at most `c - 1` times it, then
`φ₁ - φ₂` is a weight with Laplacian between the area and `c` times the area. -/
private theorem exists_weight_sub {φ₁ φ₂ : ℂ → ℝ} {ν : Measure ℂ} {c : ℝ} (hc : 1 ≤ c)
    (h₁ : IsSubharmonicWeight (ball 0 1) φ₁ (ENNReal.ofReal c • hyperbolicArea))
    (h₂ : IsSubharmonicWeight (ball 0 1) φ₂ ν)
    (hu : ν ≤ ENNReal.ofReal (c - 1) • hyperbolicArea) :
    ∃ σ, IsSubharmonicWeight (ball 0 1) (fun z ↦ φ₁ z - φ₂ z) σ ∧
      ENNReal.ofReal 1 • hyperbolicArea ≤ σ ∧ σ ≤ ENNReal.ofReal c • hyperbolicArea := by
  have : SigmaFinite ν := h₂.sigmaFinite isOpen_ball
  have hac : ν ≪ hyperbolicArea :=
    (Measure.absolutelyContinuous_of_le hu).trans Measure.smul_absolutelyContinuous
  set d := ν.rnDeriv hyperbolicArea
  have hνd : hyperbolicArea.withDensity d = ν := Measure.withDensity_rnDeriv_eq _ _ hac
  have hd : ∀ᵐ z ∂hyperbolicArea, d z ≤ ENNReal.ofReal (c - 1) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s hs _ ↦ ?_
    have h := hu s
    rwa [← hνd, smul_apply, withDensity_apply _ hs, smul_eq_mul, ← setLIntegral_const] at h
  set σ := hyperbolicArea.withDensity fun z ↦ ENNReal.ofReal c - d z with hσ
  have hsum : σ + ν = ENNReal.ofReal c • hyperbolicArea := by
    rw [hσ, ← hνd, ← withDensity_add_right _ (Measure.measurable_rnDeriv _ _),
      ← withDensity_const]
    refine withDensity_congr_ae ?_
    filter_upwards [hd] with z hz
    exact tsub_add_cancel_of_le (hz.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hσle : σ ≤ ENNReal.ofReal c • hyperbolicArea := hsum ▸ Measure.le_add_right le_rfl
  have hlow : ENNReal.ofReal 1 • hyperbolicArea ≤ σ := by
    rw [hσ, ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [hd] with z hz
    have hdt : d z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
    refine ENNReal.le_sub_of_add_le_right hdt ?_
    calc ENNReal.ofReal 1 + d z ≤ ENNReal.ofReal 1 + ENNReal.ofReal (c - 1) := by gcongr
      _ = ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_add zero_le_one (by linarith), add_sub_cancel]
  refine ⟨σ, ⟨h₁.continuousOn.sub h₂.continuousOn,
    fun K hK hKc ↦ (hσle K).trans_lt (h₁.measure_lt_top K hK hKc),
    le_antisymm ((hσle _).trans_eq h₁.measure_compl) zero_le, fun χ hχ hχc hχs ↦ ?_⟩,
    hlow, hσle⟩
  have hΔc : Continuous (Δ χ) := (hχ.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  have hint : ∀ u : ℂ → ℝ, ContinuousOn u (ball 0 1) → Integrable fun z ↦ u z * Δ χ z :=
    fun u hu ↦ (ContinuousOn.continuous_of_tsupport_subset (f := fun z ↦ u z * Δ χ z)
      (s := ball 0 1) (hu.mul hΔc.continuousOn) isOpen_ball
      (((tsupport_mul_subset_right (f := u)).trans
        (TauCeti.tsupport_laplacian_subset _)).trans hχs)).integrable_of_hasCompactSupport
      hχc.laplacian.mul_left
  have hχ₁ := h₁.integrable_test hχ.continuous hχc hχs
  have h1 : ∫ z, (φ₁ z - φ₂ z) * Δ χ z = (∫ z, φ₁ z * Δ χ z) - ∫ z, φ₂ z * Δ χ z := by
    rw [← integral_sub (hint _ h₁.continuousOn) (hint _ h₂.continuousOn)]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)
  rw [h1, h₁.integral_mul_laplacian χ hχ hχc hχs, h₂.integral_mul_laplacian χ hχ hχc hχs,
    ← hsum, integral_add_measure (hχ₁.mono_measure (hsum ▸ Measure.le_add_right le_rfl))
      (hχ₁.mono_measure (hsum ▸ Measure.le_add_left le_rfl)), add_sub_cancel_right]

/-! ### Step 2: decay of all orders -/

omit [MeasurableSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [BorelSpace X] in
/-- Step 2: the functions of the funnel that vanish on `Λ` decay by every multiple of the power of
Step 1. -/
private theorem exists_decay_nat (i : Fin S.numEnds) {t : ℝ}
    {α : ℝ} (hα : 0 < α)
    (hstep : ∀ f : X → ℂ, MemA (S.funnel i t) φ f → (∀ l ∈ Λ ∩ S.funnel i t, f l = 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S.funnel i t,
        ‖f x‖ ≤ C * Real.exp (φ x) * (1 - ‖S.collar i x‖ ^ 2) ^ α) (m : ℕ) :
    ∀ f : X → ℂ, MemA (S.funnel i t) φ f → (∀ l ∈ Λ ∩ S.funnel i t, f l = 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S.funnel i t,
        ‖f x‖ ≤ C * Real.exp (φ x) * (1 - ‖S.collar i x‖ ^ 2) ^ ((m : ℝ) * α) := by
  have hδ : ∀ x ∈ S.funnel i t, 0 < 1 - ‖S.collar i x‖ ^ 2 := fun x hx ↦
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hx.2.2
  induction m with
  | zero =>
    intro f hf _
    obtain ⟨K, hK, hfK⟩ := exists_norm_le_of_memA hf
    exact ⟨K, hK, fun x hx ↦ by simpa using hfK x hx⟩
  | succ m ih =>
    intro f hf h0
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hstep f hf h0
    have hmα : 0 < (m : ℝ) * α := mul_pos (Nat.cast_pos.2 hm) hα
    obtain ⟨Cm, hCm, hfm⟩ := ih f hf h0
    obtain ⟨n, C, hC, hmul⟩ := exists_multipliers_disc (a := 4 * (m * α)) (b := 4 * (m * α))
      (by positivity)
    obtain ⟨g, hg, hup, hlow⟩ := hmul _ _ (isSubharmonicWeight_log hmα.le) le_rfl le_rfl
    have hexp : ∀ x ∈ S.funnel i t,
        Real.exp (m * α * -Real.log (1 - ‖S.collar i x‖ ^ 2))
          = ((1 - ‖S.collar i x‖ ^ 2) ^ ((m : ℝ) * α))⁻¹ := fun x hx ↦ by
      rw [Real.rpow_def_of_pos (hδ x hx), ← Real.exp_neg]
      ring_nf
    have hmaps : MapsTo (S.collar i) (S.funnel i t) (ball 0 1) := fun x hx ↦
      mem_ball_zero_iff.2 hx.2.2
    have hψ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (S.collar i) (S.funnel i t) :=
      ((contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn one_ne_zero).mono
        fun _ hx ↦ hx.1
    have hfj : ∀ j, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x ∈ S.funnel i t,
        ‖f x * g j (S.collar i x)‖ ≤ C' * Real.exp (φ x) * (1 - ‖S.collar i x‖ ^ 2) ^ α := by
      intro j
      refine hstep (fun x ↦ f x * g j (S.collar i x)) ⟨?_, ?_⟩ fun l hl ↦ by simp [h0 l hl]
      · exact hf.1.mul ((mdifferentiableOn_iff_differentiableOn.2 (hg j)).comp hψ hmaps)
      refine (supNorm_le_of_norm_le (K := Cm * C) fun x hx ↦ ?_).trans_lt ENNReal.ofReal_lt_top
      have hp : 0 < (1 - ‖S.collar i x‖ ^ 2) ^ ((m : ℝ) * α) := Real.rpow_pos_of_pos (hδ x hx) _
      have h2 := hup j _ (hmaps hx)
      rw [hexp x hx] at h2
      rw [norm_mul]
      refine (mul_le_mul (hfm x hx) h2 (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    choose C' hC' hb using hfj
    refine ⟨C * ∑ j, C' j, mul_nonneg hC.le (Finset.sum_nonneg fun j _ ↦ hC' j),
      fun x hx ↦ ?_⟩
    have hp : 0 < (1 - ‖S.collar i x‖ ^ 2) ^ ((m : ℝ) * α) := Real.rpow_pos_of_pos (hδ x hx) _
    obtain ⟨j, hj⟩ := hlow _ (hmaps hx)
    rw [hexp x hx] at hj
    have h1 : ‖f x‖ * (C⁻¹ * ((1 - ‖S.collar i x‖ ^ 2) ^ ((m : ℝ) * α))⁻¹)
        ≤ (∑ j, C' j) * Real.exp (φ x) * (1 - ‖S.collar i x‖ ^ 2) ^ α := by
      refine (mul_le_mul_of_nonneg_left hj (norm_nonneg _)).trans ?_
      rw [← norm_mul]
      refine (hb j x hx).trans ?_
      have := Real.rpow_nonneg (hδ x hx).le α
      gcongr
      exact Finset.single_le_sum (fun k _ ↦ hC' k) (Finset.mem_univ j)
    have e : (((m + 1 : ℕ)) : ℝ) * α = m * α + α := by push_cast; ring
    rw [e, Real.rpow_add (hδ x hx)]
    rw [← mul_inv, ← div_eq_mul_inv, div_le_iff₀ (mul_pos hC hp)] at h1
    exact h1.trans_eq (by ring)

/-! ### Step 3: the end -/

/-- A holomorphic function on `{t < |ζ| < 1}` which tends to `0` at the unit circle like a power of
`1 - |ζ|²` vanishes. -/
private theorem eq_zero_of_le_rpow {F : ℂ → ℂ} {t K p : ℝ} (hp : 0 < p)
    (hF : ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 → DifferentiableAt ℂ F ζ)
    (hb : ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 → ‖F ζ‖ ≤ K * (1 - ‖ζ‖ ^ 2) ^ p) :
    ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 → F ζ = 0 := by
  intro ζ hζ hζ1
  obtain ⟨t', ht', htζ⟩ := exists_between hζ
  set G : ℂ → ℂ := (ball (0 : ℂ) 1).indicator F with hG
  have hGF : ∀ w : ℂ, ‖w‖ < 1 → G =ᶠ[𝓝 w] F := fun w hw ↦ by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)] with z hz
    exact indicator_of_mem hz F
  have hcl : closure (ball (0 : ℂ) 1 \ closedBall 0 t') ⊆ {w | t' ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
    refine closure_minimal (fun w hw ↦ ?_) ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hw
    exact ⟨hw.2.le, hw.1.le⟩
  have hdc : DiffContOnCl ℂ G (ball 0 1 \ closedBall 0 t') := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ContinuousAt.continuousWithinAt ?_⟩
    · rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hw
      exact ((hF w (ht'.trans hw.2) hw.1).congr_of_eventuallyEq
        (hGF w hw.1)).differentiableWithinAt
    obtain ⟨hw1, hw2⟩ := hcl hw
    rcases hw2.lt_or_eq with h | h
    · exact (hF w (ht'.trans_le hw1) h).continuousAt.congr (hGF w h).symm
    have hG0 : G w = 0 := indicator_of_notMem (by simp [h]) F
    have hlim : Tendsto (fun z : ℂ ↦ |K| * (max 0 (1 - ‖z‖ ^ 2)) ^ p) (𝓝 w) (𝓝 0) := by
      have hc : Continuous fun z : ℂ ↦ |K| * (max 0 (1 - ‖z‖ ^ 2)) ^ p :=
        continuous_const.mul ((continuous_const.max (continuous_const.sub
          (continuous_norm.pow 2))).rpow_const fun _ ↦ Or.inr hp.le)
      simpa [h, Real.zero_rpow hp.ne'] using hc.tendsto w
    rw [ContinuousAt, hG0]
    refine squeeze_zero_norm' ?_ hlim
    have htw : t < ‖w‖ := ht'.trans_le hw1
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt htw] with z hz
    by_cases hz1 : ‖z‖ < 1
    · have hd : 0 ≤ 1 - ‖z‖ ^ 2 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).le
      rw [hG, indicator_of_mem (mem_ball_zero_iff.2 hz1), max_eq_right hd]
      exact (hb z hz hz1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg hd _))
    · rw [hG, indicator_of_notMem (by simpa using hz1), norm_zero]
      exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_max_left _ _) _)
  have hsph : ⨆ w : sphere (0 : ℂ) 1, ‖G w‖ = 0 := by
    have h0 : ∀ w : sphere (0 : ℂ) 1, ‖G w‖ = 0 := fun w ↦ by
      have hw : (w : ℂ) ∉ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 w.property]
        exact lt_irrefl _
      rw [hG, indicator_of_notMem hw, norm_zero]
    simp [h0]
  have h := TauCeti.Complex.eqOn_zero_closure_of_iSup_norm_sphere_eq_zero one_pos hdc
    (htζ.trans hζ1).le le_rfl hsph
  have h' := h (subset_closure (show ζ ∈ ball (0 : ℂ) 1 \ closedBall 0 t' by
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
    exact ⟨hζ1, htζ⟩))
  rwa [hG, indicator_of_mem (mem_ball_zero_iff.2 hζ1)] at h'

/-- **The repair** (M12, B1): a sampling set is a uniqueness set for every funnel. -/
theorem eq_zero_of_isSampling (h : IsGoodPair S φ μ) (hΛ : IsSampling S.carrier φ Λ)
    (i : Fin S.numEnds) {t : ℝ} (ht : t ∈ Ioo (S.inner i) 1) {f : X → ℂ}
    (hf : MemA (S.funnel i t) φ f) (h0 : ∀ l ∈ Λ ∩ S.funnel i t, f l = 0) :
    ∀ x ∈ S.funnel i t, f x = 0 := by
  obtain ⟨α, hα, hstep⟩ := exists_decay h hΛ i ht
  obtain ⟨φ', μ', h'⟩ := exists_isAssociatedWeight S h.hasFunction h.weight h.bounded i
  obtain ⟨a, b, -, -, hb⟩ := h'.bounds
  set c : ℝ := max b 0 + 1 with hc
  have hc1 : 1 ≤ c := by simp [hc]
  have hψ := isSubharmonicWeight_log (c := c / 4) (by positivity)
  rw [mul_div_cancel₀ c (by norm_num : (4 : ℝ) ≠ 0)] at hψ
  have hμ' : μ' ≤ ENNReal.ofReal (c - 1) • hyperbolicArea := by
    refine hb.trans fun s ↦ ?_
    rw [hc, add_sub_cancel_right]
    simp only [smul_apply, smul_eq_mul]
    gcongr
    exact le_max_left _ _
  obtain ⟨σ, hσ, hσl, hσu⟩ := exists_weight_sub hc1 hψ h'.weight hμ'
  obtain ⟨n, Ck, hCk, hmul⟩ := exists_multipliers_disc (a := 1) (b := c) one_pos
  obtain ⟨k, hk, hkup, hklow⟩ := hmul _ _ hσ hσl hσu
  obtain ⟨m, hm⟩ := exists_nat_gt (c / 4 / α)
  rw [div_lt_iff₀ hα] at hm
  obtain ⟨Cm, hCm, hfm⟩ := exists_decay_nat i hα hstep m f hf h0
  obtain ⟨C₀, hC₀⟩ := h'.abs_sub_le t ht
  have hfo : IsOpen (S.funnel i t) := FiniteSurface.isOpen_funnel t
  have hF : ∀ j, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 → f ((S.collar i).symm ζ) * k j ζ = 0 := by
    intro j
    refine eq_zero_of_le_rpow (K := Cm * Ck * Real.exp C₀) (p := m * α - c / 4)
      (sub_pos.2 hm) (fun ζ h1 h2 ↦ ?_) fun ζ h1 h2 ↦ ?_
    all_goals
      have hζt : ζ ∈ (S.collar i).target :=
        FiniteSurface.mem_collar_target (ht.1.trans h1) h2
      have hx : (S.collar i).symm ζ ∈ S.funnel i t := by
        refine ⟨(S.collar i).map_target hζt, ?_⟩
        rw [(S.collar i).right_inv hζt]
        exact ⟨h1, h2⟩
      have hζ : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h2
    · exact (differentiableAt_comp_symm (S.collar_mem i) hfo hf.1 hζt hx).mul
        ((hk j).differentiableAt (isOpen_ball.mem_nhds hζ))
    have hd : 0 < 1 - ‖ζ‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one h2
    have h3 := hfm _ hx
    rw [(S.collar i).right_inv hζt] at h3
    have h4 := hC₀ _ hx
    rw [(S.collar i).right_inv hζt] at h4
    have h5 := hkup j ζ hζ
    rw [norm_mul]
    refine (mul_le_mul h3 h5 (norm_nonneg _)
      (mul_nonneg (mul_nonneg hCm (Real.exp_pos _).le) (Real.rpow_nonneg hd.le _))).trans ?_
    have h6 : Real.exp (φ ((S.collar i).symm ζ))
        * Real.exp (c / 4 * -Real.log (1 - ‖ζ‖ ^ 2) - φ' ζ)
        ≤ Real.exp C₀ * (1 - ‖ζ‖ ^ 2) ^ (-(c / 4)) := by
      rw [Real.rpow_def_of_pos hd, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have e : Real.log (1 - ‖ζ‖ ^ 2) * -(c / 4) = c / 4 * -Real.log (1 - ‖ζ‖ ^ 2) := by ring
      rw [e]
      linarith [(abs_le.1 h4).1]
    rw [sub_eq_add_neg (m * α), Real.rpow_add hd]
    calc _ = Cm * Ck * (1 - ‖ζ‖ ^ 2) ^ ((m : ℝ) * α) * (Real.exp (φ ((S.collar i).symm ζ))
          * Real.exp (c / 4 * -Real.log (1 - ‖ζ‖ ^ 2) - φ' ζ)) := by ring
      _ ≤ Cm * Ck * (1 - ‖ζ‖ ^ 2) ^ ((m : ℝ) * α)
          * (Real.exp C₀ * (1 - ‖ζ‖ ^ 2) ^ (-(c / 4))) :=
        mul_le_mul_of_nonneg_left h6
          (mul_nonneg (mul_nonneg hCm hCk.le) (Real.rpow_nonneg hd.le _))
      _ = _ := by ring
  intro x hx
  have hζ : S.collar i x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hx.2.2
  obtain ⟨j, hj⟩ := hklow _ hζ
  have h1 := hF j _ hx.2.1 hx.2.2
  rw [(S.collar i).left_inv hx.1] at h1
  refine (mul_eq_zero.1 h1).resolve_right (norm_pos_iff.1 (lt_of_lt_of_le ?_ hj))
  exact mul_pos (inv_pos.2 hCk) (Real.exp_pos _)

end FRS
