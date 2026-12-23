/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Blaschke.Tools
public import FiniteRiemannSurfaces.Lemma3
public import FiniteRiemannSurfaces.Cousin

/-!
# A holomorphic function with one simple zero (blueprint M06, part F)

In a slightly larger surface `W` a zero can be moved inside a small disc by a bounded Cousin
problem. As `W` is connected and there is a function without zeros on `S` for a pole outside `S`,
for each `z` in `W` there is a function on `S` whose only zero is at `z`.
-/

@[expose] public section

open Set Metric Filter Topology TauCeti
open scoped Manifold ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Whether the derivative of a holomorphic function vanishes does not depend on the chart. -/
private theorem deriv_comp_symm_ne_zero {k : X → ℂ} {S : Set X} (hS : IsOpen S)
    (hk : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k S) {e e' : OpenPartialHomeomorph X ℂ} (he : e ∈ charts X)
    (he' : e' ∈ charts X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (hxS : x ∈ S)
    (h : deriv (k ∘ e.symm) (e x) ≠ 0) : deriv (k ∘ e'.symm) (e' x) ≠ 0 := by
  have hp : (e' ∘ e.symm) (e x) = e' x := by simp [e.left_inv hx]
  have heq : (k ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e x)] k ∘ e.symm := by
    have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hx)
    filter_upwards [hc.preimage_mem_nhds (e'.open_source.mem_nhds (by rwa [e.left_inv hx]))]
      with z hz
    simp only [Function.comp_apply, e'.left_inv hz]
  have hd : DifferentiableAt ℂ (k ∘ e'.symm) ((e' ∘ e.symm) (e x)) := by
    rw [hp]
    exact differentiableAt_comp_symm he' hS hk (e'.map_source hx') (by rwa [e'.left_inv hx'])
  rw [← heq.deriv_eq, deriv_comp _ hd (differentiableAt_transition he he' hx hx'), hp] at h
  exact left_ne_zero_of_mul h

/-- The property of a point `z`: there is a holomorphic function on `S` without zeros except at
`z`, where it has a simple zero if `z` is in `S`. -/
private def HasOneZero (S : Set X) (z : X) : Prop :=
  ∃ k : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k S ∧ (∀ w ∈ S, w ≠ z → k w ≠ 0) ∧
    (z ∈ S → k z = 0 ∧ deriv (k ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0)

/-- Division of a function with at most one zero, at `a` and simple, by `z - a`. -/
private theorem exists_quotient {g : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hg : DifferentiableOn ℂ g Ω) {a : ℂ} (h0 : ∀ z ∈ Ω, z ≠ a → g z ≠ 0)
    (ha : a ∈ Ω → g a = 0 ∧ deriv g a ≠ 0) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q Ω ∧ (∀ z ∈ Ω, Q z ≠ 0) ∧
      ∀ z ∈ Ω, g z = (z - a) * Q z := by
  by_cases haΩ : a ∈ Ω
  · obtain ⟨hga, hda⟩ := ha haΩ
    have hfac : ∀ z, g z = (z - a) * dslope g a z := fun z ↦ by
      have := sub_smul_dslope g a z
      rw [smul_eq_mul, hga, sub_zero] at this
      exact this.symm
    refine ⟨dslope g a, (Complex.differentiableOn_dslope (hΩ.mem_nhds haΩ)).2 hg,
      fun z hz ↦ ?_, fun z _ ↦ hfac z⟩
    rcases eq_or_ne z a with rfl | hne
    · rwa [dslope_same]
    · exact right_ne_zero_of_mul (hfac z ▸ h0 z hz hne)
  · have hne : ∀ z ∈ Ω, z - a ≠ 0 := fun z hz ↦ sub_ne_zero.2 fun h ↦ haΩ (h ▸ hz)
    refine ⟨fun z ↦ g z / (z - a), hg.div (differentiableOn_id.sub_const a) hne, fun z hz ↦ ?_,
      fun z hz ↦ ?_⟩
    · exact div_ne_zero (h0 z hz fun h ↦ haΩ (h ▸ hz)) (hne z hz)
    · rw [mul_div_cancel₀ _ (hne z hz)]

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] in
/-- The points of a small coordinate disc lie in the larger ones, and near the centre in the
coordinate. -/
private theorem mem_of_mem_image_small_ball {τ : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : ball c (2 * r) ⊆ τ.target) {x : X}
    (hx : x ∈ τ.symm '' ball c (r / 2)) :
    x ∈ τ.symm '' ball c (2 * r) ∧ x ∈ τ.symm '' closedBall c r ∧ x ∈ τ.source ∧
      ‖τ x - c‖ < r / 2 := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hcr : closedBall c r ⊆ ball c (2 * r) := closedBall_subset_ball (by linarith)
  have h1 : z ∈ closedBall c r := ball_subset_closedBall (ball_subset_ball (by linarith) hz)
  refine ⟨mem_image_of_mem _ (hcr h1), mem_image_of_mem _ h1, τ.map_target (hball (hcr h1)), ?_⟩
  rwa [τ.right_inv (hball (hcr h1)), ← dist_eq_norm]

/-- The additive Cousin problem in `W` with two sets: a bounded holomorphic function on the
ring `D \ E` is the difference of holomorphic functions on `D` and on `W \ E`. -/
private theorem exists_sub_eq_of_bounded {W : Set X} (hW : IsOpen W) (hne : closure W ≠ univ)
    {D E : Set X} (hD : IsOpen D) (hE : IsClosed E) (hED : E ⊆ D) (hDW : D ⊆ W) {lam : X → ℂ}
    (hlamd : ∀ x ∈ D, x ∉ E → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) lam x)
    (hbd : ∀ x ∈ D, x ∉ E → ‖lam x‖ ≤ 2) :
    ∃ l₁ l₂ : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) l₁ D ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) l₂ (Eᶜ ∩ W) ∧ ∀ x ∈ D, x ∉ E → l₁ x - l₂ x = lam x := by
  set U : Fin 2 → Set X := ![D, Eᶜ]
  have hUo : ∀ a, IsOpen (U a) := fun a ↦ by
    fin_cases a
    exacts [hD, hE.isOpen_compl]
  have hcov : closure W ⊆ ⋃ a, U a := fun x _ ↦ by
    by_cases hx : x ∈ E
    · exact mem_iUnion.2 ⟨0, hED hx⟩
    · exact mem_iUnion.2 ⟨1, hx⟩
  have hfr : ∀ a b, a ≠ b → U a ∩ U b ∩ frontier W = ∅ := by
    intro a b hab
    have hD0 : ∀ x ∈ D, x ∉ frontier W := fun x hx h ↦ by
      rw [hW.frontier_eq] at h
      exact h.2 (hDW hx)
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    fin_cases a <;> fin_cases b
    exacts [hab rfl, hD0 x hx.1.1 hx.2, hD0 x hx.1.2 hx.2, hab rfl]
  obtain ⟨C, hC⟩ := exists_bounded_cousin hW isClosed_closure.isCompact
    (hasFunction_of_closure_ne_univ hne) (hasCompactDbar hW hne) hUo hcov hfr
  set cc : Fin 2 → Fin 2 → X → ℂ := fun a b x ↦
    (![![0, 1], ![-1, 0]] a b : ℂ) * (lam x / 2)
  have hover : ∀ a b : Fin 2, a ≠ b → ∀ x ∈ U a ∩ U b, x ∈ D ∧ x ∉ E := by
    intro a b hab x hx
    fin_cases a <;> fin_cases b
    exacts [(hab rfl).elim, ⟨hx.1, hx.2⟩, ⟨hx.2, hx.1⟩, (hab rfl).elim]
  have hzero : ∀ a x, cc a a x = 0 := fun a x ↦ by fin_cases a <;> simp [cc]
  have hchol : ∀ a b, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (cc a b) (U a ∩ U b ∩ W) := by
    intro a b x hx
    rcases eq_or_ne a b with rfl | hab
    · rw [show cc a a = fun _ ↦ 0 from funext (hzero a)]
      exact mdifferentiableWithinAt_const
    obtain ⟨h1, h2⟩ := hover a b hab x hx.1
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ lam x / 2) x := by
      simp only [div_eq_mul_inv]
      exact (hlamd x h1 h2).mul mdifferentiableAt_const
    exact (mdifferentiableAt_const.mul h3).mdifferentiableWithinAt
  have hcb : ∀ a b, ∀ x ∈ U a ∩ U b ∩ W, ‖cc a b x‖ ≤ 1 := by
    intro a b x hx
    rcases eq_or_ne a b with rfl | hab
    · simp [hzero]
    obtain ⟨h1, h2⟩ := hover a b hab x hx.1
    have h3 : ‖lam x / 2‖ ≤ 1 := by
      rw [norm_div, RCLike.norm_ofNat]
      linarith [hbd x h1 h2]
    change ‖_ * (lam x / 2)‖ ≤ 1
    rw [norm_mul]
    refine (mul_le_mul ?_ h3 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    fin_cases a <;> fin_cases b <;> simp
  have hcoc : ∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d ∩ W, cc a b x + cc b d x = cc a d x := by
    intro a b d x _
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [cc]
  obtain ⟨G, hG, -, hGc⟩ := hC cc hchol hcb hcoc
  have hτsub : ∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ 2 * G a x) (U a ∩ W) :=
    fun a x hx ↦ (mdifferentiableAt_const.mul ((hG a).mdifferentiableAt
      (((hUo a).inter hW).mem_nhds hx))).mdifferentiableWithinAt
  refine ⟨fun x ↦ 2 * G 0 x, fun x ↦ 2 * G 1 x, (hτsub 0).mono fun x hx ↦ ⟨hx, hDW hx⟩,
    hτsub 1, fun x hxD hxE ↦ ?_⟩
  have hG01 := hGc 0 1 x ⟨⟨hxD, hxE⟩, hDW hxD⟩
  simp only [cc, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hG01
  linear_combination (2 : ℂ) * hG01

/-- **Moving a zero** (M06, F1): the factors that carry the quotient `(τ - τ p) / (τ - τ q)` on
the annulus to functions without zeros, by a bounded Cousin problem in `W`. -/
private theorem exists_move_factors {W : Set X} (hW : IsOpen W) (hne : closure W ≠ univ)
    {τ : OpenPartialHomeomorph X ℂ} (hτ : τ ∈ charts X) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (htar : closedBall c (2 * r) ⊆ τ.target) (hDW : τ.symm '' ball c (2 * r) ⊆ W) {p q : X}
    (hp : p ∈ τ.symm '' ball c (r / 2)) (hq : q ∈ τ.symm '' ball c (r / 2)) :
    ∃ l₁ l₂ : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) l₁ (τ.symm '' ball c (2 * r)) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) l₂ ((τ.symm '' closedBall c r)ᶜ ∩ W) ∧
      ∀ x ∈ τ.symm '' ball c (2 * r), x ∉ τ.symm '' closedBall c r →
        (τ x - τ q) * Complex.exp (-l₂ x) = (τ x - τ p) * Complex.exp (-l₁ x) := by
  classical
  set D := τ.symm '' ball c (2 * r)
  set E := τ.symm '' closedBall c r
  have hball : ball c (2 * r) ⊆ τ.target := ball_subset_closedBall.trans htar
  have hcr : closedBall c r ⊆ ball c (2 * r) := closedBall_subset_ball (by linarith)
  have hEc : IsClosed E := ((isCompact_closedBall c r).image_of_continuousOn
    (τ.continuousOn_symm.mono (hcr.trans hball))).isClosed
  have hDo : IsOpen D := τ.isOpen_image_symm_of_subset_target isOpen_ball hball
  have hmem : ∀ x ∈ D, x ∈ τ.source ∧ τ x ∈ ball c (2 * r) := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨τ.map_target (hball hz), by rwa [τ.right_inv (hball hz)]⟩
  have hsmall := fun x ↦ mem_of_mem_image_small_ball (x := x) hr hball
  obtain ⟨-, -, -, hpn⟩ := hsmall p hp
  obtain ⟨-, -, -, hqn⟩ := hsmall q hq
  -- the logarithm on the annulus
  set lam : X → ℂ := fun x ↦ Complex.log (1 + -(τ p - c) / (τ x - c))
    - Complex.log (1 + -(τ q - c) / (τ x - c)) with hlam
  have hfar : ∀ x ∈ D, x ∉ E → x ∈ τ.source ∧ r < ‖τ x - c‖ := by
    intro x hx hxE
    refine ⟨(hmem x hx).1, not_le.1 fun h ↦ hxE ⟨τ x, ?_, τ.left_inv (hmem x hx).1⟩⟩
    rwa [mem_closedBall, dist_eq_norm]
  have hsmallq : ∀ (a x : X), ‖τ a - c‖ < r / 2 → r < ‖τ x - c‖ →
      ‖-(τ a - c) / (τ x - c)‖ ≤ 1 / 2 := by
    intro a x ha hx
    rw [norm_div, norm_neg, div_le_iff₀ (hr.trans hx)]
    linarith
  have hbd : ∀ x ∈ D, x ∉ E → ‖lam x‖ ≤ 2 := by
    intro x hx hxE
    have h1 := (hfar x hx hxE).2
    have h2 := Complex.norm_log_one_add_half_le_self (hsmallq p x hpn h1)
    have h3 := Complex.norm_log_one_add_half_le_self (hsmallq q x hqn h1)
    have h4 := hsmallq p x hpn h1
    have h5 := hsmallq q x hqn h1
    exact (norm_sub_le _ _).trans (by linarith)
  have hτd : ∀ x ∈ τ.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) τ x := fun x hx ↦
    ((contMDiffOn_of_mem_maximalAtlas hτ).mdifferentiableOn
      one_ne_zero).mdifferentiableAt (τ.open_source.mem_nhds hx)
  have hlamd : ∀ x ∈ D, x ∉ E → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) lam x := by
    intro x hx hxE
    obtain ⟨hxs, h1⟩ := hfar x hx hxE
    have h0 : τ x - c ≠ 0 := norm_pos_iff.1 (hr.trans h1)
    have hz : ∀ a : X, ‖τ a - c‖ < r / 2 →
        DifferentiableAt ℂ (fun z ↦ Complex.log (1 + -(τ a - c) / (z - c))) (τ x) := by
      intro a ha
      refine DifferentiableAt.clog ?_ (Complex.mem_slitPlane_of_norm_lt_one
        ((hsmallq a x ha h1).trans_lt (by norm_num)))
      exact ((differentiableAt_const _).div (differentiableAt_id.sub_const c) h0).const_add _
    exact (((hz p hpn).sub (hz q hqn)).mdifferentiableAt.comp x (hτd x hxs))
  -- the Cousin problem
  obtain ⟨l₁, l₂, hl₁, hl₂, hl⟩ := exists_sub_eq_of_bounded hW hne hDo hEc (image_mono hcr)
    hDW hlamd hbd
  refine ⟨l₁, l₂, hl₁, hl₂, fun x hxD hxE ↦ ?_⟩
  obtain ⟨-, h1⟩ := hfar x hxD hxE
  have h0 : τ x - c ≠ 0 := norm_pos_iff.1 (hr.trans h1)
  have hfact : ∀ a : X, ‖τ a - c‖ < r / 2 → τ x - τ a ≠ 0 ∧
      Complex.exp (Complex.log (1 + -(τ a - c) / (τ x - c))) = (τ x - τ a) / (τ x - c) := by
    intro a ha
    have h2 : τ x - τ a ≠ 0 := fun h ↦ by
      rw [sub_eq_zero.1 h] at h1
      linarith
    have h3 : 1 + -(τ a - c) / (τ x - c) = (τ x - τ a) / (τ x - c) := by
      rw [eq_div_iff h0, add_mul, div_mul_cancel₀ _ h0]
      ring
    exact ⟨h2, by rw [h3, Complex.exp_log (div_ne_zero h2 h0)]⟩
  obtain ⟨-, hep⟩ := hfact p hpn
  obtain ⟨hq0, heq⟩ := hfact q hqn
  have hlamx : Complex.exp (lam x) = (τ x - τ p) / (τ x - τ q) := by
    rw [hlam]
    simp only
    rw [Complex.exp_sub, hep, heq, div_div_div_cancel_right₀ h0]
  have hexp : Complex.exp (-l₂ x) = Complex.exp (lam x) * Complex.exp (-l₁ x) := by
    rw [← Complex.exp_add, ← hl x hxD hxE]
    ring_nf
  rw [hexp, hlamx]
  field_simp

/-- A function which is near `a` the product of `z - a` and a function not vanishing at `a` has a
nonzero derivative at `a`. -/
private theorem deriv_ne_zero_of_eventuallyEq_sub_mul {f R : ℂ → ℂ} {a : ℂ}
    (heq : f =ᶠ[𝓝 a] fun z ↦ (z - a) * R z) (hR : DifferentiableAt ℂ R a) (h0 : R a ≠ 0) :
    deriv f a ≠ 0 := by
  have hder : HasDerivAt (fun z ↦ (z - a) * R z) (R a) a := by
    have := ((hasDerivAt_id a).sub_const a).mul hR.hasDerivAt
    simp only [id_eq, one_mul, sub_self, zero_mul, add_zero] at this
    exact this
  rwa [heq.deriv_eq, hder.deriv]

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- Gluing a holomorphic function on `D` with one outside the closed set `E ⊆ D`, when they agree
on the overlap. -/
private theorem exists_glue_inside_outside {S D E : Set X} (hS : IsOpen S) (hD : IsOpen D)
    (hE : IsClosed E) (hED : E ⊆ D) {f g : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (D ∩ S))
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (Eᶜ ∩ S)) (h : ∀ x ∈ D ∩ S, x ∉ E → f x = g x) :
    ∃ k : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k S ∧ (∀ x ∈ D ∩ S, k x = f x) ∧
      ∀ x ∈ Eᶜ ∩ S, k x = g x := by
  set U : Fin 2 → Set X := ![D, Eᶜ]
  set F : Fin 2 → X → ℂ := ![f, g]
  have hUo : ∀ a, IsOpen (U a) := fun a ↦ by
    fin_cases a
    exacts [hD, hE.isOpen_compl]
  have hcov : S ⊆ ⋃ a, U a := fun x _ ↦ by
    by_cases hx : x ∈ E
    · exact mem_iUnion.2 ⟨0, hED hx⟩
    · exact mem_iUnion.2 ⟨1, hx⟩
  have hFd : ∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F a) (U a ∩ S) := fun a ↦ by
    fin_cases a
    exacts [hf, hg]
  have hFab : ∀ a b, ∀ x ∈ U a ∩ U b ∩ S, F a x = F b x := by
    intro a b x hx
    fin_cases a <;> fin_cases b
    exacts [rfl, h x ⟨hx.1.1, hx.2⟩ hx.1.2, (h x ⟨hx.1.2, hx.2⟩ hx.1.1).symm, rfl]
  obtain ⟨k, hk, hkF⟩ := exists_mdifferentiableOn_glue hUo hcov hFd hFab hS
  exact ⟨k, hk, fun x hx ↦ hkF 0 x hx, fun x hx ↦ hkF 1 x hx⟩

/-- **Moving a zero** (M06, F1 and F3): inside a small disc of `W`, the property `HasOneZero`
passes from one point to any other. -/
private theorem hasOneZero_move {S W : Set X} (hS : IsOpen S) (hSW : S ⊆ W) (hW : IsOpen W)
    (hne : closure W ≠ univ) {τ : OpenPartialHomeomorph X ℂ} (hτ : τ ∈ charts X) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (htar : closedBall c (2 * r) ⊆ τ.target)
    (hDW : τ.symm '' ball c (2 * r) ⊆ W) {p q : X} (hp : p ∈ τ.symm '' ball c (r / 2))
    (hq : q ∈ τ.symm '' ball c (r / 2)) (hPq : HasOneZero S q) : HasOneZero S p := by
  obtain ⟨k, hk, hk0, hkq⟩ := hPq
  obtain ⟨l₁, l₂, hl₁, hl₂, hl⟩ := exists_move_factors hW hne hτ hr htar hDW hp hq
  set D := τ.symm '' ball c (2 * r)
  set E := τ.symm '' closedBall c r
  have hball : ball c (2 * r) ⊆ τ.target := ball_subset_closedBall.trans htar
  have hcr : closedBall c r ⊆ ball c (2 * r) := closedBall_subset_ball (by linarith)
  have hEc : IsClosed E := ((isCompact_closedBall c r).image_of_continuousOn
    (τ.continuousOn_symm.mono (hcr.trans hball))).isClosed
  have hDo : IsOpen D := τ.isOpen_image_symm_of_subset_target isOpen_ball hball
  have hmem : ∀ x ∈ D, x ∈ τ.source ∧ τ x ∈ ball c (2 * r) := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨τ.map_target (hball hz), by rwa [τ.right_inv (hball hz)]⟩
  have hsmall := fun x ↦ mem_of_mem_image_small_ball (x := x) hr hball
  obtain ⟨hpD, -, hps, -⟩ := hsmall p hp
  obtain ⟨-, hqE, hqs, -⟩ := hsmall q hq
  have hτd : ∀ x ∈ τ.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) τ x := fun x hx ↦
    ((contMDiffOn_of_mem_maximalAtlas hτ).mdifferentiableOn
      one_ne_zero).mdifferentiableAt (τ.open_source.mem_nhds hx)
  -- the new function
  set Ω : Set ℂ := ball c (2 * r) ∩ τ.symm ⁻¹' S
  have hΩo : IsOpen Ω :=
    (τ.continuousOn_symm.mono hball).isOpen_inter_preimage isOpen_ball hS
  have hcoord : ∀ x ∈ D, x ∈ S → τ x ∈ Ω := fun x hx hxS ↦
    ⟨(hmem x hx).2, by rwa [mem_preimage, τ.left_inv (hmem x hx).1]⟩
  obtain ⟨Q, hQ, hQ0, hQk⟩ := exists_quotient (g := k ∘ τ.symm) (a := τ q) hΩo
    (fun z hz ↦ (differentiableAt_comp_symm hτ hS hk (hball hz.1)
      hz.2).differentiableWithinAt)
    (fun z hz hzq ↦ hk0 _ hz.2 fun h ↦ hzq (by rw [← h, τ.right_inv (hball hz.1)]))
    fun hqΩ ↦ by
      have hqS : q ∈ S := by simpa [τ.left_inv hqs] using hqΩ.2
      refine ⟨by simpa [τ.left_inv hqs] using (hkq hqS).1, ?_⟩
      exact deriv_comp_symm_ne_zero hS hk (IsManifold.chart_mem_maximalAtlas q) hτ
        (mem_chart_source ℂ q) hqs hqS (hkq hqS).2
  have hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (fun x ↦ (τ x - τ p) * Q (τ x) * Complex.exp (-l₁ x)) (D ∩ S) := by
    intro x hx
    have hz : DifferentiableAt ℂ (fun z ↦ (z - τ p) * Q z) (τ x) :=
      (differentiableAt_id.sub_const _).mul
        (hQ.differentiableAt (hΩo.mem_nhds (hcoord x hx.1 hx.2)))
    have he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ Complex.exp (-l₁ x)) x :=
      Complex.differentiable_exp.differentiableAt.mdifferentiableAt.comp x
        (hl₁.mdifferentiableAt (hDo.mem_nhds hx.1)).neg
    exact ((hz.mdifferentiableAt.comp x (hτd x (hmem x hx.1).1)).mul he).mdifferentiableWithinAt
  have hg' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ k x * Complex.exp (-l₂ x)) (Eᶜ ∩ S) := by
    intro x hx
    have he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ Complex.exp (-l₂ x)) x :=
      Complex.differentiable_exp.differentiableAt.mdifferentiableAt.comp x
        (hl₂.mdifferentiableAt ((hEc.isOpen_compl.inter hW).mem_nhds ⟨hx.1, hSW hx.2⟩)).neg
    exact ((hk.mdifferentiableAt (hS.mem_nhds hx.2)).mul he).mdifferentiableWithinAt
  obtain ⟨g, hg, hg0, hg1⟩ := exists_glue_inside_outside hS hDo hEc (image_mono hcr) hf hg'
    fun x hx hxE ↦ by
      have hkx : k x = (τ x - τ q) * Q (τ x) := by
        have := hQk (τ x) (hcoord x hx.1 hx.2)
        rwa [Function.comp_apply, τ.left_inv (hmem x hx.1).1] at this
      rw [hkx]
      linear_combination -(Q (τ x)) * hl x hx.1 hxE
  refine ⟨g, hg, fun w hw hwp ↦ ?_, fun hpS ↦ ⟨?_, ?_⟩⟩
  · by_cases hwD : w ∈ D
    · rw [hg0 w ⟨hwD, hw⟩]
      refine mul_ne_zero (mul_ne_zero (sub_ne_zero.2 fun h ↦ hwp ?_)
        (hQ0 _ (hcoord w hwD hw))) (Complex.exp_ne_zero _)
      exact τ.injOn (hmem w hwD).1 hps h
    · have hwE : w ∉ E := fun h ↦ hwD (image_mono hcr h)
      rw [hg1 w ⟨hwE, hw⟩]
      exact mul_ne_zero (hk0 w hw fun h ↦ hwE (h ▸ hqE)) (Complex.exp_ne_zero _)
  · rw [hg0 p ⟨hpD, hpS⟩, sub_self, zero_mul, zero_mul]
  · refine deriv_comp_symm_ne_zero hS hg hτ (IsManifold.chart_mem_maximalAtlas p) hps
      (mem_chart_source ℂ p) hpS ?_
    have hpΩ := hcoord p hpD hpS
    set R : ℂ → ℂ := fun z ↦ Q z * Complex.exp (-l₁ (τ.symm z))
    have hRd : DifferentiableAt ℂ R (τ p) := by
      refine (hQ.differentiableAt (hΩo.mem_nhds hpΩ)).mul ?_
      have h2 := differentiableAt_comp_symm hτ hDo hl₁ (hball hpΩ.1)
        (show τ.symm (τ p) ∈ D by rwa [τ.left_inv hps])
      exact Complex.differentiable_exp.differentiableAt.comp (τ p) h2.neg
    have heq : g ∘ τ.symm =ᶠ[𝓝 (τ p)] fun z ↦ (z - τ p) * R z := by
      filter_upwards [hΩo.mem_nhds hpΩ] with z hz
      have hzD : τ.symm z ∈ D := mem_image_of_mem _ hz.1
      rw [Function.comp_apply, hg0 _ ⟨hzD, hz.2⟩, τ.right_inv (hball hz.1), mul_assoc]
    exact deriv_ne_zero_of_eventuallyEq_sub_mul heq hRd
      (mul_ne_zero (hQ0 _ hpΩ) (Complex.exp_ne_zero _))

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- A finite surface is contained in a slightly larger connected open set whose closure is not the
whole space. -/
private theorem FiniteSurface.exists_larger_surface (S : FiniteSurface X) :
    ∃ W : Set X, IsOpen W ∧ IsPreconnected W ∧ closure W ≠ univ ∧ S.carrier ⊆ W ∧
      ∃ x₀ ∈ W, x₀ ∉ S.carrier := by
  set i : Fin S.numEnds := ⟨0, S.numEnds_pos⟩
  set e := S.collar i with he
  set ρ := S.inner i
  have hρ0 : 0 < ρ := (S.inner_mem i).1
  have hρ1 : ρ < 1 := (S.inner_mem i).2
  have hρi : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ1
  set T : ℝ := (1 + ρ⁻¹) / 2 with hT
  have hT1 : 1 < T := by rw [hT]; linarith
  have hTi : T < ρ⁻¹ := by rw [hT]; linarith
  set A : Set ℂ := {ζ | ρ < ‖ζ‖ ∧ ‖ζ‖ < T} with hA
  have hAt : A ⊆ e.target := fun ζ hζ ↦ by
    rw [S.collar_target]
    exact ⟨hζ.1, hζ.2.trans hTi⟩
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hAc : IsPreconnected A := by
    have h1 : A = Complex.exp '' {s : ℂ | Real.log ρ < s.re ∧ s.re < Real.log T} := by
      ext ζ
      constructor
      · intro hζ
        have h0 : ζ ≠ 0 := norm_pos_iff.1 (hρ0.trans hζ.1)
        refine ⟨Complex.log ζ, ?_, Complex.exp_log h0⟩
        rw [mem_ofPred_eq, Complex.log_re]
        exact ⟨Real.log_lt_log hρ0 hζ.1, Real.log_lt_log (hρ0.trans hζ.1) hζ.2⟩
      · rintro ⟨s, hs, rfl⟩
        rw [hA, mem_ofPred_eq, Complex.norm_exp]
        exact ⟨(Real.log_lt_iff_lt_exp hρ0).1 hs.1,
          (Real.lt_log_iff_exp_lt (zero_lt_one.trans hT1)).1 hs.2⟩
    rw [h1]
    exact ((convex_halfSpace_re_gt (Real.log ρ)).inter
      (convex_halfSpace_re_lt (Real.log T))).isPreconnected.image _
      Complex.continuous_exp.continuousOn
  set W : Set X := S.carrier ∪ e.symm '' A
  have hWo : IsOpen W :=
    S.isOpen_carrier.union (e.isOpen_image_symm_of_subset_target hAo hAt)
  have hmem : ∀ ζ : ℂ, ρ < ‖ζ‖ → ‖ζ‖ < ρ⁻¹ →
      e.symm ζ ∈ e.source ∧ e (e.symm ζ) = ζ ∧ (e.symm ζ ∈ S.carrier ↔ ‖ζ‖ < 1) := by
    intro ζ h1 h2
    have h3 : ζ ∈ e.target := by
      rw [S.collar_target]
      exact ⟨h1, h2⟩
    have h4 := S.mem_carrier_iff i _ (e.map_target h3)
    rw [← he, e.right_inv h3] at h4
    exact ⟨e.map_target h3, e.right_inv h3, h4⟩
  have hnorm : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ)‖ = x := fun x hx ↦ Complex.norm_of_nonneg hx
  have hWc : IsPreconnected W := by
    set x : ℝ := (ρ + 1) / 2 with hx
    have h1 : ρ < x := by rw [hx]; linarith
    have h2 : x < 1 := by rw [hx]; linarith
    have h3 := hnorm x (hρ0.trans h1).le
    refine IsPreconnected.union (e.symm x) ?_ ?_ S.isConnected_carrier.isPreconnected
      (hAc.image _ (e.continuousOn_symm.mono hAt))
    · exact (hmem x (by rwa [h3]) (by rw [h3]; linarith)).2.2.2 (by rwa [h3])
    · exact mem_image_of_mem _ ⟨by rwa [h3], by rw [h3]; linarith⟩
  have hne : closure W ≠ univ := by
    set y : ℝ := (T + ρ⁻¹) / 2 with hy
    have h1 : T < y := by rw [hy]; linarith
    have h2 : y < ρ⁻¹ := by rw [hy]; linarith
    have h3 := hnorm y (by linarith)
    set O : Set X := e.symm '' {ζ | T < ‖ζ‖ ∧ ‖ζ‖ < ρ⁻¹}
    have hOt : {ζ : ℂ | T < ‖ζ‖ ∧ ‖ζ‖ < ρ⁻¹} ⊆ e.target := fun ζ hζ ↦ by
      rw [S.collar_target]
      exact ⟨(hρ1.trans hT1).trans hζ.1, hζ.2⟩
    have hOo : IsOpen O := e.isOpen_image_symm_of_subset_target
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)) hOt
    have hOW : Disjoint O W := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨ζ, hζ, rfl⟩ h
      have h4 := hmem ζ ((hρ1.trans hT1).trans hζ.1) hζ.2
      rcases h with h | ⟨ξ, hξ, h⟩
      · exact absurd (h4.2.2.1 h) (not_lt.2 (hT1.trans hζ.1).le)
      · have : ξ = ζ := e.symm.injOn (hAt hξ) (hOt hζ) h
        exact absurd hξ.2 (this ▸ not_lt.2 hζ.1.le)
    intro h
    have h5 : e.symm y ∈ O := mem_image_of_mem _ ⟨by rwa [h3], by rwa [h3]⟩
    exact (hOW.closure_right hOo).ne_of_mem h5 (h ▸ mem_univ _) rfl
  have hout : ∃ x₀ ∈ W, x₀ ∉ S.carrier := by
    have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
    refine ⟨e.symm 1, Or.inr (mem_image_of_mem _ ⟨by rwa [h1], by rwa [h1]⟩), fun h ↦ ?_⟩
    have := (hmem 1 (by rwa [h1]) (by rwa [h1])).2.2.1 h
    rw [h1] at this
    exact lt_irrefl _ this
  exact ⟨W, hWo, hWc, hne, subset_union_left, hout⟩

/-- **A function with one simple zero** (M06, part F). -/
theorem FiniteSurface.exists_one_zero_aux (S : FiniteSurface X) {z : X} (hz : z ∈ S.carrier) :
    ∃ k : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k S.carrier ∧ k z = 0 ∧
      deriv (k ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧
      ∀ w ∈ S.carrier, w ≠ z → k w ≠ 0 := by
  obtain ⟨W, hWo, hWc, hne, hSW, hout⟩ := S.exists_larger_surface
  -- connectedness
  have hnbhd : ∀ z₀ : W, ∃ N : Set X, IsOpen N ∧ (z₀ : X) ∈ N ∧
      ∀ p ∈ N, ∀ q ∈ N, HasOneZero S.carrier q → HasOneZero S.carrier p := by
    rintro ⟨z₀, hz₀⟩
    set τ := chartAt ℂ z₀
    have hzs : z₀ ∈ τ.source := mem_chart_source ℂ z₀
    have hO : IsOpen (τ.target ∩ τ.symm ⁻¹' W) := τ.isOpen_inter_preimage_symm hWo
    obtain ⟨δ, hδ, hb⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds
      (show τ z₀ ∈ τ.target ∩ τ.symm ⁻¹' W from
        ⟨τ.map_source hzs, by rwa [mem_preimage, τ.left_inv hzs]⟩))
    set r := δ / 2 with hr
    have hr0 : 0 < r := half_pos hδ
    have h2r : 2 * r = δ := by rw [hr]; ring
    have htar : closedBall (τ z₀) (2 * r) ⊆ τ.target := h2r ▸ fun w hw ↦ (hb hw).1
    have hDW : τ.symm '' ball (τ z₀) (2 * r) ⊆ W := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hb (h2r ▸ ball_subset_closedBall hw)).2
    have hsub : ball (τ z₀) (r / 2) ⊆ ball (τ z₀) (2 * r) := ball_subset_ball (by linarith)
    refine ⟨τ.symm '' ball (τ z₀) (r / 2), τ.isOpen_image_symm_of_subset_target isOpen_ball
      (hsub.trans (ball_subset_closedBall.trans htar)),
      ⟨τ z₀, mem_ball_self (half_pos hr0), τ.left_inv hzs⟩,
      fun p hp q hq hPq ↦ ?_⟩
    exact hasOneZero_move S.isOpen_carrier hSW hWo hne
      (IsManifold.chart_mem_maximalAtlas z₀) hr0 htar hDW hp hq hPq
  choose N hNo hzN hN using hnbhd
  set O₁ : Set X := ⋃ (z₀ : W) (_ : HasOneZero S.carrier z₀), N z₀
  set O₂ : Set X := ⋃ (z₀ : W) (_ : ¬HasOneZero S.carrier z₀), N z₀
  have hall : W ⊆ O₁ := by
    refine hWc.subset_left_of_subset_union (u := O₁) (v := O₂)
      (isOpen_iUnion fun z₀ ↦ isOpen_iUnion fun _ ↦ hNo z₀)
      (isOpen_iUnion fun z₀ ↦ isOpen_iUnion fun _ ↦ hNo z₀) ?_ ?_ ?_
    · refine Set.disjoint_left.2 fun y h1 h2 ↦ ?_
      obtain ⟨z₁, hz₁, hy₁⟩ := mem_iUnion₂.1 h1
      obtain ⟨z₂, hz₂, hy₂⟩ := mem_iUnion₂.1 h2
      exact hz₂ (hN z₂ _ (hzN z₂) y hy₂ (hN z₁ y hy₁ _ (hzN z₁) hz₁))
    · intro x hx
      by_cases h : HasOneZero S.carrier x
      · exact Or.inl (mem_iUnion₂.2 ⟨⟨x, hx⟩, h, hzN _⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨⟨x, hx⟩, h, hzN _⟩)
    · obtain ⟨x₀, hx₀W, hx₀⟩ := hout
      have hP : HasOneZero S.carrier x₀ := ⟨fun _ ↦ 1, mdifferentiableOn_const,
        fun _ _ _ ↦ one_ne_zero, fun h ↦ (hx₀ h).elim⟩
      exact ⟨x₀, hx₀W, mem_iUnion₂.2 ⟨⟨x₀, hx₀W⟩, hP, hzN _⟩⟩
  obtain ⟨z₁, hz₁, hzz⟩ := mem_iUnion₂.1 (hall (hSW hz))
  obtain ⟨k, hk, hk0, hkz⟩ := hN z₁ z hzz _ (hzN z₁) hz₁
  exact ⟨k, hk, (hkz hz).1, (hkz hz).2, hk0⟩

end FRS
