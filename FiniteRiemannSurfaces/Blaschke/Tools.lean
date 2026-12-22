/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Forms
public import TauCeti.Analysis.Complex.Harmonic.Conjugate
public import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Tools for the functions with one zero (blueprint M06)

Integral solutions of integral linear equations, gluing of holomorphic functions, chart balls,
and harmonic conjugates on chart balls and on annuli.
-/

@[expose] public section

open Set Metric Filter Topology TauCeti
open scoped Manifold ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The real solutions of a system of linear equations with integral coefficients are spanned by
finitely many integral solutions. -/
theorem exists_integral_span {ι : Type} [Fintype ι] (E : Set (ι → ℤ)) :
    ∃ (m : ℕ) (n : Fin m → ι → ℤ), (∀ j, ∀ a ∈ E, ∑ i, a i * n j i = 0) ∧
      ∀ c : ι → ℝ, (∀ a ∈ E, ∑ i, (a i : ℝ) * c i = 0) →
        ∃ t : Fin m → ℝ, ∀ i, c i = ∑ j, t j * n j i := by
  classical
  let Z : Set (ι → ℝ) := {v | ∃ n : ι → ℤ, (∀ a ∈ E, ∑ i, a i * n i = 0) ∧ v = fun i ↦ (n i : ℝ)}
  have key : ∀ c : ι → ℝ, (∀ a ∈ E, ∑ i, (a i : ℝ) * c i = 0) → c ∈ Submodule.span ℝ Z := by
    intro c hc
    let W : Submodule ℚ ℝ := Submodule.span ℚ (range c)
    have : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (finite_range c)
    let b := Module.finBasis ℚ W
    have hcW : ∀ i, c i ∈ W := fun i ↦ Submodule.subset_span (mem_range_self i)
    let q : Fin (Module.finrank ℚ W) → ι → ℚ := fun j i ↦ b.repr ⟨c i, hcW i⟩ j
    have hcq : ∀ i, c i = ∑ j, (q j i : ℝ) * (b j : ℝ) := fun i ↦ by
      have := congrArg (Subtype.val) (b.sum_repr ⟨c i, hcW i⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at this
      exact this.symm
    have hq : ∀ j, ∀ a ∈ E, ∑ i, (a i : ℚ) * q j i = 0 := by
      intro j a ha
      have h1 : ∑ i, (a i : ℚ) • (⟨c i, hcW i⟩ : W) = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Rat.smul_def] using hc a ha
      have h2 := congrArg (fun w ↦ b.repr w j) h1
      rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at h2
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h2
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hmem : ∀ j, (fun i ↦ (q j i : ℝ)) ∈ Submodule.span ℝ Z := by
      intro j
      let d : ℕ := ∏ i, (q j i).den
      have hd : (d : ℝ) ≠ 0 := by
        exact_mod_cast Finset.prod_ne_zero_iff.2 fun i _ ↦ (q j i).den_nz
      have hint : ∀ i, ∃ k : ℤ, (d : ℚ) * q j i = k := fun i ↦ by
        obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun i ↦ (q j i).den) (Finset.mem_univ i)
        refine ⟨e * (q j i).num, ?_⟩
        have hden : ((q j i).den : ℚ) * q j i = (q j i).num := by
          rw [mul_comm]; exact Rat.mul_den_eq_num _
        have hd' : (d : ℚ) = (q j i).den * e := by exact_mod_cast he
        rw [hd']; push_cast; rw [← hden]; ring
      choose k hk using hint
      have hkZ : (fun i ↦ (k i : ℝ)) ∈ Z := ⟨k, fun a ha ↦ by
        have : ((∑ i, a i * k i : ℤ) : ℚ) = 0 := by
          push_cast
          simp only [← hk]
          rw [← mul_zero (d : ℚ), ← hq j a ha, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        exact_mod_cast this, rfl⟩
      have : (fun i ↦ (q j i : ℝ)) = (d : ℝ)⁻¹ • fun i ↦ (k i : ℝ) := by
        funext i
        have : (d : ℝ) * q j i = k i := by exact_mod_cast hk i
        simp only [Pi.smul_apply, smul_eq_mul, ← this]
        field_simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hkZ)
    have : c = ∑ j, (b j : ℝ) • fun i ↦ (q j i : ℝ) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcq i, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hmem j)
  obtain ⟨t, htZ, hts⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Z).1
    (IsNoetherian.noetherian (Submodule.span ℝ Z))
  let g := t.equivFin
  have hn : ∀ j : Fin t.card, ∃ n : ι → ℤ, (∀ a ∈ E, ∑ i, a i * n i = 0) ∧
      ((g.symm j : ι → ℝ) = fun i ↦ (n i : ℝ)) := fun j ↦ htZ (g.symm j).property
  choose n hnE hn using hn
  refine ⟨t.card, n, hnE, fun c hc ↦ ?_⟩
  have hc' := key c hc
  rw [hts] at hc'
  obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.1 hc'
  refine ⟨fun j ↦ r (g.symm j), fun i ↦ ?_⟩
  rw [← hr, Finset.sum_apply, ← Finset.sum_coe_sort t, ← g.symm.sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [hn j]

/-- Holomorphic functions on the members of an open cover of `S` that agree on the overlaps come
from one holomorphic function on `S`. -/
theorem exists_mdifferentiableOn_glue {S : Set X} {ι : Type} {V : ι → Set X}
    (hV : ∀ j, IsOpen (V j)) (hcov : S ⊆ ⋃ j, V j) {f : ι → X → ℂ}
    (hf : ∀ j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f j) (V j ∩ S))
    (h : ∀ j k, ∀ x ∈ V j ∩ V k ∩ S, f j x = f k x) (hS : IsOpen S) :
    ∃ g : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g S ∧ ∀ j, ∀ x ∈ V j ∩ S, g x = f j x := by
  classical
  let g : X → ℂ := fun x ↦ if hx : ∃ j, x ∈ V j then f hx.choose x else 0
  have hg : ∀ j, ∀ x ∈ V j ∩ S, g x = f j x := fun j x hx ↦ by
    have he : ∃ k, x ∈ V k := ⟨j, hx.1⟩
    simp only [g, dite_eq_left he]
    exact h _ j x ⟨⟨he.choose_spec, hx.1⟩, hx.2⟩
  refine ⟨g, fun x hx ↦ ?_, hg⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
  have hO : IsOpen (V j ∩ S) := (hV j).inter hS
  have h1 := (hf j).mdifferentiableAt (hO.mem_nhds ⟨hj, hx⟩)
  refine (h1.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
  filter_upwards [hO.mem_nhds ⟨hj, hx⟩] with y hy using hg j y hy

/-- A continuous function on a preconnected set with values in `2πiℤ` is constant. -/
theorem exists_eq_int_mul_two_pi_I {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) (hne : s.Nonempty) {g : α → ℂ} (hg : ContinuousOn g s)
    (h : ∀ x ∈ s, ∃ k : ℤ, g x = k * (2 * Real.pi * Complex.I)) :
    ∃ k : ℤ, ∀ x ∈ s, g x = k * (2 * Real.pi * Complex.I) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨k, hk⟩ := h x₀ hx₀
  refine ⟨k, fun x hx ↦ ?_⟩
  obtain ⟨l, hl⟩ := h x hx
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  let q : α → ℝ := fun y ↦ (g y).im / (2 * Real.pi)
  have hq : ContinuousOn q s := (Complex.continuous_im.comp_continuousOn hg).div_const _
  have hqv : ∀ y ∈ s, ∀ n : ℤ, g y = n * (2 * Real.pi * Complex.I) → q y = n := by
    intro y _ n hn
    simp [q, hn, hπ.ne']
  have key : ∀ y ∈ s, ∀ z ∈ s, ∀ n m : ℤ, q y = n → q z = m → ¬ n < m := by
    intro y hy z hz n m hn hm hnm
    have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    obtain ⟨w, hw, hqw⟩ := hs.intermediate_value hy hz hq
      (show (n : ℝ) + 1 / 2 ∈ Icc (q y) (q z) by
        rw [hn, hm]; constructor <;> linarith)
    obtain ⟨j, hj⟩ := h w hw
    rw [hqv w hw j hj] at hqw
    have h2 : (2 * j : ℤ) = 2 * n + 1 := by
      have : (2 : ℝ) * j = 2 * n + 1 := by rw [hqw]; ring
      exact_mod_cast this
    lia
  have h1 := key x hx x₀ hx₀ l k (hqv x hx l hl) (hqv x₀ hx₀ k hk)
  have h2 := key x₀ hx₀ x hx k l (hqv x₀ hx₀ k hk) (hqv x hx l hl)
  rw [hl, show l = k by lia]

/-- A chart ball: the preimage of a disc under a chart of the maximal atlas. -/
def IsChartBall (D : Set X) : Prop :=
  ∃ e ∈ charts X, ∃ c : ℂ, ∃ r > (0 : ℝ), ball c r ⊆ e.target ∧ D = e.symm '' ball c r

/-- A chart ball is open. -/
theorem IsChartBall.isOpen {D : Set X} (h : IsChartBall D) : IsOpen D := by
  obtain ⟨e, -, c, r, -, hb, rfl⟩ := h
  exact e.isOpen_image_symm_of_subset_target isOpen_ball hb

/-- A chart ball is preconnected. -/
theorem IsChartBall.isPreconnected {D : Set X} (h : IsChartBall D) : IsPreconnected D := by
  obtain ⟨e, -, c, r, -, hb, rfl⟩ := h
  exact (convex_ball c r).isPreconnected.image _ (e.continuousOn_symm.mono hb)

/-- A holomorphic function on a preconnected open subset of `ℂ` with zero real part is
constant. -/
private theorem exists_eq_mul_I_of_re_eq_zero {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hne : U.Nonempty) (hg : DifferentiableOn ℂ g U)
    (h : ∀ z ∈ U, (g z).re = 0) : ∃ y : ℝ, ∀ z ∈ U, g z = y * Complex.I := by
  rcases (hg.analyticOnNhd hU).is_constant_or_isOpen hUc with ⟨w, hw⟩ | hopen
  · obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨w.im, fun z hz ↦ ?_⟩
    have hw0 : w.re = 0 := hw z₀ hz₀ ▸ h z₀ hz₀
    rw [hw z hz]
    apply Complex.ext <;> simp [hw0]
  · exfalso
    have ho := hopen U Subset.rfl hU
    obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 ho (g z₀) (mem_image_of_mem g hz₀)
    have hmem : g z₀ + ((δ / 2 : ℝ) : ℂ) ∈ ball (g z₀) δ := by
      rw [mem_ball, dist_self_add_left, Complex.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨z, hz, hz'⟩ := hδU hmem
    have h1 := congrArg Complex.re hz'
    rw [h z hz, Complex.add_re, h z₀ hz₀, Complex.ofReal_re] at h1
    linarith

/-- A holomorphic function on a chart ball with zero real part is constant. -/
theorem IsChartBall.exists_eq_mul_I [IsManifold 𝓘(ℂ) 1 X] {D : Set X} (hD : IsChartBall D)
    {f : X → ℂ} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f D) (h : ∀ x ∈ D, (f x).re = 0) :
    ∃ y : ℝ, ∀ x ∈ D, f x = y * Complex.I := by
  have ho := hD.isOpen
  obtain ⟨e, he, c, r, hr, hb, rfl⟩ := hD
  obtain ⟨y, hy⟩ := exists_eq_mul_I_of_re_eq_zero (g := f ∘ e.symm) isOpen_ball
    (convex_ball c r).isPreconnected (nonempty_ball.2 hr)
    (fun z hz ↦ (differentiableAt_comp_symm he ho hf (hb hz)
      (mem_image_of_mem _ hz)).differentiableWithinAt)
    fun z hz ↦ h _ (mem_image_of_mem _ hz)
  exact ⟨y, by rintro x ⟨z, hz, rfl⟩; exact hy z hz⟩

/-- A function harmonic on `S` has a harmonic conjugate on each chart ball in `S`. -/
theorem IsChartBall.exists_re_eq [IsManifold 𝓘(ℂ) 1 X] {D S : Set X} (hD : IsChartBall D)
    (hDS : D ⊆ S) {u : X → ℝ} (hu : IsHarmonicOn u S) :
    ∃ F : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F D ∧ ∀ x ∈ D, (F x).re = u x := by
  obtain ⟨e, he, c, r, -, hb, rfl⟩ := hD
  have hh : InnerProductSpace.HarmonicOnNhd (u ∘ e.symm) (ball c r) := fun z hz ↦
    hu e he z ⟨hb hz, hDS (mem_image_of_mem _ hz)⟩
  obtain ⟨F, hF, hFu⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have hmem : ∀ x ∈ e.symm '' ball c r, x ∈ e.source ∧ e x ∈ ball c r := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨e.map_target (hb hz), by rwa [e.right_inv (hb hz)]⟩
  refine ⟨F ∘ e, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hmem x hx
    have he' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x :=
      ((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn
        one_ne_zero).mdifferentiableAt (e.open_source.mem_nhds h1)
    exact ((hF _ h2).differentiableAt.mdifferentiableAt.comp x he').mdifferentiableWithinAt
  · obtain ⟨h1, h2⟩ := hmem x hx
    have := hFu h2
    simpa [e.left_inv h1] using this

/-- A harmonic function composed with a holomorphic map is harmonic. -/
private theorem harmonicAt_comp_holomorphic {w : ℂ → ℝ} {φ : ℂ → ℂ} {a : ℂ}
    (hw : InnerProductSpace.HarmonicAt w (φ a)) (hφ : AnalyticAt ℂ φ a) :
    InnerProductSpace.HarmonicAt (w ∘ φ) a := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hw.eventually
  obtain ⟨F, hF, hFw⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := w) (z := φ a) (R := r) fun z hz ↦ hb z hz
  have h1 : AnalyticAt ℂ (F ∘ φ) a := (hF _ (mem_ball_self hr)).comp hφ
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h1.harmonicAt_re
  filter_upwards [hφ.continuousAt.preimage_mem_nhds (ball_mem_nhds (φ a) hr)] with z hz
  exact hFw hz

/-- A harmonic function on the annulus `r < |ζ| < 1` is a multiple of `log |ζ|` plus the real part
of a holomorphic function. -/
theorem exists_annulus_conjugate {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {w : ℂ → ℝ}
    (hw : InnerProductSpace.HarmonicOnNhd w {ζ | r < ‖ζ‖ ∧ ‖ζ‖ < 1}) :
    ∃ (c : ℝ) (F : ℂ → ℂ), DifferentiableOn ℂ F {ζ | r < ‖ζ‖ ∧ ‖ζ‖ < 1} ∧
      ∀ ζ, r < ‖ζ‖ → ‖ζ‖ < 1 → w ζ = c * Real.log ‖ζ‖ + (F ζ).re := by
  set T : Set ℂ := {s | Real.log r < s.re ∧ s.re < 0} with hT
  have hTo : IsOpen T := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hTc : Convex ℝ T :=
    (convex_halfSpace_re_gt (Real.log r)).inter (convex_halfSpace_re_lt 0)
  have hlr : Real.log r < 0 := Real.log_neg hr hr1
  have hmid : ((Real.log r / 2 : ℝ) : ℂ) ∈ T := by
    rw [hT, mem_ofPred_eq, Complex.ofReal_re]
    constructor <;> linarith
  have hexp : ∀ s ∈ T, r < ‖Complex.exp s‖ ∧ ‖Complex.exp s‖ < 1 := fun s hs ↦ by
    rw [Complex.norm_exp]
    exact ⟨(Real.log_lt_iff_lt_exp hr).1 hs.1, Real.exp_lt_one_iff.2 hs.2⟩
  have hwe : InnerProductSpace.HarmonicOnNhd (w ∘ Complex.exp) T := fun s hs ↦
    harmonicAt_comp_holomorphic (hw _ (hexp s hs)) (Complex.differentiable_exp.analyticAt s)
  obtain ⟨G, hG, hGw⟩ := hwe.exists_analyticOnNhd_re_eq_of_isSimplyConnected hTo
    (hTc.isSimplyConnected ⟨_, hmid⟩)
  set P : ℂ := 2 * Real.pi * Complex.I with hP
  have hshift : ∀ s ∈ T, ∀ n : ℤ, s + n * P ∈ T := fun s hs n ↦ by
    simpa [hT, hP] using hs
  -- the period of the conjugate function
  have hper : ∃ y : ℝ, ∀ s ∈ T, G (s + P) - G s = y * Complex.I := by
    have h1 : ∀ s ∈ T, s + P ∈ T := fun s hs ↦ by simpa using hshift s hs 1
    refine exists_eq_mul_I_of_re_eq_zero hTo hTc.isPreconnected ⟨_, hmid⟩
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · exact (((hG _ (h1 s hs)).differentiableAt.comp s (differentiableAt_id.add_const P)).sub
        (hG s hs).differentiableAt).differentiableWithinAt
    · have h2 : (G (s + P)).re = w (Complex.exp (s + P)) := hGw (h1 s hs)
      have h3 : (G s).re = w (Complex.exp s) := hGw hs
      rw [Complex.sub_re, h2, h3, hP, Complex.exp_periodic, sub_self]
  obtain ⟨y, hy⟩ := hper
  set c : ℝ := y / (2 * Real.pi) with hc
  have hcP : (c : ℂ) * P = y * Complex.I := by
    have hy' : c * (2 * Real.pi) = y := by rw [hc]; field_simp
    rw [hP, ← hy']
    push_cast
    ring
  set H : ℂ → ℂ := fun s ↦ G s - c * s with hH
  have hH1 : ∀ s ∈ T, H (s + P) = H s := fun s hs ↦ by
    simp only [hH]
    rw [show G (s + P) = G s + c * P by rw [hcP, ← hy s hs]; ring]
    ring
  have hHn : ∀ s ∈ T, ∀ n : ℤ, H (s + n * P) = H s := by
    intro s hs n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show s + ((k + 1 : ℤ) : ℂ) * P = s + ((k : ℤ) : ℂ) * P + P by push_cast; ring,
        hH1 _ (hshift s hs _), ih]
    | pred k ih =>
      have h1 := hH1 _ (hshift s hs (-(k : ℤ) - 1))
      rw [show s + ((-(k : ℤ) - 1 : ℤ) : ℂ) * P + P = s + ((-(k : ℤ) : ℤ) : ℂ) * P by
        push_cast; ring] at h1
      rw [← h1, ih]
  have hlog : ∀ ζ : ℂ, r < ‖ζ‖ → ‖ζ‖ < 1 → Complex.log ζ ∈ T := fun ζ h1 h2 ↦ by
    rw [hT, mem_ofPred_eq, Complex.log_re]
    exact ⟨Real.log_lt_log hr h1, Real.log_neg (hr.trans h1) h2⟩
  have hFexp : ∀ s ∈ T, H (Complex.log (Complex.exp s)) = H s := fun s hs ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero s))
    rw [hn, ← hP, hHn s hs n]
  refine ⟨c, fun ζ ↦ H (Complex.log ζ), fun ζ hζ ↦ ?_, fun ζ h1 h2 ↦ ?_⟩
  · have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hr.trans hζ.1)
    set s₀ := Complex.log ζ with hs₀
    have hs₀T : s₀ ∈ T := hlog ζ hζ.1 hζ.2
    have hloc : (fun z ↦ H (Complex.log z)) =ᶠ[𝓝 ζ]
        fun z ↦ H (s₀ + Complex.log (z / ζ)) := by
      have hz0 : ∀ᶠ z in 𝓝 ζ, z ≠ 0 := eventually_ne_nhds hζ0
      have hcont : ContinuousAt (fun z ↦ s₀ + Complex.log (z / ζ)) ζ :=
        continuousAt_const.add ((continuousAt_id.div_const ζ).clog (by simp [hζ0]))
      have hmem : ∀ᶠ z in 𝓝 ζ, s₀ + Complex.log (z / ζ) ∈ T :=
        hcont.preimage_mem_nhds (hTo.mem_nhds (by simpa [hζ0] using hs₀T))
      filter_upwards [hz0, hmem] with z hz hzT
      have : Complex.exp (s₀ + Complex.log (z / ζ)) = z := by
        rw [Complex.exp_add, hs₀, Complex.exp_log hζ0, Complex.exp_log (div_ne_zero hz hζ0),
          mul_div_cancel₀ _ hζ0]
      conv_lhs => rw [← this]
      exact hFexp _ hzT
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ hloc).differentiableWithinAt
    have hHd : DifferentiableAt ℂ H (s₀ + Complex.log (ζ / ζ)) := by
      rw [div_self hζ0, Complex.log_one, add_zero]
      exact (hG _ hs₀T).differentiableAt.sub (differentiableAt_id.const_mul _)
    exact hHd.comp ζ (((differentiableAt_id.div_const ζ).clog (by simp [hζ0])).const_add s₀)
  · have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hr.trans h1)
    have h3 : (G (Complex.log ζ)).re = w ζ := by
      have := hGw (hlog ζ h1 h2)
      simpa [Complex.exp_log hζ0] using this
    simp only [hH, Complex.sub_re, Complex.re_ofReal_mul, Complex.log_re, h3]
    ring

end FRS
