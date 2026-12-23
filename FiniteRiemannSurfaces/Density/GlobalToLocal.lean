/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Density.Distance
public import FiniteRiemannSurfaces.Disc.Kernel
public import FiniteRiemannSurfaces.Disc.Local

/-!
# From the densities to the local conditions (blueprint M14, part D)

If the upper density of `Λ` is less than one (the lower density is larger than one), then the local
condition `LCp` (`LCm`) holds near every end, for all large radii. Near the boundary and for a fixed
radius, the metric, the discs and the Green functions of the surface are close to those of the
collar.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A disc of a fixed radius whose centre is near the unit circle stays near the unit circle. -/
theorem exists_norm_lt_of_dd {t : ℝ} (ht : t < 1) (T : ℝ) : ∃ s < (1 : ℝ), ∀ ζ w : ℂ, s < ‖ζ‖ →
    ‖ζ‖ < 1 → ‖w‖ < 1 → dd ζ w < T → t < ‖w‖ := by
  set t' := max t 0
  have ht'1 : t' < 1 := max_lt ht one_pos
  refine ⟨Real.tanh ((2 * Real.artanh t' + T) / 2), Real.tanh_lt_one _,
    fun ζ w hζ hζ1 hw hd ↦ ?_⟩
  by_contra h
  have h0 : dd 0 w ≤ 2 * Real.artanh t' := by
    rw [dD_zero_left]
    exact mul_le_mul_of_nonneg_left (Real.artanh_le_artanh (by linarith [norm_nonneg w]) ht'1
      ((not_lt.1 h).trans (le_max_left _ _))) zero_le_two
  have h1 := dD_triangle (a := 0) (b := w) (c := ζ) (by simp) hw hζ1
  rw [dd_symm w ζ, dD_zero_left ζ] at h1
  have h2 : Real.artanh ‖ζ‖ < (2 * Real.artanh t' + T) / 2 := by linarith
  have h3 := Real.tanh_strictMono h2
  rw [Real.tanh_artanh ⟨by linarith [norm_nonneg ζ], hζ1⟩] at h3
  exact lt_asymm hζ h3

/-- The kernel `gR` increases with the radius. -/
private theorem gR_le_gR {R R' d : ℝ} (hR : 0 < R) (h : R ≤ R') : gR R d ≤ gR R' d := by
  have h0 : 0 < Real.tanh (R / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
  refine max_le_max le_rfl (sub_le_sub_right (Real.log_le_log h0 ?_) _)
  exact Real.tanh_strictMono.monotone (by linarith)

/-- The mass of the kernel increases with the radius. -/
private theorem discMass_mono {R R' : ℝ} (hR : 0 < R) (h : R ≤ R') (μ : Measure ℂ) (z : ℂ) :
    discMass R μ z ≤ discMass R' μ z := by
  refine ENNReal.div_le_div_right (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_) _
  unfold kap
  split_ifs
  exacts [gR_le_gR hR h, le_rfl]

/-- The mass of the kernel is at most the integral of the kernel without the cut. -/
private theorem discMass_le_lintegral_gR (R : ℝ) (μ : Measure ℂ) (z : ℂ) : discMass R μ z ≤
    (∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd z w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) := by
  refine ENNReal.div_le_div_right (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal ?_) _
  unfold kap
  split_ifs
  exacts [le_rfl, le_max_left _ _]

/-- A sum over `A` of a function bounded by `g` on `B` and by a constant on a finite set `E`. -/
private theorem tsum_subtype_le_add {α : Type*} {A B E : Set α} {f g : α → ℝ≥0∞} {N : ℕ}
    {M : ℝ≥0∞} (hE : E.encard ≤ N)
    (h : ∀ x ∈ A, f x ≠ 0 → x ∈ B ∧ f x ≤ g x ∨ x ∈ E ∧ f x ≤ M) :
    ∑' x : A, f x ≤ (∑' x : B, g x) + N * M := by
  have h1 : ∑' x : A, f x ≤ (∑' x : B, g x) + ∑' _ : E, M := by
    rw [tsum_subtype A f, tsum_subtype B g, tsum_subtype E fun _ ↦ M, ← tsum_add]
    refine tsum_le_tsum fun x ↦ indicator_apply_le' (fun hx ↦ ?_) fun _ ↦ zero_le
    by_cases h0 : f x = 0
    · simp [h0]
    rcases h x hx h0 with ⟨hB, hle⟩ | ⟨hE, hle⟩
    · rw [indicator_of_mem hB]
      exact hle.trans le_self_add
    · rw [indicator_of_mem hE]
      exact hle.trans le_add_self
  refine h1.trans (add_le_add le_rfl ?_)
  rw [ENNReal.tsum_set_const]
  exact mul_le_mul_left (by exact_mod_cast hE) M

variable (S : FiniteSurface X)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The sum over the points of a collar, written as a sum over points of the surface. -/
private theorem discSum_pts (i : Fin S.numEnds) (s R : ℝ) (Λ : Set X) (ζ : ℂ) :
    discSum R (S.pts i s Λ) ζ =
      ∑' x : ↥(Λ ∩ S.funnel i s), ENNReal.ofReal (kap R ζ (S.collar i x)) :=
  tsum_image (fun w ↦ ENNReal.ofReal (kap R ζ w)) <|
    (S.collar i).injOn.mono fun _ hx ↦ hx.2.1

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] in
/-- The integral of a function of the collar coordinate for the pushed measure. -/
private theorem lintegral_push (i : Fin S.numEnds) (s : ℝ) (μ : Measure X) {g : ℂ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ w in 𝔻, g w ∂S.push i s μ = ∫⁻ x in S.funnel i s, g (S.collar i x) ∂μ := by
  have hF := (FiniteSurface.isOpen_funnel (S := S) (i := i) s).measurableSet
  have hm : AEMeasurable (S.collar i) (μ.restrict (S.funnel i s)) :=
    ((S.collar i).continuousOn.mono fun x (hx : x ∈ S.funnel i s) ↦ hx.1).aemeasurable hF
  have hD : ∀ᵐ w ∂S.push i s μ, w ∈ 𝔻 :=
    (ae_map_iff hm measurableSet_ball).2 <| (ae_restrict_iff' hF).2 <|
      .of_forall fun x hx ↦ mem_ball_zero_iff.2 hx.2.2
  rw [Measure.restrict_eq_self_of_ae_mem hD]
  exact lintegral_map' hg.aemeasurable hm

/-- The kernel `gR` around a point is measurable. -/
private theorem measurable_gR_dd (R : ℝ) (ζ : ℂ) :
    Measurable fun w ↦ ENNReal.ofReal (gR R (dd ζ w)) := by
  have h : Measurable Real.artanh := by
    unfold Real.artanh
    fun_prop
  have h1 : Measurable fun w ↦ dd ζ w := by
    unfold dd
    simp only [TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
    exact (h.comp (by fun_prop)).const_mul 2
  have h2 : Measurable fun d ↦ gR R d := by
    unfold gR
    simp only [Real.tanh_eq_sinh_div_cosh]
    fun_prop
  exact (h2.comp h1).ennreal_ofReal

variable (hS : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))

omit [MeasurableSpace X] [BorelSpace X] in
/-- The Green function of the preimage of a disc of the collar. -/
private theorem green_collar_disc (i : Fin S.numEnds) {ζ : ℂ} {ρ : ℝ} (hζ : ζ ∈ 𝔻) (hρ : 0 < ρ)
    (hsub : ∀ w ∈ 𝔻, dd ζ w < ρ → S.inner i < ‖w‖) :
    let V := (S.collar i).symm '' {w ∈ 𝔻 | dd ζ w < ρ}
    IsOpen V ∧ V ⊆ S.carrier ∧
      ∀ x ∈ (S.collar i).source, ‖S.collar i x‖ < 1 → dd ζ (S.collar i x) < ρ →
        S.collar i x ≠ ζ →
          x ∈ V ∧ green V ((S.collar i).symm ζ) x = gR ρ (dd ζ (S.collar i x)) := by
  intro V
  have hi := S.inner_mem i
  have htar : {w ∈ 𝔻 | dd ζ w < ρ} ⊆ (S.collar i).target := fun w hw ↦ by
    rw [S.collar_target i]
    exact ⟨hsub w hw.1 hw.2,
      (mem_ball_zero_iff.1 hw.1).trans ((one_lt_inv₀ hi.1).2 hi.2)⟩
  have hset : {w ∈ 𝔻 | dd ζ w < ρ} = 𝔻 ∩ {w | dd w ζ < ρ} := by
    ext w
    exact and_congr_right fun _ ↦ by rw [mem_ofPred_eq, dd_symm]
  refine ⟨?_, ?_, fun x hx hx1 hxd hne ↦ ?_⟩
  · exact (S.collar i).isOpen_image_symm_of_subset_target (hset ▸ isOpen_disc_dd hζ ρ) htar
  · rintro _ ⟨w, hw, rfl⟩
    have h := htar hw
    refine (S.mem_carrier_iff i _ ((S.collar i).map_target h)).2 ?_
    rw [(S.collar i).right_inv h]
    exact mem_ball_zero_iff.1 hw.1
  have hw : S.collar i x ∈ 𝔻 := mem_ball_zero_iff.2 hx1
  have h := green_image_disc_eq_gR S i hζ hρ hsub hw hxd hne
  rw [(S.collar i).left_inv hx] at h
  exact ⟨⟨_, ⟨hw, hxd⟩, (S.collar i).left_inv hx⟩, h⟩

include hH

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The geometry of the disc of radius `r` of the surface around a point of a collar which is near
the boundary. -/
private theorem exists_near {t : ℝ} (ht₀ : ∀ i, S.inner i < t) (ht : t < 1) {r η T : ℝ}
    (hr : 1 ≤ r) (hη : 0 < η) (hT : (1 + η) * r ≤ T) :
    ∃ s < (1 : ℝ), ∀ i, ∀ ζ : ℂ, s < ‖ζ‖ → ‖ζ‖ < 1 →
      let p := (S.collar i).symm ζ
      p ∈ S.funnel i t ∧ S.collar i p = ζ ∧ p ∈ hypDisc S.carrier p r ∧
      (∀ w ∈ 𝔻, dd ζ w < T → t < ‖w‖) ∧
      (∀ ρ ≤ r / (1 + η), (S.collar i).symm '' {w ∈ 𝔻 | dd ζ w < ρ} ⊆ hypDisc S.carrier p r) ∧
      ∀ q ∈ hypDisc S.carrier p r, q ∈ S.funnel i t ∧ dd ζ (S.collar i q) < (1 + η) * r := by
  obtain ⟨s₁, hs₁, h₁⟩ := exists_hypDisc_dd_comparison S hH hr hη
  obtain ⟨s₂, hs₂, h₂⟩ := exists_norm_lt_of_dd ht T
  refine ⟨max (max s₁ s₂) t, max_lt (max_lt hs₁ hs₂) ht, fun i ζ hζ hζ1 ↦ ?_⟩
  intro p
  obtain ⟨hζs, htζ⟩ := max_lt_iff.1 hζ
  obtain ⟨h1ζ, h2ζ⟩ := max_lt_iff.1 hζs
  obtain ⟨hps, hψ⟩ := collar_symm_mem S i ((ht₀ i).trans htζ) hζ1.le
  change p ∈ (S.collar i).source at hps
  change S.collar i p = ζ at hψ
  have hp : p ∈ S.funnel i s₁ := ⟨hps, by rw [hψ]; exact h1ζ, by rw [hψ]; exact hζ1⟩
  obtain ⟨hin, hout⟩ := h₁ i p hp
  rw [hψ] at hin hout
  have hpS : p ∈ S.carrier := FiniteSurface.funnel_subset_carrier _ hp
  have hdisc : ∀ w ∈ 𝔻, dd ζ w < T → t < ‖w‖ := fun w hw hd ↦
    h₂ ζ w h2ζ hζ1 (mem_ball_zero_iff.1 hw) hd
  refine ⟨⟨hps, by rw [hψ]; exact htζ, by rw [hψ]; exact hζ1⟩, hψ, ⟨hpS, ?_⟩, hdisc, ?_, ?_⟩
  · rw [hypEDist_self]
    exact ENNReal.ofReal_pos.2 (by linarith)
  · rintro ρ hρ _ ⟨w, ⟨hw, hwd⟩, rfl⟩
    obtain ⟨q, ⟨hq, hqr⟩, rfl⟩ := hin w hw (hwd.trans_le hρ)
    rwa [(S.collar i).left_inv hq]
  · intro q hq
    obtain ⟨hqs, hqd⟩ := hout q hq
    have hq1 : ‖S.collar i q‖ < 1 := (S.mem_carrier_iff i q hqs).1 hq.1
    exact ⟨⟨hqs, hdisc _ (mem_ball_zero_iff.2 hq1) (hqd.trans_le hT), hq1⟩, hqd⟩

include hS

/-- The constants of part D: the number of points and the bound of the Green function near the
pole, the comparison of the distances at small scales and the bounds of the measure. -/
private theorem exists_constants {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X}
    (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) :
    ∃ (N : ℕ) (M : ℝ) (c C : ℝ≥0) (t : ℝ), 0 ≤ M ∧ 0 < c ∧ s₀ ≤ t ∧ t < 1 ∧
      (∀ z ∈ S.carrier, (Λ ∩ hypDisc S.carrier z 2).encard ≤ N) ∧
      (∀ z ∈ S.carrier, ∀ w ∈ S.carrier, 1 / 4 ≤ dS S z w → green S.carrier z w ≤ M) ∧
      (∀ i, c • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ μ ∧ S.push i s₀ μ ≤ C • areaDisc) ∧
      ∀ i, ∀ p ∈ S.funnel i t, ∀ q ∈ S.funnel i t,
        (dS S p q ≤ 1 ∨ dd (S.collar i p) (S.collar i q) ≤ 1) →
          dd (S.collar i p) (S.collar i q) ≤ 2 * dS S p q ∧
          dS S p q ≤ 2 * dd (S.collar i p) (S.collar i q) := by
  obtain ⟨N, hN⟩ := (exists_card_le_and_separated S hS hH hΛ hsep).1 2
  obtain ⟨M, hM⟩ := exists_green_le_of_le_dS S hS hH (ε := 1 / 4) (by norm_num)
  obtain ⟨c, C, hc, hμ⟩ := exists_push_laplacian_comparison S hS hH hb h₀ h₁
  obtain ⟨sN, hsN, h4⟩ := exists_dS_dd_comparison_small S hH (η := 1) one_pos
  refine ⟨N, max M 0, c, C, max s₀ sN, le_max_right _ _, hc, le_max_left _ _, max_lt h₁ hsN, hN,
    fun z hz w hw h ↦ (hM z hz w hw h).trans (le_max_left _ _),
    fun i ↦ ⟨(hμ i).1, (hμ i).2.trans ?_⟩, fun i p hp q hq h ↦ ?_⟩
  · exact Measure.le_iff'.2 fun s ↦ by
      simp only [smul_apply]
      exact smul_le_smul_of_nonneg_left (Measure.restrict_apply_le _ s) zero_le
  · have hsub : S.funnel i (max s₀ sN) ⊆ S.funnel i sN := fun x hx ↦
      ⟨hx.1, (le_max_right _ _).trans_lt hx.2.1, hx.2.2⟩
    have h' := h4 i p (hsub hp) q (hsub hq) h
    norm_num at h'
    exact h'

omit hS hH [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The mass of the disc of radius `R` around a point near the boundary is so large that it
absorbs the constant `K`. -/
private theorem exists_discMass_push_eq {μ : Measure ℂ} {c C : ℝ≥0} {s₀ ε K R : ℝ} {ζ : ℂ}
    (hc : 0 < c) (hμ : c • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ μ) (hμC : μ ≤ C • areaDisc)
    (hε : 0 < ε) (hR : 1 ≤ R) (hζ : ζ ∈ 𝔻) (hK : K / (ε * c) + 2 ≤ R)
    (hdisc : ∀ w ∈ 𝔻, dd ζ w < R → s₀ < ‖w‖) :
    ∃ f : ℝ, 0 ≤ f ∧ discMass R μ ζ = ENNReal.ofReal f ∧ K ≤ ε * f := by
  have hFtop : discMass R μ ζ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (discMass_upper_bounds hμC hR hζ).1
  have hlow : ENNReal.ofReal (c * (R - 2)) ≤ discMass R μ ζ := by
    refine le_discMass hR hζ (le_trans ?_ hμ)
    refine Measure.le_iff.2 fun A _ ↦ ?_
    simp only [smul_apply]
    refine smul_le_smul_of_nonneg_left ?_ zero_le
    have hD : ∀ᵐ w ∂areaDisc, w ∈ 𝔻 := by
      unfold areaDisc AnalysisToolkit.hyperbolicArea
      exact Measure.ae_smul_measure
        ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)) _
    exact Measure.restrict_mono_ae (hD.mono fun w hw (hd : dd ζ w < R) ↦ hdisc w hw hd) A
  refine ⟨(discMass R μ ζ).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hFtop).symm, ?_⟩
  have hc' : (0 : ℝ) < c := hc
  have hcf : c * (R - 2) ≤ (discMass R μ ζ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hFtop).1 hlow
  have h2 := (div_le_iff₀ (mul_pos hε hc')).1 (show K / (ε * c) ≤ R - 2 by linarith)
  calc K ≤ ε * (c * (R - 2)) := by linarith
    _ ≤ ε * (discMass R μ ζ).toReal := mul_le_mul_of_nonneg_left hcf hε.le

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- Near the pole `p` of the collar, the counting sum of the kernel is at most the sum of the
Green function of the disc of the surface, plus a bounded contribution of finitely many points. -/
private theorem discSum_le_tsum_green {Λ : Set X} {s₀ t R r M : ℝ} {N : ℕ} {i : Fin S.numEnds}
    {ζ : ℂ} {p : X} (hζD : ζ ∈ 𝔻) (hR0 : 0 < R)
    (hinner : ∀ w ∈ 𝔻, dd ζ w < R → S.inner i < ‖w‖) (hpt : p ∈ S.funnel i t)
    (hψp : S.collar i p = ζ) (hpV : p ∈ hypDisc S.carrier p r)
    (hin : (S.collar i).symm '' {w ∈ 𝔻 | dd ζ w < R} ⊆ hypDisc S.carrier p r)
    (hout : ∀ q ∈ hypDisc S.carrier p r, q ∈ S.funnel i t)
    (hN : (Λ ∩ hypDisc S.carrier p 2).encard ≤ N)
    (hgreen : ∀ w ∈ S.carrier, 1 / 4 ≤ dS S p w → green S.carrier p w ≤ M)
    (h4 : ∀ x ∈ S.funnel i t, ∀ y ∈ S.funnel i t,
      (dS S x y ≤ 1 ∨ dd (S.collar i x) (S.collar i y) ≤ 1) →
        dd (S.collar i x) (S.collar i y) ≤ 2 * dS S x y ∧
        dS S x y ≤ 2 * dd (S.collar i x) (S.collar i y)) :
    discSum R (S.pts i s₀ Λ) ζ ≤
      (∑' l : ↥{l | l ∈ Λ ∧ ENNReal.ofReal (1 / 2) < hypEDist S.carrier p l ∧
        l ∈ hypDisc S.carrier p r}, ENNReal.ofReal (green (hypDisc S.carrier p r) p l)) +
        N * ENNReal.ofReal M := by
  have hp : (S.collar i).symm ζ = p := by rw [← hψp, (S.collar i).left_inv hpt.1]
  have hpS : p ∈ S.carrier := hpV.1
  have hVo : IsOpen (hypDisc S.carrier p r) := isOpen_hypDisc S.isOpen_carrier hH p r
  have hVS : hypDisc S.carrier p r ⊆ S.carrier := fun w hw ↦ hw.1
  obtain ⟨hWo, hWS, hW⟩ := green_collar_disc S i hζD hR0 hinner
  rw [hp] at hW
  rw [discSum_pts]
  refine tsum_subtype_le_add (f := fun x ↦ ENNReal.ofReal (kap R ζ (S.collar i x)))
    (g := fun l ↦ ENNReal.ofReal (green (hypDisc S.carrier p r) p l)) hN
    fun x hx h0 ↦ ?_
  have hk : 0 < kap R ζ (S.collar i x) := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h0)
  have hhalf : 1 / 2 < dd ζ (S.collar i x) := by
    by_contra h
    rw [kap, ite_eq_right h] at hk
    exact lt_irrefl _ hk
  have hkg : kap R ζ (S.collar i x) = gR R (dd ζ (S.collar i x)) := ite_eq_left hhalf
  have hdR : dd ζ (S.collar i x) < R := by
    by_contra h
    rw [hkg, gR_of_le hR0 (not_lt.1 h)] at hk
    exact lt_irrefl _ hk
  have hx1 : ‖S.collar i x‖ < 1 := hx.2.2.2
  have hne : S.collar i x ≠ ζ := fun h ↦ by
    rw [h, dd_self] at hhalf
    norm_num at hhalf
  obtain ⟨hxW, hgW⟩ := hW x hx.2.1 hx1 hdR hne
  have hxV : x ∈ hypDisc S.carrier p r := hin hxW
  have hxp : x ≠ p := fun h ↦ hne (h ▸ hψp)
  have hle : kap R ζ (S.collar i x) ≤ green (hypDisc S.carrier p r) p x := by
    rw [hkg, ← hgW]
    exact (green_nonneg_mono S hH hWo hWS ⟨ζ, ⟨hζD, by rwa [dd_self]⟩, hp⟩).2.2 _ hVo
      hin hVS x hxp
  have hxS : x ∈ S.carrier := hxV.1
  have hfin := (dS_finite_continuous_triangle S hH).1 p hpS x hxS
  by_cases hd : 1 / 2 < dS S p x
  · exact Or.inl ⟨⟨hx.1, (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hfin).2 hd, hxV⟩,
      ENNReal.ofReal_le_ofReal hle⟩
  · rw [not_lt] at hd
    have h4x := (h4 p hpt x (hout x hxV) (Or.inl (by linarith))).1
    rw [hψp] at h4x
    refine Or.inr ⟨⟨hx.1, hxS, (ENNReal.lt_ofReal_iff_toReal_lt hfin).2
      (show dS S p x < 2 by linarith)⟩, ENNReal.ofReal_le_ofReal (hle.trans ?_)⟩
    exact ((green_nonneg_mono S hH hVo hVS hpV).2.2 _ S.isOpen_carrier hVS subset_rfl x hxp).trans
      (hgreen x hxS (by linarith))

omit hS in
/-- The integral of the Green function of the disc of the surface around `p` is at most the
integral of the kernel without the cut, read in the collar. -/
private theorem setLIntegral_green_le_lintegral_gR {μ : Measure X} {s₀ t R' r : ℝ}
    (hs₀t : s₀ ≤ t) {i : Fin S.numEnds} {ζ : ℂ} {p : X} (hζD : ζ ∈ 𝔻) (hR0 : 0 < R')
    (hinner : ∀ w ∈ 𝔻, dd ζ w < R' → S.inner i < ‖w‖) (hpt : p ∈ S.funnel i t)
    (hψp : S.collar i p = ζ) (hpV : p ∈ hypDisc S.carrier p r)
    (hout : ∀ q ∈ hypDisc S.carrier p r, q ∈ S.funnel i t ∧ dd ζ (S.collar i q) < R') :
    ∫⁻ w in hypDisc S.carrier p r, ENNReal.ofReal (green (hypDisc S.carrier p r) p w) ∂μ ≤
      ∫⁻ w in 𝔻, ENNReal.ofReal (gR R' (dd ζ w)) ∂S.push i s₀ μ := by
  have hp : (S.collar i).symm ζ = p := by rw [← hψp, (S.collar i).left_inv hpt.1]
  have hVo : IsOpen (hypDisc S.carrier p r) := isOpen_hypDisc S.isOpen_carrier hH p r
  have hVS : hypDisc S.carrier p r ⊆ S.carrier := fun w hw ↦ hw.1
  obtain ⟨hUo, hUS, hU⟩ := green_collar_disc S i hζD hR0 hinner
  rw [hp] at hU
  rw [lintegral_push S i s₀ μ (measurable_gR_dd R' ζ)]
  have hVF : hypDisc S.carrier p r ⊆ S.funnel i s₀ := fun w hw ↦
    ⟨(hout w hw).1.1, hs₀t.trans_lt (hout w hw).1.2.1, (hout w hw).1.2.2⟩
  refine (setLIntegral_mono' hVo.measurableSet fun w hw ↦ ?_).trans (lintegral_mono_set hVF)
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne w p with rfl | hwp
  · rw [green_self hpV]
    exact le_max_left _ _
  have hVU : hypDisc S.carrier p r ⊆ (S.collar i).symm '' {w ∈ 𝔻 | dd ζ w < R'} := fun x hx ↦
    ⟨S.collar i x, ⟨mem_ball_zero_iff.2 (hout x hx).1.2.2, (hout x hx).2⟩,
      (S.collar i).left_inv (hout x hx).1.1⟩
  have hne : S.collar i w ≠ ζ := fun h ↦
    hwp ((S.collar i).injOn (hout w hw).1.1 hpt.1 (h.trans hψp.symm))
  obtain ⟨-, hg⟩ := hU w (hout w hw).1.1 (hout w hw).1.2.2 (hout w hw).2 hne
  rw [← hg]
  exact (green_nonneg_mono S hH hVo hVS hpV).2.2 _ hUo hVU hUS w hwp

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- Near the pole `p` of the collar, the sum of the Green function of the disc of the surface is
at most the counting sum of the kernel, plus a bounded contribution of finitely many points. -/
private theorem tsum_green_le_discSum {Λ : Set X} {s₀ t R r M : ℝ} {N : ℕ} {i : Fin S.numEnds}
    {ζ : ℂ} {p : X} (hs₀t : s₀ ≤ t) (hζD : ζ ∈ 𝔻) (hR0 : 0 < R)
    (hinner : ∀ w ∈ 𝔻, dd ζ w < R → S.inner i < ‖w‖) (hpt : p ∈ S.funnel i t)
    (hψp : S.collar i p = ζ) (hpV : p ∈ hypDisc S.carrier p r)
    (hout : ∀ q ∈ hypDisc S.carrier p r, q ∈ S.funnel i t ∧ dd ζ (S.collar i q) < R)
    (hN : (Λ ∩ hypDisc S.carrier p 2).encard ≤ N)
    (hgreen : ∀ w ∈ S.carrier, 1 / 4 ≤ dS S p w → green S.carrier p w ≤ M)
    (h4 : ∀ x ∈ S.funnel i t, ∀ y ∈ S.funnel i t,
      (dS S x y ≤ 1 ∨ dd (S.collar i x) (S.collar i y) ≤ 1) →
        dd (S.collar i x) (S.collar i y) ≤ 2 * dS S x y ∧
        dS S x y ≤ 2 * dd (S.collar i x) (S.collar i y)) :
    (∑' l : ↥{l | l ∈ Λ ∧ ENNReal.ofReal (1 / 2) < hypEDist S.carrier p l ∧
        l ∈ hypDisc S.carrier p r}, ENNReal.ofReal (green (hypDisc S.carrier p r) p l)) ≤
      discSum R (S.pts i s₀ Λ) ζ + N * ENNReal.ofReal M := by
  have hp : (S.collar i).symm ζ = p := by rw [← hψp, (S.collar i).left_inv hpt.1]
  have hpS : p ∈ S.carrier := hpV.1
  have hVo : IsOpen (hypDisc S.carrier p r) := isOpen_hypDisc S.isOpen_carrier hH p r
  have hVS : hypDisc S.carrier p r ⊆ S.carrier := fun w hw ↦ hw.1
  obtain ⟨hWo, hWS, hW⟩ := green_collar_disc S i hζD hR0 hinner
  rw [hp] at hW
  have hVW : hypDisc S.carrier p r ⊆ (S.collar i).symm '' {w ∈ 𝔻 | dd ζ w < R} := fun x hx ↦
    ⟨S.collar i x, ⟨mem_ball_zero_iff.2 (hout x hx).1.2.2, (hout x hx).2⟩,
      (S.collar i).left_inv (hout x hx).1.1⟩
  rw [discSum_pts]
  refine tsum_subtype_le_add (f := fun l ↦ ENNReal.ofReal (green (hypDisc S.carrier p r) p l))
    (g := fun x ↦ ENNReal.ofReal (kap R ζ (S.collar i x))) hN fun x hx _ ↦ ?_
  obtain ⟨hxΛ, hxd, hxV⟩ := hx
  obtain ⟨hxt, hxR⟩ := hout x hxV
  have hxS : x ∈ S.carrier := hxV.1
  have hfin := (dS_finite_continuous_triangle S hH).1 p hpS x hxS
  have hd : 1 / 2 < dS S p x := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hfin).1 hxd
  have hxp : x ≠ p := fun h ↦ by
    have h0 : dS S p x = 0 := by rw [h]; exact (dS_metric S hH).1 p
    linarith
  by_cases hdd : 1 / 2 < dd ζ (S.collar i x)
  · refine Or.inl ⟨⟨hxΛ, hxt.1, hs₀t.trans_lt hxt.2.1, hxt.2.2⟩,
      ENNReal.ofReal_le_ofReal ?_⟩
    have hne : S.collar i x ≠ ζ := fun h ↦ by
      rw [h, dd_self] at hdd
      norm_num at hdd
    obtain ⟨-, hgW⟩ := hW x hxt.1 hxt.2.2 hxR hne
    rw [kap, ite_eq_left hdd, ← hgW]
    exact (green_nonneg_mono S hH hVo hVS hpV).2.2 _ hWo hVW hWS x hxp
  · rw [not_lt] at hdd
    have h4x := (h4 p hpt x hxt (Or.inr (by rw [hψp]; linarith))).2
    rw [hψp] at h4x
    refine Or.inr ⟨⟨hxΛ, hxS, (ENNReal.lt_ofReal_iff_toReal_lt hfin).2
      (show dS S p x < 2 by linarith)⟩, ENNReal.ofReal_le_ofReal ?_⟩
    exact ((green_nonneg_mono S hH hVo hVS hpV).2.2 _ S.isOpen_carrier hVS subset_rfl x hxp).trans
      (hgreen x hxS (by linarith))

omit hS in
/-- The integral of the kernel without the cut, read in the collar, is at most the integral of
the Green function of the disc of the surface around `p`. -/
private theorem lintegral_gR_le_setLIntegral_green {μ : Measure X} {s₀ R r : ℝ}
    {i : Fin S.numEnds} {ζ : ℂ} {p : X} (hζD : ζ ∈ 𝔻) (hR0 : 0 < R)
    (hinner : ∀ w ∈ 𝔻, dd ζ w < R → S.inner i < ‖w‖) (hpt : p ∈ (S.collar i).source)
    (hψp : S.collar i p = ζ)
    (hin : (S.collar i).symm '' {w ∈ 𝔻 | dd ζ w < R} ⊆ hypDisc S.carrier p r) :
    ∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd ζ w)) ∂S.push i s₀ μ ≤
      ∫⁻ w in hypDisc S.carrier p r, ENNReal.ofReal (green (hypDisc S.carrier p r) p w) ∂μ := by
  have hp : (S.collar i).symm ζ = p := by rw [← hψp, (S.collar i).left_inv hpt]
  have hVo : IsOpen (hypDisc S.carrier p r) := isOpen_hypDisc S.isOpen_carrier hH p r
  have hVS : hypDisc S.carrier p r ⊆ S.carrier := fun w hw ↦ hw.1
  obtain ⟨hUo, hUS, hU⟩ := green_collar_disc S i hζD hR0 hinner
  rw [hp] at hU
  rw [lintegral_push S i s₀ μ (measurable_gR_dd R ζ), ← lintegral_indicator hVo.measurableSet]
  refine (setLIntegral_mono' (FiniteSurface.isOpen_funnel s₀).measurableSet fun w hw ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  rcases le_or_gt (gR R (dd ζ (S.collar i w))) 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0]
    exact zero_le
  have hd : dd ζ (S.collar i w) < R := by
    by_contra h
    rw [gR_of_le hR0 (not_lt.1 h)] at h0
    exact lt_irrefl _ h0
  have hne : S.collar i w ≠ ζ := fun h ↦ by
    rw [h, dd_self, gR, zero_div, Real.tanh_zero, Real.log_zero, sub_zero, max_eq_left] at h0
    · exact lt_irrefl _ h0
    refine Real.log_nonpos ?_ (Real.tanh_lt_one _).le
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (by linarith)) (Real.cosh_pos _).le
  obtain ⟨hwU, hg⟩ := hU w hw.1 hw.2.2 hd hne
  have hUV := hin
  have hwp : w ≠ p := fun h ↦ hne (h ▸ hψp)
  rw [indicator_of_mem (hUV hwU), ← hg]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (green_nonneg_mono S hH hUo hUS ⟨ζ, ⟨hζD, by rwa [dd_self]⟩, hp⟩).2.2 _ hVo hUV hVS w hwp

omit hS hH [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Dividing a radius `R` twice by `1 + 1 / (4 R)` shrinks it by at most `1`. -/
private theorem sub_one_le_div_div {R η : ℝ} (hη : 0 < η) (hηR : η * R = 1 / 4)
    (hη1 : η ≤ 1 / 4) : R - 1 ≤ R / (1 + η) / (1 + η) := by
  have h1η : 0 < 1 + η := by linarith
  rw [div_div, le_div_iff₀ (mul_pos h1η h1η)]
  have : (R - 1) * ((1 + η) * (1 + η)) =
      R + 2 * (η * R) + η * (η * R) - (1 + 2 * η + η * η) := by ring
  rw [this, hηR]
  nlinarith

/-- **D1.** If the upper density is less than one, the local condition `LCp` holds near every end
for all large radii. -/
theorem LCp_of_upperDensity_lt_one {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (h : upperDensity S.carrier μ Λ < 1) :
    ∃ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ s < 1, ∀ i,
      LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ) := by
  -- a margin in the density
  obtain ⟨q, hq, hq1⟩ := exists_between (max_lt h (ENNReal.ofReal_lt_one.2
    (by norm_num : (1 / 4 : ℝ) < 1)))
  obtain ⟨hqd, hq4⟩ := max_lt_iff.1 hq
  have hqt : q ≠ ∞ := hq1.ne_top
  set ε := (1 - q.toReal) / 3 with hε
  have hq4' : 1 / 4 < q.toReal := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hqt).1 hq4
  have hq1' : q.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hqt ENNReal.one_ne_top).2 hq1
  have hε0 : 0 < ε := by positivity [sub_pos.2 hq1']
  have hqε : q = ENNReal.ofReal (1 - 3 * ε) := by
    rw [hε, show 1 - 3 * ((1 - q.toReal) / 3) = q.toReal by ring, ENNReal.ofReal_toReal hqt]
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hqd)
  obtain ⟨N, M, c, C, t, hM, hc, hs₀t, ht1, hN, hgreen, hμ, h4⟩ :=
    exists_constants S hS hH hb hΛ hsep h₀ h₁
  have := Real.pi_pos
  set K : ℝ := N * M + C / Real.pi + 2 * C
  have hK0 : 0 ≤ K := by positivity
  refine ⟨ε, hε0, max (max r₁ 1) (K / (ε * c) + 2), fun R hR ↦ ?_⟩
  obtain ⟨hR', hRK⟩ := max_le_iff.1 hR
  obtain ⟨hRr, hR1⟩ := max_le_iff.1 hR'
  have hR0 : 0 < R := one_pos.trans_le hR1
  set η := 1 / (4 * R) with hη
  have hη0 : 0 < η := by positivity
  have hηR : η * R = 1 / 4 := by rw [hη]; field_simp
  have hη1 : η ≤ 1 / 4 := by
    rw [hη]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  set r := (1 + η) * R with hr
  have hRr' : R ≤ r := le_mul_of_one_le_left hR0.le (by linarith)
  set R' := (1 + η) * r with hR'def
  have hrR' : r ≤ R' := le_mul_of_one_le_left (hR0.le.trans hRr') (by linarith)
  have hR'1 : R' ≤ R + 1 := by
    have : R' = R + 2 * (η * R) + η * (η * R) := by rw [hR'def, hr]; ring
    rw [this, hηR]
    linarith
  obtain ⟨s, hs1, hs⟩ := exists_near S hH (t := t) (fun i ↦ (h₀ i).trans_le hs₀t) ht1
    (r := r) (η := η) (T := R + 1) (hR1.trans hRr') hη0 hR'1
  refine ⟨s, hs1, fun i ζ hζ hζ1 ↦ ?_⟩
  obtain ⟨hpt, hψp, hpV, hdisc, hin, hout⟩ := hs i ζ hζ hζ1
  set p := (S.collar i).symm ζ
  have hpS : p ∈ S.carrier := hpV.1
  have hζD : ζ ∈ 𝔻 := mem_ball_zero_iff.2 hζ1
  have hinner : ∀ ρ ≤ R + 1, ∀ w ∈ 𝔻, dd ζ w < ρ → S.inner i < ‖w‖ := fun ρ hρ w hw hd ↦
    ((h₀ i).trans_le hs₀t).trans (hdisc w hw (hd.trans_le hρ))
  have hrr : R ≤ r / (1 + η) := by rw [hr, mul_div_cancel_left₀ _ (by positivity)]
  -- the sum, the integral and the two masses of the disc
  have hsum := discSum_le_tsum_green S hH (s₀ := s₀) hζD hR0 (hinner R (by linarith)) hpt hψp hpV
    (hin R hrr) (fun q hq ↦ (hout q hq).1) (hN p hpS) (hgreen p hpS) (h4 i)
  have hmass := setLIntegral_green_le_lintegral_gR S hH (μ := μ) hs₀t hζD
    (hR0.trans_le (hRr'.trans hrR')) (hinner R' hR'1) hpt hψp hpV hout
  have hup := (discMass_upper_bounds (hμ i).2 hR1 hζD)
  have hG : (∫⁻ w in 𝔻, ENNReal.ofReal (gR R' (dd ζ w)) ∂S.push i s₀ μ) /
      ENNReal.ofReal (2 * Real.pi) ≤
        discMass R (S.push i s₀ μ) ζ + ENNReal.ofReal (2 * C + C / Real.pi) := by
    refine (discMass_upper_bounds (hμ i).2 (hR1.trans (hRr'.trans hrR')) hζD).2.1.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
    have hmono := discMass_mono (hR0.trans_le (hRr'.trans hrR')) hR'1 (S.push i s₀ μ) ζ
    exact add_le_add (hmono.trans hup.2.2) le_rfl
  -- the density at `p`
  have hratio : densityRatio S.carrier μ Λ r p ≤ q :=
    (le_iSup₂ (f := fun z (_ : z ∈ S.carrier) ↦ densityRatio S.carrier μ Λ r z) p hpS).trans
      (hr₁ r (hRr.trans hRr')).le
  unfold densityRatio at hratio
  rw [ENNReal.div_le_iff_le_mul (Or.inr hqt) (Or.inr (pos_of_gt hq4).ne')] at hratio
  have htot : discSum R (S.pts i s₀ Λ) ζ ≤ ENNReal.ofReal (1 - 3 * ε) *
      (discMass R (S.push i s₀ μ) ζ + ENNReal.ofReal (2 * C + C / Real.pi)) +
        N * ENNReal.ofReal M := by
    refine hsum.trans (add_le_add (hratio.trans ?_) le_rfl)
    rw [hqε]
    exact mul_le_mul_right ((ENNReal.div_le_div_right hmass _).trans hG) _
  -- arithmetic
  obtain ⟨f, hf0, hFf, hKf⟩ := exists_discMass_push_eq hc (hμ i).1 (hμ i).2 hε0 hR1 hζD hRK
    fun w hw hd ↦ hs₀t.trans_lt (hdisc w hw (hd.trans (by linarith)))
  have h13 : 0 ≤ 1 - 3 * ε := by linarith
  refine htot.trans ?_
  rw [hFf, ← ENNReal.ofReal_add hf0 (by positivity), ← ENNReal.ofReal_mul h13,
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg h13 (by positivity)) (by positivity),
    ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (1 - 3 * ε) * (2 * C + C / Real.pi) ≤ 2 * C + C / Real.pi :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have : 0 ≤ ε * f := mul_nonneg hε0.le hf0
  linarith

/-- **D2.** If the lower density is larger than one, the local condition `LCm` holds near every end
for all large radii. -/
theorem LCm_of_one_lt_lowerDensity {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (h : 1 < lowerDensity S.carrier μ Λ) :
    ∃ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ s < 1, ∀ i,
      LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ) := by
  -- a margin in the density
  obtain ⟨q, hq1, hq⟩ := exists_between (lt_min h (ENNReal.one_lt_ofReal.2
    (by norm_num : (1 : ℝ) < 7 / 4)))
  obtain ⟨hqd, hq4⟩ := lt_min_iff.1 hq
  have hqt : q ≠ ∞ := hq4.ne_top
  set ε := (q.toReal - 1) / 3 with hε
  have hq4' : q.toReal < 7 / 4 := (ENNReal.lt_ofReal_iff_toReal_lt hqt).1 hq4
  have hq1' : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqt).2 hq1
  have hε0 : 0 < ε := by positivity [sub_pos.2 hq1']
  have hqε : q = ENNReal.ofReal (1 + 3 * ε) := by
    rw [hε, show 1 + 3 * ((q.toReal - 1) / 3) = q.toReal by ring, ENNReal.ofReal_toReal hqt]
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hqd)
  obtain ⟨N, M, c, C, t, hM, hc, hs₀t, ht1, hN, hgreen, hμ, h4⟩ :=
    exists_constants S hS hH hb hΛ hsep h₀ h₁
  set K : ℝ := N * M + 4 * C
  have hK0 : 0 ≤ K := by positivity
  refine ⟨ε, hε0, max (max (2 * r₁) 2) (K / (ε * c) + 2), fun R hR ↦ ?_⟩
  obtain ⟨hR', hRK⟩ := max_le_iff.1 hR
  obtain ⟨hRr, hR2⟩ := max_le_iff.1 hR'
  have hR0 : 0 < R := two_pos.trans_le hR2
  have hR1 : 1 ≤ R := one_le_two.trans hR2
  set η := 1 / (4 * R) with hη
  have hη0 : 0 < η := by positivity
  have hηR : η * R = 1 / 4 := by rw [hη]; field_simp
  have hη1 : η ≤ 1 / 4 := by
    rw [hη]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have h1η : 0 < 1 + η := by linarith
  set r := R / (1 + η)
  have hrR : r * (1 + η) = R := div_mul_cancel₀ R h1η.ne'
  have hRr2 : R / 2 ≤ r := div_le_div_of_nonneg_left hR0.le h1η (by linarith)
  set R'' := r / (1 + η)
  have hR''r : R'' ≤ r := div_le_self (div_nonneg hR0.le h1η.le) (by linarith)
  have hrR' : r ≤ R := div_le_self hR0.le (by linarith)
  have hR''1 : R - 1 ≤ R'' := sub_one_le_div_div hη0 hηR (by linarith)
  have hR''0 : 0 < R'' := by linarith
  obtain ⟨s, hs1, hs⟩ := exists_near S hH (t := t) (fun i ↦ (h₀ i).trans_le hs₀t) ht1
    (r := r) (η := η) (T := R) (by linarith) hη0 (by rw [mul_comm, hrR])
  refine ⟨s, hs1, fun i ζ hζ hζ1 ↦ ?_⟩
  obtain ⟨hpt, hψp, hpV, hdisc, hin, hout⟩ := hs i ζ hζ hζ1
  set p := (S.collar i).symm ζ
  have hpS : p ∈ S.carrier := hpV.1
  have hζD : ζ ∈ 𝔻 := mem_ball_zero_iff.2 hζ1
  have hinner : ∀ ρ ≤ R, ∀ w ∈ 𝔻, dd ζ w < ρ → S.inner i < ‖w‖ := fun ρ hρ w hw hd ↦
    ((h₀ i).trans_le hs₀t).trans (hdisc w hw (hd.trans_le hρ))
  have hrr : (1 + η) * r = R := by rw [mul_comm, hrR]
  -- the sum, the integral and the two masses of the disc
  have hsum := tsum_green_le_discSum S hH hs₀t hζD hR0 (hinner R le_rfl) hpt hψp hpV
    (fun q hq ↦ ⟨(hout q hq).1, hrr ▸ (hout q hq).2⟩) (hN p hpS) (hgreen p hpS) (h4 i)
  have hmass := lintegral_gR_le_setLIntegral_green S hH (μ := μ) (s₀ := s₀) hζD hR''0
    (hinner R'' (hR''r.trans hrR')) hpt.1 hψp (hin R'' le_rfl)
  have hG : discMass R (S.push i s₀ μ) ζ ≤
      (∫⁻ w in hypDisc S.carrier p r, ENNReal.ofReal (green (hypDisc S.carrier p r) p w) ∂μ) /
        ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * C) := by
    have h3 := (discMass_upper_bounds (hμ i).2 (R := R - 1) (by linarith) hζD).2.2
    rw [sub_add_cancel] at h3
    refine h3.trans (add_le_add ?_ le_rfl)
    refine (discMass_mono (by linarith) hR''1 _ _).trans ?_
    exact (discMass_le_lintegral_gR _ _ _).trans (ENNReal.div_le_div_right hmass _)
  -- the density at `p`
  have hratio : q ≤ densityRatio S.carrier μ Λ r p :=
    (hr₁ r (by linarith)).le.trans
      (iInf₂_le (f := fun z (_ : z ∈ S.carrier) ↦ densityRatio S.carrier μ Λ r z) p hpS)
  unfold densityRatio at hratio
  have htot := (ENNReal.mul_le_of_le_div hratio).trans hsum
  rw [hqε] at htot
  -- arithmetic
  obtain ⟨f, hf0, hFf, hKf⟩ := exists_discMass_push_eq hc (hμ i).1 (hμ i).2 hε0 hR1 hζD hRK
    fun w hw hd ↦ hs₀t.trans_lt (hdisc w hw hd)
  have h13 : 0 ≤ 1 + 3 * ε := by linarith
  have h2 : ENNReal.ofReal (1 + 3 * ε) * discMass R (S.push i s₀ μ) ζ ≤
      discSum R (S.pts i s₀ Λ) ζ + ENNReal.ofReal (N * M + (1 + 3 * ε) * (2 * C)) := by
    refine (mul_le_mul_right hG _).trans ?_
    rw [mul_add, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hM)
      (mul_nonneg h13 (by positivity)), ← add_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul h13]
    exact add_le_add htot le_rfl
  have h3 : (1 + 3 * ε) * (2 * C) ≤ 2 * (2 * C) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : ENNReal.ofReal (1 + ε) * discMass R (S.push i s₀ μ) ζ +
      ENNReal.ofReal (N * M + (1 + 3 * ε) * (2 * C)) ≤
        ENNReal.ofReal (1 + 3 * ε) * discMass R (S.push i s₀ μ) ζ := by
    rw [hFf, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul h13,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) hf0)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) (mul_nonneg h13 (by positivity)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ ε * f := mul_nonneg hε0.le hf0
    linarith
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h5.trans h2)

end FRS.Density
