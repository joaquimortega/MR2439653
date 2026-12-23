/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Basic
public import FiniteRiemannSurfaces.Green
public import FiniteRiemannSurfaces.Extension
public import FiniteRiemannSurfaces.WeightTools

/-!
# Densities on the surface: local conditions near the ends, and the facts used (blueprint M14)

The first part has the facts used on the metric and on the area (proof documents M03, M04, M08), and
the second one those on the Green function (M05).
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Density

open Disc

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The images in the collar `i` of the points of `Λ` in the funnel `s < |ζ| < 1`. -/
noncomputable def _root_.FRS.FiniteSurface.pts (S : FiniteSurface X) (i : Fin S.numEnds) (s : ℝ)
    (Λ : Set X) : Set ℂ :=
  S.collar i '' (Λ ∩ S.funnel i s)

/-- The measure `μ` of the funnel `s < |ζ| < 1`, pushed forward by the collar `i`. -/
noncomputable def _root_.FRS.FiniteSurface.push (S : FiniteSurface X) (i : Fin S.numEnds) (s : ℝ)
    (μ : Measure X) : Measure ℂ := (μ.restrict (S.funnel i s)).map (S.collar i)

/-- Local conditions near the end. -/
def LCp (R ε s : ℝ) (Λ : Set ℂ) (μ : Measure ℂ) : Prop := ∀ ζ : ℂ, s < ‖ζ‖ → ‖ζ‖ < 1 →
  discSum R Λ ζ ≤ ENNReal.ofReal (1 - ε) * discMass R μ ζ

/-- The local condition near the end for the lower density. -/
def LCm (R ε s : ℝ) (Λ : Set ℂ) (μ : Measure ℂ) : Prop := ∀ ζ : ℂ, s < ‖ζ‖ → ‖ζ‖ < 1 →
  ENNReal.ofReal (1 + ε) * discMass R μ ζ ≤ discSum R Λ ζ

/-- The Green function of the hyperbolic disc `D(z, r)` of the surface, with pole at `z`. -/
noncomputable def P (S : FiniteSurface X) (r : ℝ) (z w : X) : ℝ := green (hypDisc S.carrier z r) z w

/-- The hyperbolic distance of the surface, as a real number. -/
noncomputable def dS (S : FiniteSurface X) (p q : X) : ℝ := (hypEDist S.carrier p q).toReal

/-- the part of the disc where the averaging fails -/
def bad (S : FiniteSurface X) (s a r : ℝ) (z : X) : Set X :=
  {w ∈ S.carrier | w ∈ S.core s ∨ dS S z w < a ∨ (r - a ≤ dS S z w ∧ dS S z w < r)}

variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier))
  (hH : HasFunction (closure S.carrier))

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The surface is not the whole compact surface: it has a boundary curve. -/
private theorem carrier_ne_univ : S.carrier ≠ univ := by
  intro h
  set i : Fin S.numEnds := ⟨0, S.numEnds_pos⟩
  have hi := S.inner_mem i
  have h1 : (1 : ℂ) ∈ (S.collar i).target := by
    rw [S.collar_target i]
    refine ⟨by simpa using hi.2, ?_⟩
    simpa using (one_lt_inv₀ hi.1).2 hi.2
  have h2 := (S.mem_carrier_iff i _ ((S.collar i).map_target h1)).1 (h ▸ mem_univ _)
  rw [(S.collar i).right_inv h1] at h2
  simp at h2

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- `HasFunction` passes to smaller sets. -/
private theorem hasFunction_mono {A B : Set X} (h : HasFunction A) (hBA : B ⊆ A) :
    HasFunction B := by
  obtain ⟨H, W, M, hW, hAW, hd, hM, hc⟩ := h
  exact ⟨H, W, M, hW, hBA.trans hAW, hd, fun x hx ↦ hM x (hBA hx), hc⟩

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The funnels are open. -/
theorem isOpen_funnel (i : Fin S.numEnds) (s : ℝ) : IsOpen (S.funnel i s) :=
  (S.collar i).isOpen_inter_preimage (s := {ζ : ℂ | s < ‖ζ‖ ∧ ‖ζ‖ < 1})
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] in
/-- The funnels are contained in the surface. -/
theorem funnel_subset_carrier (i : Fin S.numEnds) (s : ℝ) : S.funnel i s ⊆ S.carrier :=
  fun x hx ↦ (S.mem_carrier_iff i x hx.1).2 hx.2.2

/-- Scalar multiples of a measure increase with the scalar. -/
private theorem smul_measure_mono {α : Type*} [MeasurableSpace α] {c c' : ℝ≥0} (h : c ≤ c')
    (m : Measure α) : c • m ≤ c' • m :=
  Measure.le_iff'.2 fun s ↦ by
    simp only [smul_apply]
    exact smul_le_smul_of_nonneg_right h zero_le

/-- Push-forwards preserve the order of measures. -/
private theorem map_le_map_of_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {m₁ m₂ : Measure α} (h : m₁ ≤ m₂) (hf : AEMeasurable f m₂) :
    m₁.map f ≤ m₂.map f :=
  Measure.le_iff.2 fun s hs ↦ by
    rw [Measure.map_apply_of_aemeasurable (hf.mono_measure h) hs,
      Measure.map_apply_of_aemeasurable hf hs]
    exact h _

section Needs
include hS hH

omit hS [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The distance of the surface is finite, continuous and satisfies the triangle inequality. -/
theorem dS_finite_continuous_triangle :
    (∀ p ∈ S.carrier, ∀ q ∈ S.carrier, hypEDist S.carrier p q ≠ ∞) ∧
    ContinuousOn (fun x : X × X ↦ dS S x.1 x.2) (S.carrier ×ˢ S.carrier) ∧
    ∀ p q x, hypEDist S.carrier p x ≤ hypEDist S.carrier p q + hypEDist S.carrier q x := by
  have hfin : ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, hypEDist S.carrier p q ≠ ∞ := fun p hp q hq ↦
    hypEDist_ne_top S.isOpen_carrier S.isConnected_carrier.isPreconnected hp hq
  refine ⟨hfin, ?_, hypEDist_triangle⟩
  exact ENNReal.continuousOn_toReal.comp
    (continuousOn_hypEDist_prod S.isOpen_carrier hH) fun x hx ↦ hfin _ hx.1 _ hx.2

omit hS [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Almost geodesic paths: the sums along all partitions are almost the distance. -/
theorem exists_path_sum_dS_le {p q : X} (hp : p ∈ S.carrier) (hq : q ∈ S.carrier) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) S.carrier ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = 0 → t n = 1 →
        ∑ k ∈ Finset.range n, dS S (γ (t k)) (γ (t (k + 1))) ≤ dS S p q + ε := by
  have hfin := (dS_finite_continuous_triangle S hH).1
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ :=
    exists_almost_geodesic_Icc (V := S.carrier) hp (hfin p hp q hq) hε
  refine ⟨γ, h1, h2, h3, h4, fun n t ht h0 hn ↦ ?_⟩
  have hmem : ∀ k ≤ n, γ (t k) ∈ S.carrier := fun k hk ↦
    h2 ⟨h0 ▸ ht k.zero_le, hn ▸ ht hk⟩
  have htop : ∀ k ∈ Finset.range n, hypEDist S.carrier (γ (t k)) (γ (t (k + 1))) ≠ ∞ :=
    fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact hfin _ (hmem k hk.le) _ (hmem (k + 1) hk)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin p hp q hq, ENNReal.ofReal_ne_top⟩)
    (h5 n t ht h0 hn)
  rwa [ENNReal.toReal_sum htop, ENNReal.toReal_add (hfin p hp q hq) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at h

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The discs of radius `r` around the points of a compact set lie in a compact set. -/
theorem exists_isCompact_hypDisc_subset {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier)
    (r : ℝ) :
    ∃ L ⊆ S.carrier, IsCompact L ∧ ∀ z ∈ K, hypDisc S.carrier z r ⊆ L :=
  S.exists_isCompact_iUnion_hypDisc hS hH hK hKS r

omit [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X] hS in
/-- Near the ends the distance of the surface and that of the collar have ratio close
to `1`, at small scales. -/
theorem exists_dS_dd_comparison_small {η : ℝ} (hη : 0 < η) :
    ∃ s < (1 : ℝ), ∀ i, ∀ p ∈ S.funnel i s, ∀ q ∈ S.funnel i s,
    (dS S p q ≤ 1 ∨ dd (S.collar i p) (S.collar i q) ≤ 1) →
      dd (S.collar i p) (S.collar i q) ≤ (1 + η) * dS S p q ∧
      dS S p q ≤ (1 + η) * dd (S.collar i p) (S.collar i q) := by
  obtain ⟨s, hs, h⟩ := S.exists_dist_ratio hH hη
  refine ⟨s, hs, fun i p hp q hq hor ↦ ?_⟩
  unfold dd at hor ⊢
  have hfin : hypEDist S.carrier p q ≠ ∞ :=
    (dS_finite_continuous_triangle S hH).1 p (funnel_subset_carrier S i s hp) q
      (funnel_subset_carrier S i s hq)
  have hη1 : 0 ≤ 1 + η := by linarith
  have h0 : 0 ≤ 2 * TauCeti.hyperbolicDist (S.collar i p) (S.collar i q) :=
    mul_nonneg zero_le_two (TauCeti.hyperbolicDist_nonneg _ _)
  obtain ⟨h1, h2⟩ := (h i).2 p hp q hq <| hor.imp_left fun h1 ↦
    (ENNReal.toReal_le_toReal hfin ENNReal.one_ne_top).1 (by rwa [ENNReal.toReal_one])
  refine ⟨?_, ?_⟩
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη1,
      ENNReal.toReal_ofReal h0] at this
  · have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_ofReal (mul_nonneg hη1 h0)] at this

omit [PreconnectedSpace X] in
/-- In the collars the area of the surface is comparable with that of the disc. -/
theorem exists_push_area_comparison {A : Measure X} (hA : IsHypArea S.carrier A) {s₀ : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) :
    ∃ B ≥ (1 : ℝ≥0), ∀ i, B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A ∧
      S.push i s₀ A ≤ B • areaDisc.restrict {ζ | s₀ < ‖ζ‖} := by
  choose B hB hlo hup using fun i ↦ S.area_collar hS hH hA i ⟨h₀ i, h₁⟩
  refine ⟨max 1 (Finset.univ.sup B), le_max_left _ _, fun i ↦ ?_⟩
  have hle : B i ≤ max 1 (Finset.univ.sup B) :=
    le_max_of_le_right (Finset.le_sup (Finset.mem_univ i))
  refine ⟨le_trans ?_ (hlo i), (hup i).trans ?_⟩
  · exact smul_measure_mono (inv_anti₀ (zero_lt_one.trans_le (hB i)) hle) _
  · exact smul_measure_mono hle _

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]
  hH in
/-- The bounds of the Laplacian hold on the whole surface: `μ` is comparable there with the
hyperbolic area. No weight function is needed. -/
theorem restrict_carrier_bounds {μ A : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    (hA : IsHypArea S.carrier A) :
    ∃ c C : ℝ≥0, 0 < c ∧ c • A.restrict S.carrier ≤ μ.restrict S.carrier ∧
      μ.restrict S.carrier ≤ C • A.restrict S.carrier := by
  obtain ⟨c, C, hc, h⟩ := hb
  refine ⟨c, C, hc, ?_⟩
  -- the bounds on the source of one chart
  have hchart : ∀ e ∈ atlas ℂ X, c • A.restrict e.source ≤ μ.restrict e.source ∧
      μ.restrict e.source ≤ C • A.restrict e.source := by
    intro e he
    have key : ∀ (ν : Measure X) (s : Set X), MeasurableSet s →
        ν.restrict e.source s = (ν.restrict e.source).map e (e.target ∩ e.symm ⁻¹' s) := by
      intro ν s hs
      rw [map_restrict_source_apply e ν (measurableSet_inter_preimage_of_continuousOn
        e.continuousOn_symm e.open_target.measurableSet hs), Measure.restrict_apply hs]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_preimage]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, e.map_source h2, by rwa [e.left_inv h2]⟩,
        fun ⟨h1, _, h3⟩ ↦ ⟨by rwa [e.left_inv h1] at h3, h1⟩⟩
    obtain ⟨hlo, hup⟩ := h e he
    rw [← hA.2 e he] at hlo hup
    refine ⟨Measure.le_iff.2 fun s hs ↦ ?_, Measure.le_iff.2 fun s hs ↦ ?_⟩
    · rw [smul_apply, key A s hs, key μ s hs]
      exact hlo _
    · rw [smul_apply, key A s hs, key μ s hs]
      exact hup _
  -- finitely many charts cover the surface
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun p : X ↦ (chartAt ℂ p).source)
    (fun p ↦ (chartAt ℂ p).open_source) fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source ℂ x⟩
  obtain ⟨x, hx⟩ := S.isConnected_carrier.nonempty
  obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (ht (subset_closure hx))
  obtain ⟨g, hg⟩ := t.countable_toSet.exists_eq_range ⟨p, hp⟩
  set U : ℕ → Set X := fun n ↦ (chartAt ℂ (g n)).source
  have hcov : S.carrier ⊆ ⋃ n, U n := fun y hy ↦ by
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    rw [← Finset.mem_coe, hg] at hq
    obtain ⟨n, rfl⟩ := hq
    exact mem_iUnion.2 ⟨n, hyq⟩
  have hUm : ∀ n, MeasurableSet (U n) := fun n ↦ (chartAt ℂ (g n)).open_source.measurableSet
  have hnull : ∀ ν : Measure X, ν.restrict S.carrier (⋃ n, U n)ᶜ = 0 := fun ν ↦ by
    have h0 : (⋃ n, U n)ᶜ ∩ S.carrier = ∅ :=
      (disjoint_compl_left_iff_subset.2 hcov).inter_eq
    rw [Measure.restrict_apply (MeasurableSet.iUnion hUm).compl, h0, measure_empty]
  have hcomm : ∀ (ν : Measure X) (n : ℕ),
      (ν.restrict S.carrier).restrict (U n) = (ν.restrict (U n)).restrict S.carrier := fun ν n ↦ by
    rw [Measure.restrict_restrict (hUm n),
      Measure.restrict_restrict S.isOpen_carrier.measurableSet, inter_comm]
  refine ⟨measure_le_of_restrict_le hUm ?_ fun n ↦ ?_,
    measure_le_of_restrict_le hUm (hnull μ) fun n ↦ ?_⟩
  · rw [smul_apply, hnull, smul_zero]
  · rw [Measure.restrict_smul, hcomm, hcomm, ← Measure.restrict_smul]
    exact Measure.restrict_mono subset_rfl (hchart _ (chart_mem_atlas ℂ _)).1
  · rw [Measure.restrict_smul, hcomm, hcomm, ← Measure.restrict_smul]
    exact Measure.restrict_mono subset_rfl (hchart _ (chart_mem_atlas ℂ _)).2

omit [PreconnectedSpace X] in
/-- In the collars `μ` is comparable with the area of the
disc. -/
theorem exists_push_laplacian_comparison {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ i, c • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ μ ∧
      S.push i s₀ μ ≤ C • areaDisc.restrict {ζ | s₀ < ‖ζ‖} := by
  obtain ⟨A, hA⟩ := S.exists_isHypArea hS
  obtain ⟨c, C, hc, hlo, hup⟩ := restrict_carrier_bounds S hS hb hA
  obtain ⟨B, hB, h⟩ := exists_push_area_comparison S hS hH hA h₀ h₁
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨c * B⁻¹, C * B, mul_pos hc (inv_pos.2 hB0), fun i ↦ ?_⟩
  have hF := (isOpen_funnel S i s₀).measurableSet
  have haem : ∀ ν : Measure X, AEMeasurable (S.collar i) (ν.restrict (S.funnel i s₀)) :=
    fun ν ↦ ((S.collar i).continuousOn.mono
      fun x (hx : x ∈ S.funnel i s₀) ↦ hx.1).aemeasurable hF
  have hres : ∀ ν : Measure X,
      (ν.restrict S.carrier).restrict (S.funnel i s₀) = ν.restrict (S.funnel i s₀) := fun ν ↦ by
    rw [Measure.restrict_restrict hF, inter_eq_left.2 (funnel_subset_carrier S i s₀)]
  have h1 : c • A.restrict (S.funnel i s₀) ≤ μ.restrict (S.funnel i s₀) := by
    have := Measure.restrict_mono (subset_refl (S.funnel i s₀)) hlo
    rwa [Measure.restrict_smul, hres, hres] at this
  have h2 : μ.restrict (S.funnel i s₀) ≤ C • A.restrict (S.funnel i s₀) := by
    have := Measure.restrict_mono (subset_refl (S.funnel i s₀)) hup
    rwa [Measure.restrict_smul, hres, hres] at this
  have h3 : c • S.push i s₀ A ≤ S.push i s₀ μ := by
    unfold FiniteSurface.push
    rw [← Measure.map_smul _ (haem A)]
    exact map_le_map_of_le h1 (haem μ)
  have h4 : S.push i s₀ μ ≤ C • S.push i s₀ A := by
    unfold FiniteSurface.push
    rw [← Measure.map_smul _ (haem A)]
    exact map_le_map_of_le h2 ((haem A).smul_measure (C : ℝ≥0∞))
  constructor
  · rw [mul_smul]
    exact (Measure.le_iff'.2 fun s ↦ by
      simp only [smul_apply]
      exact smul_le_smul_of_nonneg_left ((h i).1 s) zero_le).trans h3
  · rw [mul_smul]
    exact h4.trans <| Measure.le_iff'.2 fun s ↦ by
      simp only [smul_apply]
      exact smul_le_smul_of_nonneg_left ((h i).2 s) zero_le

omit [PreconnectedSpace X] in
/-- Near the boundary the ratio of the areas of the surface and of the disc tends to `1`. -/
theorem exists_push_area_ratio {A : Measure X} (hA : IsHypArea S.carrier A) {η : ℝ≥0} (hη : 0 < η) :
    ∃ s < (1 : ℝ), ∀ i,
    (1 + η)⁻¹ • areaDisc.restrict {ζ | s < ‖ζ‖} ≤ S.push i s A ∧
      S.push i s A ≤ (1 + η) • areaDisc.restrict {ζ | s < ‖ζ‖} := by
  choose s hs h using fun i ↦ S.area_collar_ratio hS hH hA i hη
  have hne : (Finset.univ : Finset (Fin S.numEnds)).Nonempty :=
    ⟨⟨0, S.numEnds_pos⟩, Finset.mem_univ _⟩
  have h1 : Finset.univ.sup' hne s < 1 := (Finset.sup'_lt_iff hne).2 fun i _ ↦ (hs i).2
  exact ⟨_, h1, fun i ↦ h i _ ⟨Finset.le_sup' s (Finset.mem_univ i), h1⟩⟩

omit [PreconnectedSpace X] in
/-- The areas of the discs of a fixed radius are bounded above and below. -/
theorem exists_area_hypDisc_bounds {A : Measure X} (hA : IsHypArea S.carrier A) {a : ℝ}
    (ha : 0 < a) :
    ∃ B ≥ (1 : ℝ≥0),
    ∀ z ∈ S.carrier, (B : ℝ≥0∞)⁻¹ ≤ A (hypDisc S.carrier z a) ∧ A (hypDisc S.carrier z a) ≤ B := by
  obtain ⟨-, ⟨C, hC⟩, c, hc, hc'⟩ := S.area_hypDisc hS hH hA ha
  refine ⟨max 1 (max C c⁻¹), le_max_left _ _, fun z hz ↦ ⟨le_trans ?_ (hc' z hz),
    (hC z hz).trans (by exact_mod_cast le_max_of_le_right (le_max_left _ _))⟩⟩
  have hle : c⁻¹ ≤ max 1 (max C c⁻¹) := le_max_of_le_right (le_max_right _ _)
  have h := ENNReal.inv_le_inv.2 (ENNReal.coe_le_coe.2 hle)
  rwa [ENNReal.coe_inv hc.ne', inv_inv] at h

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- The Green function is nonnegative, vanishes outside the set and increases with it. -/
theorem green_nonneg_mono {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V) :
    (∀ w ≠ z, 0 ≤ green V z w) ∧ (∀ w ∉ V, green V z w = 0) ∧
      ∀ V', IsOpen V' → V ⊆ V' → V' ⊆ S.carrier → ∀ w ≠ z, green V z w ≤ green V' z w := by
  have hfun : ∀ W ⊆ S.carrier, HasFunction W := fun W hW ↦
    hasFunction_mono hH (hW.trans subset_closure)
  have huniv : ∀ W ⊆ S.carrier, W ≠ univ := fun W hW h ↦
    carrier_ne_univ S (univ_subset_iff.1 (h ▸ hW))
  refine ⟨fun w _ ↦ ?_, fun w hw ↦ green_eq_zero hw, fun V' hV' h hV'S w _ ↦ ?_⟩
  · have := huniv V hVS
    have := hfun V hVS
    apply green_nonneg hV <;> assumption
  · have := huniv V' hV'S
    have := hfun V' hV'S
    apply green_mono hV hV' <;> assumption

omit [MeasurableSpace X] [BorelSpace X] in
/-- The Green function of the surface is bounded away from the pole. -/
theorem exists_green_le_of_le_dS {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ w ∈ S.carrier, ε ≤ dS S z w →
    green S.carrier z w ≤ C := by
  obtain ⟨C, hC⟩ := S.exists_green_le hS hH hε
  refine ⟨C, fun z hz w _ h ↦ hC _ subset_rfl S.isOpen_carrier z hz w ?_⟩
  exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_toReal_le

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- In a collar the Green function is harmonic off the pole and satisfies the sub-mean
value inequality on every disc which avoids the pole. -/
theorem green_harmonic_submean {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X}
    (hz : z ∈ V) (i : Fin S.numEnds) :
    InnerProductSpace.HarmonicOnNhd (green V z ∘ (S.collar i).symm)
      ((S.collar i).target ∩ (S.collar i).symm ⁻¹' (V \ {z})) ∧
    ∀ a ρ, 0 < ρ → closedBall a ρ ⊆ {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1} →
      (∀ ζ ∈ closedBall a ρ, (S.collar i).symm ζ ≠ z) →
      green V z ((S.collar i).symm a) ≤ Real.circleAverage (green V z ∘ (S.collar i).symm) a ρ := by
  have : V ≠ univ := fun h ↦ carrier_ne_univ S (univ_subset_iff.1 (h ▸ hVS))
  have : HasFunction V := hasFunction_mono hH (hVS.trans subset_closure)
  have : HasFunction (closure V) := hasFunction_mono hH (closure_mono hVS)
  refine ⟨?_, fun a ρ hρ hsub hne ↦ ?_⟩
  · have h : IsHarmonicOn (green V z) (V \ {z}) := by
      apply isHarmonicOn_green hV <;> assumption
    exact h _ (S.collar_mem i)
  · have he : S.collar i ∈ charts X := S.collar_mem i
    have hb : closedBall a ρ ⊆ (S.collar i).target := fun ζ hζ ↦ by
      rw [S.collar_target i]
      have hi := S.inner_mem i
      exact ⟨(hsub hζ).1, (hsub hζ).2.trans ((one_lt_inv₀ hi.1).2 hi.2)⟩
    have hz' : z ∉ (S.collar i).symm '' closedBall a ρ := fun ⟨ζ, hζ, h⟩ ↦ hne ζ hζ h
    apply green_le_circleAverage hV <;> assumption

omit hS [MeasurableSpace X] [BorelSpace X] in
/-- The weak equation of the Green function in a collar: an inequality for nonnegative
test functions, and an equality for the test functions supported in the set. -/
theorem green_weak_equation {V : Set X} (hV : IsOpen V) (hVS : closure V ⊆ S.carrier) {z : X}
    (hz : z ∈ V) (i : Fin S.numEnds) {E : ℂ → ℝ} (hE : ContDiff ℝ (⊤ : ℕ∞) E)
    (hc : HasCompactSupport E) (hs : tsupport E ⊆ {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1}) :
    ((∀ ζ, 0 ≤ E ζ) → -∫ ζ, green V z ((S.collar i).symm ζ) * Laplacian.laplacian E ζ ≤
      2 * Real.pi * (S.collar i).source.indicator (E ∘ S.collar i) z) ∧
    (tsupport E ⊆ S.collar i '' ((S.collar i).source ∩ V) →
      -∫ ζ, green V z ((S.collar i).symm ζ) * Laplacian.laplacian E ζ =
        2 * Real.pi * (S.collar i).source.indicator (E ∘ S.collar i) z) := by
  classical
  have : V ≠ univ := fun h ↦
    carrier_ne_univ S (univ_subset_iff.1 (h ▸ subset_closure.trans hVS))
  have : HasFunction (closure V) := hasFunction_mono hH (hVS.trans subset_closure)
  have he : S.collar i ∈ charts X := S.collar_mem i
  have htar : tsupport E ⊆ (S.collar i).target := fun ζ hζ ↦ by
    rw [S.collar_target i]
    have hi := S.inner_mem i
    exact ⟨(hs hζ).1, (hs hζ).2.trans ((one_lt_inv₀ hi.1).2 hi.2)⟩
  have hind : (S.collar i).source.indicator (E ∘ S.collar i) z
      = if z ∈ (S.collar i).source then E (S.collar i z) else 0 := by
    rw [indicator_apply, Function.comp_apply]
  rw [hind]
  refine ⟨fun h0 ↦ ?_, fun hsV ↦ ?_⟩
  · apply green_weak hV <;> assumption
  · have hs' : tsupport E ⊆ (S.collar i).target ∩ (S.collar i).symm ⁻¹' V := by
      refine fun ζ hζ ↦ ⟨htar hζ, ?_⟩
      obtain ⟨x, ⟨hx, hxV⟩, rfl⟩ := hsV hζ
      rwa [mem_preimage, (S.collar i).left_inv hx]
    apply green_weak_eq hV <;> assumption

/-- The integrals of the Green function over compact sets and over discs of a fixed radius
are bounded uniformly in the pole. -/
theorem exists_lintegral_green_le {A : Measure X} (hA : IsHypArea S.carrier A) :
    (∀ K ⊆ S.carrier, IsCompact K → ∃ C : ℝ≥0, ∀ z ∈ S.carrier,
      ∫⁻ w in K, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C) ∧
    ∀ a : ℝ, ∃ C : ℝ≥0, ∀ z ∈ S.carrier,
      ∫⁻ w in hypDisc S.carrier z a, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C :=
  S.exists_integral_green_le hS hH hA

omit [MeasurableSpace X] [BorelSpace X] hS in
/-- On a compact set the Green functions of the large discs are bounded below. -/
theorem exists_pos_le_P {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier) : ∃ κ > (0 : ℝ),
    ∃ r₁ : ℝ, ∀ r ≥ r₁,
    ∀ z ∈ K, ∀ w ∈ K, z ≠ w → κ ≤ P S r z w := by
  obtain ⟨r₁, κ, hκ, h⟩ := S.exists_le_green hH hK hKS
  exact ⟨κ, hκ, r₁, fun r hr z hz w hw hzw ↦ h r hr z hz w hw hzw.symm⟩

omit hS hH [MeasurableSpace X] [BorelSpace X] in
/-- The Green function of a disc of the collar is that of the unit disc. -/
theorem green_image_disc_eq_gR (i : Fin S.numEnds) {ζ : ℂ} {R : ℝ} (hζ : ζ ∈ 𝔻) (hR : 0 < R)
    (hsub : ∀ w ∈ 𝔻, dd ζ w < R → S.inner i < ‖w‖) {w : ℂ} (hw : w ∈ 𝔻) (hwR : dd ζ w < R)
    (hne : w ≠ ζ) :
    green ((S.collar i).symm '' {w ∈ 𝔻 | dd ζ w < R}) ((S.collar i).symm ζ) ((S.collar i).symm w) =
      gR R (dd ζ w) := by
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  set T := Real.tanh (R / 2) with hT
  have hT0 : 0 < T := by
    rw [hT, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
  have hTm : T ∈ Ioc (0 : ℝ) 1 := ⟨hT0, (Real.tanh_lt_one _).le⟩
  have hiff : ∀ v : ℂ, ‖v‖ < 1 →
      (dd ζ v < R ↔ TauCeti.pseudoHyperbolicExpr v ζ < T) := by
    intro v hv
    have h0 := TauCeti.pseudoHyperbolicExpr_nonneg v ζ
    have h1 : TauCeti.pseudoHyperbolicExpr v ζ < 1 :=
      TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hv hζ1
    have hmem : TauCeti.pseudoHyperbolicExpr v ζ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, h1⟩
    rw [dd, TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_def, hT,
      ← Real.artanh_lt_artanh_iff hmem ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩,
      Real.artanh_tanh]
    constructor <;> intro h <;> linarith
  have hset : {w ∈ 𝔻 | dd ζ w < R}
      = {v : ℂ | ‖v‖ < 1 ∧ TauCeti.pseudoHyperbolicExpr v ζ < T} := by
    ext v
    simp only [mem_ofPred_eq, mem_ball_zero_iff]
    exact and_congr_right fun hv ↦ hiff v hv
  have he : S.collar i ∈ charts X := S.collar_mem i
  have htar : {v : ℂ | ‖v‖ < 1 ∧ TauCeti.pseudoHyperbolicExpr v ζ < T} ⊆ (S.collar i).target := by
    intro v hv
    rw [S.collar_target i]
    have hi := S.inner_mem i
    exact ⟨hsub v (mem_ball_zero_iff.2 hv.1) ((hiff v hv.1).2 hv.2),
      hv.1.trans ((one_lt_inv₀ hi.1).2 hi.2)⟩
  have : (S.collar i).symm '' {v : ℂ | ‖v‖ < 1 ∧ TauCeti.pseudoHyperbolicExpr v ζ < T} ≠ univ := by
    intro h
    refine carrier_ne_univ S (univ_subset_iff.1 (h ▸ ?_))
    rintro _ ⟨v, hv, rfl⟩
    have h1 := htar hv
    refine (S.mem_carrier_iff i _ ((S.collar i).map_target h1)).2 ?_
    rw [(S.collar i).right_inv h1]
    exact hv.1
  have hwT := (hiff w hw1).1 hwR
  have hG : green ((S.collar i).symm '' {v | ‖v‖ < 1 ∧ TauCeti.pseudoHyperbolicExpr v ζ < T})
      ((S.collar i).symm ζ) ((S.collar i).symm w)
        = Real.log (T / TauCeti.pseudoHyperbolicExpr w ζ) := by
    apply green_chart_disc he hζ1 hTm htar <;> assumption
  rw [hset, hG]
  have h0 : 0 < TauCeti.pseudoHyperbolicExpr w ζ := by
    refine (TauCeti.pseudoHyperbolicExpr_nonneg w ζ).lt_of_ne fun h ↦ hne ?_
    have h' : TauCeti.hyperbolicDist w ζ = 0 := by
      rw [TauCeti.hyperbolicDist_def, ← h, Real.artanh_zero]
    exact (TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball hw hζ).1 h'
  have h1 : TauCeti.pseudoHyperbolicExpr w ζ < 1 :=
    TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1 hζ1
  have htanh : Real.tanh (dd ζ w / 2) = TauCeti.pseudoHyperbolicExpr w ζ := by
    rw [dd, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), TauCeti.hyperbolicDist_comm,
      TauCeti.hyperbolicDist_def, Real.tanh_artanh ⟨by linarith, h1⟩]
  rw [gR, htanh, ← hT, ← Real.log_div hT0.ne' h0.ne', max_eq_right]
  exact Real.log_nonneg ((one_le_div h0).2 hwT.le)

end Needs

end FRS.Density
