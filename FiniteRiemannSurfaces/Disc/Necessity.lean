/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Disc.Jensen
public import FiniteRiemannSurfaces.Disc.Local
public import FiniteRiemannSurfaces.Norms

/-!
# Interpolation in the disc: the density condition is necessary (blueprint M13, part D)
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology Complex
open scoped Manifold ENNReal NNReal

namespace FRS.Disc

/-- D1, from I1 of M11 (`Norms.lean`). `Λ` is arbitrary. -/
theorem D1 {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (h :
    IsInterpolating 𝔻 φ Λ) :
    ∃ K, IsInterpSup φ Λ K := sorry

theorem D7 (C K : ℝ≥0) : ∃ δ > (0 : ℝ), ∀ c φ μ, IsDW c C φ μ → ∀ Λ ⊆ 𝔻, IsInterpSup φ Λ K →
    Sep δ Λ := sorry

/-- the dictionary of the norms at `p = ∞` -/
theorem eLpNorm_top_dm1 {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {f : ℂ → ℂ} (hf : ContinuousOn f 𝔻) :
    eLpNorm (wt φ f) ∞ dm1 = supNorm 𝔻 φ f := sorry

theorem eLpNorm_top_cnt1 {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (hc : Λ.Countable) (φ : ℂ → ℝ) (v : ℂ → ℂ) :
    eLpNorm (wt φ v) ∞ (cnt1 Λ) = supNorm Λ φ v := sorry

theorem isInterpWith_top_iff {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {Λ : Set ℂ} (hΛ : LocFin Λ) (K :
    ℝ≥0) :
    IsInterpWith ∞ φ Λ K ↔ IsInterpSup φ Λ K := sorry

/-- D2, value at a point; `f` is holomorphic only on `D(l, 1/2)`. For `p = ∞` the factor is `1`. -/
theorem D2_value (C : ℝ≥0) : ∃ C_D : ℝ≥0, ∀ c φ μ, IsDW c C φ μ → ∀ l ∈ 𝔻, ∀ p : ℝ≥0∞, 1 ≤ p →
    ∀ f, DifferentiableOn ℂ f (𝔻 ∩ {z | dd z l < 1 / 2}) →
      ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) * ‖wt φ f l‖ₑ ≤
        C_D * eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator (wt φ f)) p dm1 := sorry

/-- D2, oscillation with a local phase `H` (C7). -/
theorem D2_osc (A : ℝ) : ∃ C_D : ℝ≥0, ∀ φ : ℂ → ℝ, ∀ l ∈ 𝔻, ∀ H : ℂ → ℂ,
    DifferentiableOn ℂ H (𝔻 ∩ {z | dd z l < 1}) → (∀ z ∈ 𝔻, dd z l < 1 → |(H z).re - φ z| ≤ A) →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f, DifferentiableOn ℂ f (𝔻 ∩ {z | dd z l < 1 / 2}) → ∀ η ≤ (1 / 8 : ℝ),
    ∀ l' ∈ 𝔻, dd l' l ≤ η →
      ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) * ‖f l' * exp (-H l') - f l * exp (-H l)‖ₑ ≤
        C_D * ENNReal.ofReal η * eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator (wt φ f)) p dm1 :=
        sorry

/-- D2, sum over a separated set; `f` is holomorphic only near the points of `Λ` (used by M11,
    `HasPP`). -/
theorem D2_sum (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ≥0, ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f, AEStronglyMeasurable f (volume.restrict 𝔻) →
      (∀ l ∈ Λ, DifferentiableOn ℂ f (𝔻 ∩ {z | dd z l < 1 / 2})) →
      eLpNorm (wt φ f) p (cnt1 Λ) ≤ K * eLpNorm ((𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2}).indicator
      (wt φ f)) p dm1 := sorry

theorem D2_plancherel (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ≥0, ∀ c φ μ, IsDW c C φ μ → ∀ Λ,
    Sep δ Λ →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f, MemP p φ f → eLpNorm (wt φ f) p (cnt1 Λ) ≤ K * eLpNorm
    (wt φ f) p dm1 := sorry

theorem D3 (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) : ∃ η₀ > (0 : ℝ), ∃ K' : ℝ≥0, η₀ ≤ δ / 4 ∧
    η₀ ≤ 1 / 8 ∧
    ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ K →
      ∀ Λ₁ ⊆ Λ, ∀ e : ℂ → ℂ, (∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ η₀) →
        InjOn e Λ₁ ∧ IsInterpWith p φ (e '' Λ₁) K' := sorry

theorem D4 (c C : ℝ≥0) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) : ∃ K₂ : ℝ≥0,
    ∀ φ μ, IsDW c C φ μ → ∀ Λ', Sep δ Λ' → ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ' K →
      ∀ z ∈ 𝔻, (∀ l ∈ Λ', 1 / 4 ≤ dd z l) → ∃ f, MemP p φ f ∧ (∀ l ∈ Λ', f l = 0) ∧
        f z = (Real.exp (φ z) * (1 - ‖z‖ ^ 2) ^ (-(p.toReal)⁻¹) : ℝ) ∧ eLpNorm (wt φ f) p dm1 ≤
        K₂ := sorry

theorem D5 {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℂ → ℂ}
    (hf : MemP p φ f) (h0 : f 0 = (Real.exp (φ 0) : ℝ)) {K₂ : ℝ≥0} (hK : 1 ≤ K₂)
    (hn : eLpNorm (wt φ f) p dm1 ≤ K₂) {Z : Set ℂ} (hZ : LocFin Z) (hz : ∀ a ∈ Z, f a = 0) {R : ℝ}
    (hR : 1 ≤ R) : ∑' a : Z, ENNReal.ofReal (gR R (dd 0 a)) ≤ ENNReal.ofReal (Real.log K₂) +
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR (R + 1) (dd 0 w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) := sorry

theorem discSum_le_of_interp (c C : ℝ≥0) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) :
    ∃ η B : ℝ, 0 < η ∧ ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p →
      IsInterpWith p φ Λ K → ∀ z ∈ 𝔻, ∀ R > 1,
        ENNReal.ofReal (1 + η) * discSum R Λ z ≤ discMass R μ z + ENNReal.ofReal B := sorry

end FRS.Disc
