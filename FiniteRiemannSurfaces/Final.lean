/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Main
public import FiniteRiemannSurfaces.Lp
public import FiniteRiemannSurfaces.Solvable

/-!
# The results of the paper

J. Ortega-Cerdà, *Interpolating and sampling sequences in finite Riemann surfaces*, Bull. London
Math. Soc. 40 (2008), 876-886. The numbers are those of the paper. The statements include the
corrections recorded in `NOTEBOOK.md`.

`X` is a compact connected Riemann surface and `S` an open finite Riemann surface inside `X`
(Definition 2). `φ` is a weight on `S` with Laplacian `μ`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology
open scoped Manifold ENNReal NNReal

namespace FRS.Final

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- **Lemma 3**: a linear solution operator of `∂̄u = ω` for the forms with support in a compact
subset of `S`, bounded by the Poincaré length of `ω`. -/
theorem lemma3 (S : FiniteSurface X) {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier) :
    ∃ (m : ℕ) (T : Form01 X → X → ℂ),
      (∀ ω η, ω.IsAdm K → η.IsAdm K → T (ω + η) = T ω + T η) ∧
      (∀ (c : ℂ) ω, ω.IsAdm K → T (c • ω) = c • T ω) ∧
      ∀ ω, ω.IsAdm K → ContinuousOn (T ω) S.carrier ∧ IsWeakSol S.carrier (T ω) ω ∧
        (ω.IsSmoothOn univ → IsSmoothOn S.carrier (T ω) ∧ IsDbarSol S.carrier (T ω) ω) ∧
        ∀ x, ENNReal.ofReal ‖T ω x‖ ≤ 12 * m * ⨆ y ∈ K, ω.length S.carrier y := by
  obtain ⟨p, hp⟩ := S.exists_notMem_closure
  exact exists_dbar_operator S.isOpen_carrier (fun h ↦ hp (h ▸ mem_univ p)) hK hKS

/-- **Lemma 3**, first sentence: for every smooth `(0,1)`-form `ω` on `S` there is a smooth
solution of `∂̄u = ω` on `S`. -/
theorem lemma3_solvable (S : FiniteSurface X) {ω : Form01 X} (hω : ω.IsSmoothOn S.carrier) :
    ∃ u : X → ℂ, IsSmoothOn S.carrier u ∧ IsDbarSol S.carrier u ω :=
  exists_isDbarSol_of_isSmoothOn S hω

/-- **Lemma 3**, first sentence, for rough data: if the coefficients of `ω` are measurable and
locally bounded on `S`, then `∂̄u = ω` has a continuous solution on `S` in the sense of
distributions. -/
theorem lemma3_solvable_weak (S : FiniteSurface X) {ω : Form01 X}
    (hω : ω.IsLocBddOn S.carrier) :
    ∃ u : X → ℂ, ContinuousOn u S.carrier ∧ IsWeakSol S.carrier u ω :=
  exists_isWeakSol_of_isLocBddOn S hω

/-- **Lemma 3**, first sentence, sharp form: the equation `∂̄u = ω` has a solution on `S` in the
sense of distributions if and only if it makes sense, that is, if the coefficients of `ω` are
locally integrable on `S`. (The local integrability is a part of the definition of a solution; the
content is that it is sufficient.) -/
theorem lemma3_solvable_iff (S : FiniteSurface X) (ω : Form01 X) :
    (∃ u, IsWeakSol S.carrier u ω) ↔ ∀ e ∈ charts X,
      LocallyIntegrableOn (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S.carrier) :=
  exists_isWeakSol_iff S ω

/-- **Proposition 4**: for every `z` there is a holomorphic function `h` on `S` with one simple
zero, at `z`, and `|log |h| + g(z, ·)| ≤ C`, where `C` does not depend on `z`. -/
theorem proposition4 (S : FiniteSurface X) :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∃ h : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h S.carrier ∧ h z = 0 ∧
      deriv (h ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧
      ∀ w ∈ S.carrier, w ≠ z → h w ≠ 0 ∧ |Real.log ‖h w‖ + green S.carrier z w| ≤ C :=
  S.exists_blaschke

variable [MeasurableSpace X] [BorelSpace X] {S : FiniteSurface X} {φ : X → ℝ} {μ : Measure X}

/-- **Lemma 5**: a holomorphic function comparable to `e^φ` away from its zeros, which are uniformly
separated and outside a given compact set. -/
theorem lemma5 (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ)
    {K : Set X} (hKS : K ⊆ S.carrier) (hK : IsCompact K) :
    ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier ∧
      (∃ C : ℝ, ∀ x ∈ S.carrier, ‖f x‖ ≤ C * Real.exp (φ x)) ∧
      (∀ ε > 0, ∃ c > 0, ∀ x ∈ S.carrier,
        (∀ w ∈ S.carrier, f w = 0 → ENNReal.ofReal ε ≤ hypEDist S.carrier x w) →
          c * Real.exp (φ x) ≤ ‖f x‖) ∧
      IsUniformlySeparated S.carrier {w ∈ S.carrier | f w = 0} ∧ ∀ x ∈ K, f x ≠ 0 :=
  FRS.lemma5 (isGoodPair_of_compact hw hb) K hKS hK

/-- **Theorem 6**: the weighted uniform estimate for `∂̄`, for smooth forms. -/
theorem theorem6 (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : Form01 X, η.IsSmoothOn S.carrier → ∀ B : ℝ, 0 ≤ B →
      (∀ x ∈ S.carrier, η.length S.carrier x ≤ ENNReal.ofReal (B * Real.exp (φ x))) →
      ∃ u : X → ℂ, IsSmoothOn S.carrier u ∧ IsDbarSol S.carrier u η ∧
        ∀ x ∈ S.carrier, ‖u x‖ ≤ C * B * Real.exp (φ x) :=
  FRS.theorem6 (isGoodPair_of_compact hw hb)

/-- **Proposition 7**: interpolation on `S` is interpolation in every funnel. -/
theorem proposition7 (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) :
    IsInterpolating S.carrier φ Λ ↔
      ∀ i, IsInterpolating (S.funnel i (t i)) φ (Λ ∩ S.funnel i (t i)) :=
  FRS.proposition7 (isGoodPair_of_compact hw hb) hΛ hs t ht

/-- **Definition 8**: associated weights exist at every end. -/
theorem exists_associatedWeight (hw : IsWeight S.carrier φ μ)
    (hb : HasBoundedLaplacian S.carrier μ) (i : Fin S.numEnds) :
    ∃ φ' μ', IsAssociatedWeight S i φ μ φ' μ' :=
  exists_isAssociatedWeight S (isGoodPair_of_compact hw hb).hasFunction hw hb i

section AssociatedWeights

variable (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X}
  (hΛ : Λ ⊆ S.carrier) (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1)
  (φ' : Fin S.numEnds → ℂ → ℝ) (μ' : Fin S.numEnds → Measure ℂ)
  (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i))

include hw hb hΛ ht h'

/-- **Theorem 9**: sampling on `S` is sampling in the discs `D_i`, for the associated weights. -/
theorem theorem9 (hs : IsUniformlySeparated S.carrier Λ) :
    IsSampling S.carrier φ Λ ↔
      ∀ i, IsSampling (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) :=
  FRS.theorem9 (isGoodPair_of_compact hw hb) hΛ hs t ht φ' μ' h'

omit [BorelSpace X] in
/-- **Lemma 10**, corrected: `Λ` is a uniqueness set for `S` if and only if at least one of its
parts in the funnels is a uniqueness set for the disc `D_i`. -/
theorem lemma10 (hf : ∀ K ⊆ S.carrier, IsCompact K → (Λ ∩ K).Finite) :
    IsUniquenessSet S.carrier φ Λ ↔
      ∃ i, IsUniquenessSet (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) :=
  FRS.lemma10 (isGoodPair_of_compact hw hb) hΛ hf t ht φ' μ' h'

omit hΛ in
/-- **Lemma 14**: the weak limits of `Λ` on `S` are those of its parts in the discs `D_i`. The
separation of `Λ` is not needed. -/
theorem lemma14 (φ₀ : ℂ → ℝ) (Λ₀ : Set ℂ) :
    IsWeakLimit S.carrier μ Λ φ₀ Λ₀ ↔
      ∃ i, IsWeakLimit (ball 0 1) (μ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) φ₀ Λ₀ :=
  FRS.lemma14 (isGoodPair_of_compact hw hb) t ht φ' μ' h' φ₀ Λ₀

end AssociatedWeights

/-- **Theorem 13**: a separated `Λ` is sampling if and only if `Λ` and all its weak limits are
uniqueness sets. -/
theorem theorem13 (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ) :
    IsSampling S.carrier φ Λ ↔ IsUniquenessSet S.carrier φ Λ ∧
      ∀ φ' Λ', IsWeakLimit S.carrier μ Λ φ' Λ' → IsUniquenessSet (ball 0 1) φ' Λ' :=
  FRS.theorem13 (isGoodPair_of_compact hw hb) hΛ hs

/-- **Theorem 1 (A)**, with the factor `1 / π` in the density: `Λ` is interpolating if and only if
it is uniformly separated and its upper density is smaller than one. -/
theorem theorem1A (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) :
    IsInterpolating S.carrier φ Λ ↔
      IsUniformlySeparated S.carrier Λ ∧ upperDensity S.carrier μ Λ < 1 :=
  FRS.theorem1A X S hΛ hw hb

/-- **Theorem 1 (B)**, with the factor `1 / π` in the density: `E` is sampling if and only if it
contains a uniformly separated `Λ` with lower density greater than one. -/
theorem theorem1B (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ)
    {E : Set X} (hE : E ⊆ S.carrier) :
    IsSampling S.carrier φ E ↔
      ∃ Λ ⊆ E, IsUniformlySeparated S.carrier Λ ∧ 1 < lowerDensity S.carrier μ Λ :=
  FRS.theorem1B X S hE hw hb

omit [T2Space X] [ConnectedSpace X] in
/-- The hyperbolic area of `S` exists; it is used in Theorems 16 and 17. -/
theorem exists_hypArea (S : FiniteSurface X) : ∃ A : Measure X, IsHypArea S.carrier A :=
  S.exists_isHypArea isClosed_closure.isCompact

section Lp

variable {A ν : Measure X} (hA : IsHypArea S.carrier A) (hw : IsWeight S.carrier φ (A + ν))
  {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν) (h₂ : ν ≤ M • A) {p : ℝ} (hp : 1 ≤ p)

include hA hw hε h₁ h₂ hp

/-- **Theorem 16**: interpolation in `A^p_φ(S)`, `1 ≤ p < ∞`, for a weight with Laplacian `A + ν`,
`ε A ≤ ν ≤ M A`, where `A` is the hyperbolic area. The density is that of `ν`. -/
theorem theorem16 {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ) :
    IsInterpolatingLp S.carrier A φ p Λ ↔ upperDensity S.carrier ν Λ < ENNReal.ofReal (1 / p) :=
  FRS.theorem16 S hA hw hε h₁ h₂ hp hΛ hs

/-- **Theorem 17**: the weighted `L^p` estimate for `∂̄`, `1 ≤ p < ∞`, for smooth forms. -/
theorem theorem17 : ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn S.carrier →
    ∫⁻ x in S.carrier, η.length S.carrier x ^ p * ENNReal.ofReal (Real.exp (-φ x)) ∂A < ∞ →
    ∃ u : X → ℂ, IsSmoothOn S.carrier u ∧ IsDbarSol S.carrier u η ∧
      ∫⁻ x in S.carrier, ENNReal.ofReal (‖u x‖ ^ p * Real.exp (-φ x)) ∂A ≤
        C * ∫⁻ x in S.carrier,
          η.length S.carrier x ^ p * ENNReal.ofReal (Real.exp (-φ x)) ∂A :=
  FRS.theorem17 S hA hw hε h₁ h₂ hp

end Lp

end FRS.Final
