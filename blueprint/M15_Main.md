# M15 Main: Theorem 1

Status words as in M13.

## Purpose
Theorem 1 (A) and (B), with the corrected factor `1/π` (N-01), for the definitions of `Defs.lean`. The route is that of the paper:
- (A): Prop. 7 (M11) → density theorem in the discs `D_i` (M13) → comparison of the densities (M14);
- (B): Theorem 9 (M12) → M13 → M14.

**Theorem 1 as corrected is true**: this is a proof of it, given the modules named here. The four things the paper leaves out and that are supplied here: an interpolating sequence is separated; a sampling set contains a separated sampling sequence; a uniform Lipschitz estimate on `S`; and the sup and inf over all of `S` (M14).

## Imports
M01, M04, M08, M11, M12, M13, M14. `Mathlib.Analysis.Normed.Operator.Banach`, `Mathlib.Topology.ContinuousMap.Bounded.Basic`.

## Interface
```lean
theorem theorem1A (X) [..instances of Defs..] : Theorem1A X
theorem theorem1B (X) [..] : Theorem1B X
theorem IsInterpolating.isUniformlySeparated (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ)
  (hΛ : Λ ⊆ S.carrier) (h : IsInterpolating S.carrier φ Λ) : IsUniformlySeparated S.carrier Λ
theorem IsSampling.exists_separated (hw) (hb) (hE : E ⊆ S.carrier) (h : IsSampling S.carrier φ E) :
  ∃ Λ ⊆ E, IsUniformlySeparated S.carrier Λ ∧ IsSampling S.carrier φ Λ
theorem lipschitz_weighted (hw) (hb) : ∃ C ≥ (0:ℝ), ∀ f, MemA S.carrier φ f → ∀ p ∈ S.carrier, ∀ q ∈ S.carrier,
  |‖f p‖ * Real.exp (-φ p) - ‖f q‖ * Real.exp (-φ q)| ≤ C * (hypEDist S.carrier p q).toReal * (supNorm S.carrier φ f).toReal
```

## Needs
- **N1 (M08)** `exists_isAssociatedWeight`, `IsAssociatedWeight` (`abs_sub_le` for `t = s₀`, `measure_eq` for `s₁`). In the notation of this file, Definition 8: `s₀, s₁ < 1` and, for each end `i`, `φᵢ : ℂ → ℝ`, `μᵢ : Measure ℂ` with `IsWeight (ball 0 1) φᵢ μᵢ`, `HasBoundedLaplacian (ball 0 1) μᵢ`, `|φᵢ - φ∘ψ_i⁻¹| ≤ C` on `{s₀ < |ζ| < 1}`, `μᵢ = S.push i s₀ μ` on `{s₁ < |ζ| < 1}`.
- **N2 (M11)** Prop. 7 for the discs: for `Λ` uniformly separated, `IsInterpolating S.carrier φ Λ ↔ ∀ i, IsInterpolating (ball 0 1) (φᵢ i) (S.pts i s₀ Λ)`.
 The paper states it with `A_φ(A_i)`; from `A_φ(A_i)` to `A_{φ_i}(D_i)` the same gluing works with `S = D_i`. If M11 keeps `A_φ(A_i)`, this step has to be added there. M16 has a shorter proof (P7p), valid for all `p`.
- **N3 (M12)** Theorem 9: for `Λ` uniformly separated, `IsSampling S.carrier φ Λ ↔ ∀ i, IsSampling (ball 0 1) (φᵢ i) (S.pts i s₀ Λ)`.
- **N4 (M04) (uniform coordinate discs)** `∃ r₁ ∈ (0,1], ∃ B ≥ 1, ∀ p ∈ S, ∃ h : ℂ → X`, holomorphic and injective on `ball 0 1`, with values in `S`, `h 0 = p`, and for every `q ∈ S` with `d(p,q) < r₁` there is `b`, `h b = q`, `‖b‖ ≤ 1/2`, `‖b‖ ≤ B·d(p,q)`.
 (Near an end: a disc `{d_D(ψ_i p,·) < 1}` rescaled; in the core: finitely many coordinate discs, with `d` and the coordinate distance comparable on compact sets.)
- **N5 (M13)** the interface; **(M14)** `upperDensity_lt_one_iff_disc`, `one_lt_lowerDensity_iff_disc`.

## Lemmas and proofs

**L1 [P] (separation).** For `Λ ⊆ S`: `IsUniformlySeparated S Λ ↔ ∃ δ > 0, ∀ a b ∈ Λ, a ≠ b → ofReal δ ≤ hypEDist S a b`.
*Proof.* `→`: `b ∈ D(b,ε)` (`d(b,b) = 0`), so `b ∉ D(a,ε)`: `δ = ε`. `←`: `ε = δ/2`, triangle inequality and symmetry. ∎ (20 lines)

**L2 [P] `lipschitz_weighted`.**
*Proof.* Let `HasBoundedLaplacian` hold with constants `c ≤ C`, `N = ‖f‖`.
1. Let `p ∈ S`, `h` of N4. `φ∘h` is a weight on `𝔻` with measure `h^*μ` (pull-back by a biholomorphic map onto its image, M13-N2 in the charts). For `ζ ∈ 𝔻`, `hypDensity S` at `h(ζ)` times `|h'(ζ)|` is `≤ 2/(1-|ζ|²)`: test the infimum in the definition with `h∘φ_ζ`. So `h^*μ ≤ C•areaD`.
2. M13 E1 uses only the upper bound of the Laplacian. Applied to `f∘h` and `φ∘h`, norm `≤ N`: with `u = |f|e^{-φ}`, `|u(p) - u(h b)| ≤ C_L dd 0 b N ≤ 3C_L‖b‖N` for `‖b‖ ≤ 1/2`. So `|u(p) - u(q)| ≤ 3C_LB d(p,q) N` if `d(p,q) < r₁`.
3. If `d(p,q) ≥ r₁`: `|u(p) - u(q)| ≤ N ≤ r₁⁻¹d(p,q)N`. ∎ (120 lines)
*Note:* only injective discs are used. With an arbitrary holomorphic disc the pull-back of a weight has critical points, and would need one more lemma.

**L3 [P] (constant of interpolation).** `IsInterpolating S φ Λ → ∃ K ≥ 1, ∀ v, supNorm Λ φ v < ∞ → ∃ f, MemA S φ f ∧ (∀ l ∈ Λ, f l = v l) ∧ supNorm S φ f ≤ K * supNorm Λ φ v`.
*Proof.* `Y` = bounded functions on `Λ` with the discrete topology, `F = {g ∈ (S →ᵇ ℂ) | g·e^{φ} is holomorphic on S}`: a closed subspace (uniform limits, in charts `TendstoLocallyUniformlyOn.differentiableOn`), hence a Banach space; `f ↔ g = fe^{-φ}` is an isometry of `A_φ(S)` with `F`. The restriction `F → Y` is linear, continuous, and surjective by hypothesis: `ContinuousLinearMap.exists_preimage_norm_le`. ∎ (150 lines)
The same lemma with `S = ball 0 1` gives M13 D1 for `p = ∞`.

**L4 [P] `IsInterpolating.isUniformlySeparated`.** *Proof.* `a ≠ b` in `Λ`, `v = e^{φ(a)}` at `a`, 0 elsewhere. `f` of L3, `‖f‖ ≤ K`. L2: `1 = u(a) - u(b) ≤ C K d(a,b)`. So `δ = 1/(max(C,1)K)`; L1. ∎ (30 lines)

**L5 [P] `IsSampling.exists_separated`.** *Proof.* `‖f‖ ≤ K‖f‖_E`, `K ≥ 1`; `δ = 1/(2K max(C,1))`, `C` of L2. Let `Λ ⊆ E` be maximal `δ`-separated for `(hypEDist S · ·).toReal` (`AnalysisToolkit.exists_subset_separated_cover`). For `x ∈ E` some `l ∈ Λ` has `d(x,l) < δ`, so `u(x) ≤ ‖f‖_Λ + Cδ‖f‖`. Hence `‖f‖ ≤ K‖f‖_Λ + ½‖f‖`, and `‖f‖ < ∞`: `‖f‖ ≤ 2K‖f‖_Λ`. L1. ∎ (60 lines)

**Theorem 1 (A) [P].**
`X` compact, so `closure S.carrier` is compact. Take N1; `Λ_i = S.pts i s₀ Λ`.
- `Λ` interpolating ⟹ separated (L4) ⟹ each `Λ_i` interpolating in `D_i` (N2) ⟹ each `D⁺(Λ_i, μᵢ) < 1` (`disc_interpolating_iff`) ⟹ `D⁺_φ(Λ) < 1` (M14).
- `Λ` separated, `D⁺_φ(Λ) < 1` ⟹ each `D⁺(Λ_i,μᵢ) < 1` (M14); `Λ_i` is separated in `𝔻` (M14 A5) ⟹ `Λ_i` interpolating (M13) ⟹ `Λ` interpolating (N2). ∎ (40 lines)

**Theorem 1 (B) [P].**
- `E` sampling ⟹ `Λ ⊆ E` separated and sampling (L5) ⟹ each `Λ_i` sampling in `D_i` (N3) ⟹ by `disc_sampling_iff` some separated `Λ_i' ⊆ Λ_i` has `D⁻(Λ_i',μᵢ) > 1`, so `D⁻(Λ_i,μᵢ) > 1` (the density is monotone in the set: `lowerDensity_mono`) ⟹ `D⁻_φ(Λ) > 1` (M14).
- `Λ ⊆ E` separated, `D⁻_φ(Λ) > 1` ⟹ each `D⁻(Λ_i,μᵢ) > 1` ⟹ each `Λ_i` sampling ⟹ `Λ` sampling (N3) ⟹ `E` sampling, as `‖f‖_Λ ≤ ‖f‖_E`. ∎ (40 lines)

## A way out if Theorem 9 is late (it depends on the repair of Lemma 10)
Both halves of N3 can be replaced by local arguments with the tools of M13 and M14. This would leave Theorem 1 independent of Lemmas 10, 14 and Theorem 13. It departs from the argument of the paper, so use it only in case of need.
- **V1 [P] `Λ` separated and sampling on `S` ⟹ `LCm` at every end.** M13 E5-E7, with the disc `{d_D(ζ,·) < R}` inside an end, `|ζ|` near 1 (depending on `R`), and Theorem 6 on `S` in place of the `∂̄` estimate in `𝔻`; L2 for the stability; points outside that disc are not moved. The constants do not depend on `ζ` or `R`. Result: `(1-η/9)N_R(ζ) ≥ F_R(ζ) - B'`, so `LCm R ε s_R` for all `R ≥ R₁`. Then M14.
- **V2 [P, except G7] `LCm` at every end for all `R ≥ R₁` ⟹ `Λ` sampling.** If not, take `f_n`, `‖f_n‖ = 1`, `‖f_n‖_Λ ≤ 1/n`, `u_n(z_n) ≥ 1/2`. If a subsequence of `z_n` goes to an end, M13 E4 in `{d_D(z_n,·) < R+1}` is a contradiction for `n` large (one `R` is enough). If not, `z_n → z*` and, by normal families, `f_n → f ≠ 0`, `f ∈ A_φ(S)`, `f = 0` on `Λ`. Take `z₀ ∉ Λ` with `f(z₀) ≠ 0`, `P = green (D_S(z₀,r)) z₀`. Then
 **G7** `Σ_{λ∈Λ}P(λ) - ∫P dν ≤ log‖f‖ - log(|f(z₀)|e^{-φ(z₀)})`,
 and with M14 C4: `ε∫P dν ≤ C + ηr`; false for `r` large (M14 B1).
 *G7 [P/std]:* `w = log‖f‖ + φ - log|f| ≥ 0`, `-Δw = 2πΣ(zeros) - μ`; test `w` against the Perron subfunctions `v`: `∫v(-Δw) ≤ 2πw(z₀)`. It is M14 G3 for a function `w` that is not smooth and lives on all of `S`, so it needs a partition of unity and a regularization. About 200 lines in M05.
Size of V1 + V2: about 500 lines, if E4 and E5 are stated in M13 in local form.

## Attacks
- *An empty `Λ_i`:* (A) no condition; (B) `D⁻(∅) = 0`, no sampling. Both sides agree.
- *Finite `Λ`:* N2 contains the interpolation of finitely many points on `S`.
- *`Λ` meets `core(s₀)` in finitely many points,* invisible in the `Λ_i`; M14 shows that they do not change `D^±`.
- *`supNorm` over `Λ = ∅` is 0:* L3 with `Y = 0`. Fine.
- *Universe:* `X : Type`, as in `Defs.lean`.

## Size and risks
About 480 lines, plus 30 for the final statements. Risk: N3 (repair of Lemma 10), with the way out above. No other risk of its own.

## Lean statements of the lemmas
All elaborate (`scratch/bpC_M14b.lean`, section `M15`, every proof is `sorry`); `S`, `hS : IsCompact (closure S.carrier)`, `φ`, `μ` are variables; `dS` is that of M14. V1, V2 and G7 (the way out) are not stated in Lean.
```lean
theorem uniformlySeparated_iff {Λ : Set X} (hΛ : Λ ⊆ S.carrier) : IsUniformlySeparated S.carrier Λ ↔
    ∃ δ > (0 : ℝ), ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → ENNReal.ofReal δ ≤ hypEDist S.carrier a b := sorry
/-- need N4 of M15 (from M04) -/
theorem uniform_discs : ∃ r₁ > (0 : ℝ), ∃ B ≥ (1 : ℝ), ∀ p ∈ S.carrier, ∃ h : ℂ → X, IsDisc S.carrier h ∧
    InjOn h 𝔻 ∧ h 0 = p ∧ ∀ q ∈ S.carrier, dS S p q < r₁ → ∃ b, h b = q ∧ ‖b‖ ≤ 1 / 2 ∧ ‖b‖ ≤ B * dS S p q := sorry
theorem lipschitz_weighted (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ) :
    ∃ C ≥ (0 : ℝ), ∀ f, MemA S.carrier φ f → ∀ p ∈ S.carrier, ∀ q ∈ S.carrier,
      |‖f p‖ * Real.exp (-φ p) - ‖f q‖ * Real.exp (-φ q)| ≤
        C * dS S p q * (supNorm S.carrier φ f).toReal := sorry
theorem interp_constant (hw : IsWeight S.carrier φ μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (h : IsInterpolating S.carrier φ Λ) : ∃ K : ℝ≥0, ∀ v : X → ℂ, supNorm Λ φ v < ∞ →
      ∃ f, MemA S.carrier φ f ∧ (∀ l ∈ Λ, f l = v l) ∧ supNorm S.carrier φ f ≤ K * supNorm Λ φ v := sorry
theorem IsInterpolating.isUniformlySeparated (hw : IsWeight S.carrier φ μ)
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (h : IsInterpolating S.carrier φ Λ) : IsUniformlySeparated S.carrier Λ := sorry
theorem IsSampling.exists_separated (hw : IsWeight S.carrier φ μ) (hb : HasBoundedLaplacian S.carrier μ)
    {E : Set X} (hE : E ⊆ S.carrier) (h : IsSampling S.carrier φ E) :
    ∃ Λ ⊆ E, IsUniformlySeparated S.carrier Λ ∧ IsSampling S.carrier φ Λ := sorry
theorem theorem1A [CompactSpace X] [ConnectedSpace X] : Theorem1A X := sorry
theorem theorem1B [CompactSpace X] [ConnectedSpace X] : Theorem1B X := sorry
```
