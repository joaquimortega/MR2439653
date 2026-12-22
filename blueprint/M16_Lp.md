# M16 Lp: Theorems 16 and 17

Status words as in M13. (sk) = typechecks in `scratch/bpC_M14b.lean`.
Revised after `reviews/rv3_densities.md` (F1, F2, F5, F6). This module only assembles: Theorem 17 comes from `theorem6N` (M10), Prop. 7 for `L^p` from `interpN_iff_disc` (M11), and their `L^p` instances are in `LpNorm.lean` (M10 D6, M11).

## Is Theorem 16 true?
**Yes, with the corrected normalization of the density (N-01), for `1 ≤ p < ∞`, `p = 1` included, with the hypothesis `1+ε ≤ Δφ ≤ M` and `Λ` separated.** With (1.1) as printed (no `1/π`) it is false, for the same reason as Theorem 1.

*Check with the known case.* `S = 𝔻`, `φ = nφ₀`, `φ₀ = log 1/(1-|z|²)`, `n > 1`; `Δφ₀ = 1` in curvature -1. `e^{-φ}dA = 4(1-|z|²)^{n-2}dm`, a standard Bergman space. In Seip's normalization (`D⁺` for `φ₀`) the critical density is `(n-1)/p`, for all `0 < p < ∞`. The measure of `φ-φ₀` is `(n-1)A`, so `D⁺_{φ-φ₀} = D⁺/(n-1)`, and the condition is `D⁺_{φ-φ₀} < 1/p`. This agrees with Theorem 16.

*Why the shift by `φ₀`.* In `𝔻` put `Φ = (φ + log(1-|z|²))/p = (φ-φ₀)/p`. Exactly:
`|f|^p e^{-φ}dA = 4 |f e^{-Φ}|^p dm/(1-|z|²)` and `Σ|v_λ|^pe^{-φ(λ)} = Σ|v_λe^{-Φ(λ)}|^p(1-|λ|²)`.
These are the norms `MemP p Φ` and `cnt1` of M13. `ΔΦ = (μ-A)/p` is comparable to `A` exactly under the hypothesis of the paper. `D⁺_Φ < 1 ⟺ D⁺_{φ-φ₀} < 1/p`. The condition `1+ε < Δφ` is what makes `Φ` a weight.

*What [14] would have to give:* the `L^p` density theorem in the disc for general weights with `ΔΦ ≃ 1`. **It is not too heavy: M13 proves it for all `p ∈ [1,∞]` with the same proof** (`disc_interpWith_iff`). The two places where `p < ∞` needs care are M13 D5 (Jensen with an `L^p` bound: average over a ring, not the pointwise bound) and the constant of interpolation (P3 below: completeness). So **no hypothesis from the literature is needed**, neither for Theorem 16 nor for 17.

## Statement (sk)
`φ₀` enters only through its Laplacian, and "`Δφ₀ = 1`" means that its measure is the hyperbolic area `A`. The statement uses the measure `ν` of `φ - φ₀`; then the existence of `φ₀` on `S` (true, `S` is not compact, but it asks for the solution of a Poisson equation on `S`) is not needed.
```lean
def MemAp (S : Set X) (A : Measure X) (φ : X → ℝ) (p : ℝ) (f : X → ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S ∧ ∫⁻ z in S, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-φ z)) ∂A < ∞
def IsInterpolatingLp (S) (A) (φ) (p : ℝ) (Λ : Set X) : Prop :=
  ∀ v : X → ℂ, ∑' l : Λ, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l)) < ∞ → ∃ f, MemAp S A φ p f ∧ ∀ l ∈ Λ, f l = v l
theorem theorem16 (hA : IsHypArea S.carrier A) (hw : IsWeight S.carrier φ (A + ν)) (hε : 0 < ε) (h₁ : ε • A ≤ ν)
  (h₂ : ν ≤ M • A) (hp : 1 ≤ p) (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ) :
  IsInterpolatingLp S.carrier A φ p Λ ↔ upperDensity S.carrier ν Λ < ENNReal.ofReal (1 / p)
theorem theorem17 (… same hypotheses on φ, ν …) (hp : 1 ≤ p) : ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn S.carrier →
  ∫⁻_S (η.length S)^p e^{-φ} dA < ∞ →
  ∃ u, IsSmoothOn S.carrier u ∧ IsDbarSol S.carrier u η ∧ ∫⁻_S ‖u‖^p e^{-φ} dA ≤ C * ∫⁻_S (η.length S)^p e^{-φ} dA
```
Optional corollary, closer to the text: for `φ₀` with `IsWeight S φ₀ A`, `IsWeight S (φ-φ₀) ν`.
`X` is compact and connected. The hypothesis `hA` is not empty: `exists_isHypArea` (M04).
**Theorem 17 is for smooth forms, with a classical solution**, as Theorem 6 (N-13): the paper does not state the regularity of the data, and all its uses have data `f ∂̄χ`. For measurable forms one would need weak solutions on `S`; nothing uses them.

## Imports
`LpNorm.lean` (which imports M10, M11 and M13), M02, M04, M06, M08, M13, M14. M13 does not import `LpNorm.lean`: no circle.

## Needs
- **`Norms.lean`** `IsInterpN`, `IsInterpN.exists_const` (I1), `aestronglyMeasurable_of_countable`.
- **`LpNorm.lean`** (M10 D6; M09 G5; M11, section "The `L^p` norm"): `lpNorm`, `lpNorm_eq`, `isWeightedNorm_lpNorm`, `isDataNorm_eLpNorm`, `isLocallyLebesgue_dm1`, `coreReduction_lpNorm`; the disc estimate D6(c), the comparison D6(d), the multiplier G5; `IsInterpSetting` for `S` and for the discs, and the comparison `hD` of the data. **M10** `theorem6N`, **M11** `interpN_iff_disc`: stated for an abstract norm.
- **M08** `exists_disc_weight_Lp` (E10): `Φᵢ`, `mᵢ` with `|Φᵢ - (φ∘ψ_i⁻¹ + log(1-|ζ|²))/p| ≤ C` on `{s₀ < |ζ| < 1}` and `p•mᵢ + A_D = push i s₀ (A+ν)` on `{s₁ < |ζ| < 1}`. It asks `HasFunction (closure S.carrier)`.
- **M13** `disc_interpWith_iff`. **M14** `upperDensity_lt_one_iff`, `LCp_of_measure_close`, A5. **M04** `exists_isHypArea`, `area_collar_ratio`: near the boundary `(1+θ)⁻¹A_D ≤ push A ≤ (1+θ)A_D` for every `θ > 0`. Here the ratio must tend to 1, comparability is not enough.
- **M02** `hasFunction_of_closure_ne_univ`, `hasCompactDbar`; **M06** `hasBlaschke`; **M03** `Form01.IsSmoothOn.measurable_length`.
- *No longer needed:* the `L^p` bound of the operator of Lemma 3 (once section G of M02). `coreReduction_lpNorm` replaces it.

## P1-P3: translations
**P1 [P] `hasBoundedLaplacian_of_area`.** `ε•A ≤ ν ≤ M•A` with `IsHypArea S A` gives `HasBoundedLaplacian S ν` (constants `ε, M`) and `HasBoundedLaplacian S (A+ν)` (`1+ε`, `1+M`). *Proof.* Push the inequalities forward by the charts; `IsHypArea` gives the density of `A`. ∎ (30 lines)

**P2 [P] (the norms of `S`).** With `w = φ/p`, for `f` measurable on `S`: `lpNorm S w A p f ^ p = ∫_S |f|^p e^{-φ} dA` (`lpNorm_rpow`; from `eLpNorm_eq_lintegral_rpow_enorm`, `(e^{-φ/p})^p = e^{-φ}`). It is used for `f` holomorphic, `f = u` smooth, and `f = η.lengthC`, which is only measurable; without measurability `eLpNorm` is `∞`.
For the data, `Λ` countable: `lpNorm Λ w count p v ^ p = Σ_Λ|v|^pe^{-φ}` (`lpNorm` over `Λ` for `count` is `eLpNorm` for `count.restrict Λ`; `aestronglyMeasurable_of_countable`). So `IsInterpolatingLp S A φ p Λ ⟺ IsInterpN S (lpNorm S w A p) Λ (lpNorm Λ w count p)` (`isInterpolatingLp_iff`). ∎ (60 lines)

**P3 [P, given I1] (the constant in the disc).** `Φ` continuous on `𝔻`, `Λ ⊆ 𝔻` countable, `1 ≤ p`: `IsInterpN 𝔻 (lpNorm 𝔻 Φ dm1 p) Λ (lpNorm Λ Φ (cnt1 Λ) p) ⟺ ∃ K, IsInterpWith p Φ Λ K`.
*Proof.* `lpNorm_eq`: the two norms are `eLpNorm (wt Φ ·) p dm1` and `eLpNorm (wt Φ ·) p (cnt1 Λ)`. `⟸` is clear. `⟹`: I1 with `isWeightedNorm_lpNorm` (`isLocallyLebesgue_dm1`) and `isDataNorm_eLpNorm` (`cnt1 Λ {l} = 1-|l|²`); the values of `v` off `Λ` do not count. ∎ (35 lines)

## Theorem 17 [P, given the Needs]
*Proof.* `S` satisfies the hypotheses of `theorem6N`: `hc` clear, `hf`, `hd` from M02. Take `Φᵢ, mᵢ` of E10, `N = lpNorm S (φ/p) A p`, `N'ᵢ = lpNorm 𝔻 Φᵢ dm1 p`. `hN`, `hN'`: D6(a). `hcmp`: D6(d). `hdisc`: D6(c). `hcore`: D6(b). `hm`: M09 G5. So `HasDbarN S N C`. For `η` smooth with a finite integral, P2 for `η.lengthC` gives `N(length η) < ∞`; take `u`, and P2 for `u`: the constant is `C^p`. ∎ (45 lines)
*Two points that "mutatis mutandis" (§4 of the paper) hides:* (1) Lemma 3 has only a sup bound, and the data on the core are only in `L^p` (N-04): D6(b) subtracts local solutions first. (2) The function without zeros of Lemma 5 for the weight `Φ` itself is not in `A^p_φ(S)`, as `∫(1-|ζ|²)^{-1}dm = ∞` (N-05): G5 takes a slightly smaller weight.

## Theorem 16 [P, given the above]
`Λ` separated; it is countable. `s₀ < 1` with `inner_i < s₀`; `Λ_i = pts i s₀ Λ`; `Φᵢ, mᵢ` of E10.
1. P2: `IsInterpolatingLp S A φ p Λ ⟺ IsInterpN S N Λ D`.
2. `interpN_iff_disc` with the instances of `LpNorm.lean`, `t_i = s₀`: `⟺ ∀ i, IsInterpN 𝔻 N'ᵢ Λ_i D'ᵢ`. P3: `⟺ ∀ i, ∃ K, IsInterpWith p Φᵢ Λ_i K`.
3. M13 `disc_interpWith_iff` (`Λ_i` is `Sep`, M14 A5): `⟺ ∀ i, D⁺_{mᵢ}(Λ_i) < 1` in `𝔻`.
4. M14 `upperDensity_lt_one_iff` for `unitDisc ρ`: `⟺ LCp R ε s` at every end for `mᵢ`, all `R ≥ R₁`.
5. Near the boundary `p•mᵢ + A_D = push A + push ν`, so `mᵢ` and `push(ν)/p` differ by `(push A - A_D)/p`, at most `θA_D` with `θ` as small as wanted (`area_collar_ratio`). `LCp_of_measure_close` in both directions: `⟺ LCp R (ε/2) s'` for `push(ν)/p`, all `R ≥ max(R₁,3)` (first replace `ε` by `min(ε,1/2)`). `θ` is chosen after `ε`; `c` is a lower bound of `push(ν)/p` and of `mᵢ`.
 Write it with sums of measures (`μ.restrict ≤ μ' + θ•A_D`), never with a difference.
6. M14 `upperDensity_lt_one_iff` for `S` and the measure `ν/p` (bounded Laplacian by P1; no weight function is asked, and none is given): `⟺ upperDensity S (ν/p) Λ < 1`.
7. `densityRatio S (ν/p) = p·densityRatio S ν` (`0 < p < ∞`; the measure is in the denominator), so `upperDensity S (ν/p) Λ = p·upperDensity S ν Λ` (`upperDensity_const_mul`, new, 15 lines; `ENNReal.limsup_const_mul_of_ne_top`), `⟺ upperDensity S ν Λ < 1/p`. ∎ (90 lines)

## Attacks
- *`p = 1`.* `dbarEstimate` holds for `p = 1`; D6(b) uses no duality and no Young inequality; M13 D5 is fine. OK.
- *Is `D⁺` at the critical value excluded?* Yes, by the perturbation in M13 D3, D6, for all `p`.
- *`Λ` separated is a hypothesis in Theorem 16.* For `p < ∞` it also follows from interpolation, as in M13 D7; not claimed by the paper.
- *Metric of the paper in §4:* "`dA(z) = (1-|z|)^{-2}`" is only up to constants. In step 5 what counts is `A` with curvature -1: with `4A`, or with `dm/(1-|z|²)²`, "Laplacian bigger than one" would have another meaning. With the definitions of `Defs.lean` the constant is right (check above).
- *`Δφ > 1` only near the ends would be enough* (E10 and G5 use the weight only there); not stated.
- *If `A^p_φ(S)` were trivial?* It is not: M09 G5.

## Size and risks
| Part | Lines |
|---|---|
| definitions, P1, P2, P3 | 135 |
| Theorem 17 | 45 |
| Theorem 16 with `upperDensity_const_mul` | 90 |
| **total here** | **about 270** (first version: 1200) |

Elsewhere, only for this module: about 595 lines (M07 D2', M08 E9-E10, M09 G5, M10 D6, M11; the count is in M11), and about 500 of M13 (the case `p < ∞`). No hypothesis from the literature. Nothing in Theorem 1 depends on it.
Risk: D6(b), `coreReduction_lpNorm` (M10): bookkeeping of forms. None of its own.

## Lean statements of the lemmas
All elaborate (`scratch/bpC_M14b.lean`, section `M16`, every proof is `sorry`), `theorem17` included; the definitions of other modules are copied there. Variables: `[CompactSpace X] [ConnectedSpace X]`, `S`.
```lean
def MemAp (S : Set X) (A : Measure X) (φ : X → ℝ) (p : ℝ) (f : X → ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S ∧ ∫⁻ z in S, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-φ z)) ∂A < ∞
def IsInterpolatingLp (S : Set X) (A : Measure X) (φ : X → ℝ) (p : ℝ) (Λ : Set X) : Prop :=
  ∀ v : X → ℂ, ∑' l : Λ, ENNReal.ofReal (‖v l‖ ^ p * Real.exp (-φ l)) < ∞ →
    ∃ f, MemAp S A φ p f ∧ ∀ l ∈ Λ, f l = v l
/-- P1: the hypotheses of §4 give a bounded Laplacian. -/
theorem hasBoundedLaplacian_of_area {A ν : Measure X} (hA : IsHypArea S.carrier A) {ε M : ℝ≥0} (hε : 0 < ε)
    (h₁ : ε • A ≤ ν) (h₂ : ν ≤ M • A) : HasBoundedLaplacian S.carrier ν ∧ HasBoundedLaplacian S.carrier (A + ν) := sorry
/-- P2: the norm of `S`. Without measurability `eLpNorm` is `∞`. -/
theorem lpNorm_rpow {A : Measure X} (φ : X → ℝ) {p : ℝ} (hp : 1 ≤ p) {f : X → ℂ} (hf : Measurable (S.carrier.indicator f))
    (hφ : ContinuousOn φ S.carrier) : lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p) f ^ p =
      ∫⁻ z in S.carrier, ENNReal.ofReal (‖f z‖ ^ p * Real.exp (-φ z)) ∂A := sorry
theorem isInterpolatingLp_iff {A : Measure X} {φ : X → ℝ} (hφ : ContinuousOn φ S.carrier) {p : ℝ} (hp : 1 ≤ p)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hc : Λ.Countable) : IsInterpolatingLp S.carrier A φ p Λ ↔
      IsInterpN S.carrier (lpNorm S.carrier (fun x ↦ φ x / p) A (ENNReal.ofReal p)) Λ
        (lpNorm Λ (fun x ↦ φ x / p) Measure.count (ENNReal.ofReal p)) := sorry
omit [CompactSpace X] [ConnectedSpace X] in
/-- P3: the constant of interpolation in the disc, from I1 and D6(a). -/
theorem isInterpN_disc_iff {Φ : ℂ → ℝ} (hΦ : ContinuousOn Φ 𝔻) {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (hc : Λ.Countable)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpN 𝔻 (lpNorm 𝔻 Φ dm1 p) Λ (lpNorm Λ Φ (cnt1 Λ) p) ↔ ∃ K, IsInterpWith p Φ Λ K := sorry
/-- **Theorem 17**, for smooth forms. -/
theorem theorem17 {A ν : Measure X} (hA : IsHypArea S.carrier A) {φ : X → ℝ}
    (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν) (h₂ : ν ≤ M • A) {p : ℝ}
    (hp : 1 ≤ p) : ∃ C : ℝ≥0, ∀ η : Form01 X, η.IsSmoothOn S.carrier →
      ∫⁻ x in S.carrier, η.length S.carrier x ^ p * ENNReal.ofReal (Real.exp (-φ x)) ∂A < ∞ →
      ∃ u : X → ℂ, IsSmoothOn S.carrier u ∧ IsDbarSol S.carrier u η ∧
        ∫⁻ x in S.carrier, ENNReal.ofReal (‖u x‖ ^ p * Real.exp (-φ x)) ∂A ≤
          C * ∫⁻ x in S.carrier, η.length S.carrier x ^ p * ENNReal.ofReal (Real.exp (-φ x)) ∂A := sorry
/-- **Theorem 16.** -/
theorem theorem16 {A ν : Measure X} (hA : IsHypArea S.carrier A) {φ : X → ℝ}
    (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν) (h₂ : ν ≤ M • A) {p : ℝ}
    (hp : 1 ≤ p) {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ) :
    IsInterpolatingLp S.carrier A φ p Λ ↔ upperDensity S.carrier ν Λ < ENNReal.ofReal (1 / p) := sorry
```
