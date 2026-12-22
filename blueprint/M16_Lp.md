# M16 Lp: Theorems 16 and 17

Status words as in M13. (sk) = typechecks in `scratch/bpC_M14.lean`.

## Is Theorem 16 true?
**Yes, with the corrected normalization of the density (N-01), for `1 ≤ p < ∞`, `p = 1` included, with the hypothesis `1+ε ≤ Δφ ≤ M` and `Λ` separated.** With (1.1) as printed (no `1/π`) it is false, for the same reason as Theorem 1.

*Check with the known case.* `S = 𝔻`, `φ = nφ₀`, `φ₀ = log 1/(1-|z|²)`, `n > 1`; `Δφ₀ = 1` in curvature -1. `e^{-φ}dA = 4(1-|z|²)^{n-2}dm`, a standard Bergman space. In Seip's normalization (`D⁺` for `φ₀`) the critical density is `(n-1)/p`, for all `0 < p < ∞`. The measure of `φ-φ₀` is `(n-1)A`, so `D⁺_{φ-φ₀} = D⁺/(n-1)`, and the condition is `D⁺_{φ-φ₀} < 1/p`. This agrees with Theorem 16.

*Why the shift by `φ₀`.* In `𝔻` put `Φ = (φ + log(1-|z|²))/p = (φ-φ₀)/p`. Exactly:
`|f|^p e^{-φ}dA = 4 |f e^{-Φ}|^p dm/(1-|z|²)` and `Σ|v_λ|^pe^{-φ(λ)} = Σ|v_λe^{-Φ(λ)}|^p(1-|λ|²)`.
These are the norms `MemP p Φ` and `cnt1` of M13. `ΔΦ = (μ-A)/p` is comparable to `A` exactly under the hypothesis of the paper. `D⁺_Φ < 1 ⟺ D⁺_{φ-φ₀} < 1/p`. The condition `1+ε < Δφ` is what makes `Φ` a weight.

*What [14] would have to give:* the `L^p` density theorem in the disc for general weights with `ΔΦ ≃ 1`. **It is not too heavy: M13 proves it for all `p ∈ [1,∞]` with the same proof** (`disc_interpP_iff`). The two places where `p < ∞` needs care are M13 D5 (Jensen with an `L^p` bound: average over a ring, not the pointwise bound) and D1 (completeness). So **no hypothesis from the literature is needed**, neither for Theorem 16 nor for 17.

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
theorem exists_isHypArea (S : FiniteSurface X) : ∃ A, IsHypArea S.carrier A        -- the hypothesis hA is not empty; A is unique
theorem theorem17 (… same hypotheses on φ …) (hp : 1 ≤ p) : ∃ C : ℝ≥0, ∀ ω : Form01 X, (measurable) →
  (∫⁻_S ⟨ω⟩^p e^{-φ} dA < ∞) → ∃ u, (∂̄u = ω weakly on S) ∧ ∫⁻_S |u|^p e^{-φ} dA ≤ C * ∫⁻_S ⟨ω⟩^p e^{-φ} dA
```
Optional corollary, closer to the text: for `φ₀` with `IsWeight S φ₀ A`, `IsWeight S (φ-φ₀) ν`.
`exists_isHypArea` [P/std]: on a finite atlas `e₁,…,e_m` of `X` (compact) take the sum of the pull-backs of the densities restricted to `e_k.source ∖ ⋃_{j<k}e_j.source`; the transformation law of `hypDensity` gives independence of the charts. Needs `hypDensity` measurable (M03). About 120 lines; better in M01 or M03.

## Needs
- **N1 (M13)** `disc_interpP_iff`, D2 and the Plancherel-Pólya bound after it, `DbarEstimate`.
- **N2 (M14)** `upperDensity_lt_one_iff`, `LCp_of_measure_close`; **(M04)** near the boundary `(1-θ)A_D ≤ push A ≤ (1+θ)A_D`, for every `θ > 0`. Here the ratio must tend to 1, comparability is not enough.
- **N3 (M08)** disc weights `Φᵢ`, `IsDW c C Φᵢ λᵢ`, with `|Φᵢ - (φ∘ψ_i⁻¹ + log(1-|ζ|²))/p| ≤ C` for `|ζ| > s₀` and `λᵢ = (push μ - A_D)/p` for `|ζ| > s₁`. It is Definition 8 for `(φ∘ψ_i⁻¹ + log(1-|ζ|²))/p`, which is a weight only near the boundary: **state the construction of M08 for a weight given only on `{s₁ < |ζ| < 1}`**. The proof of M08 E6 only uses the pair `(f, ν)` on the annulus `Ω`, so it is enough to split it: first a lemma for `(f, ν)` on `Ω`, then the present statement.
- **N4 (M09)** Lemma 5 in this form: let `φ''` be continuous on `S`, and near each end a weight with Laplacian comparable to the hyperbolic area; `K ⊆ S` compact. There is `f` holomorphic on `S`, without zeros in `K`, `|f| ≤ Ce^{φ''}` on `S`. M09 (first version) assumes `IsWeight S φ μ` on all of `S`; its gluing lemma `exists_glue` needs only functions near the ends, so the general form is no more work. The proof of the paper gives this (it uses `f₀ = 1` in the core, and the weights only in the funnels).
- **N5 (M02)** Lemma 3 with an `L^p` bound: for `K ⊆ S` compact and `K' ⊆ S` a compact neighbourhood of `K`, the same operator `T` satisfies, for `ω` in `L^p` with support in `K`: `‖Tω‖_{L^p(K')} ≤ C‖ω‖_{L^p(K)}` and `sup_{S∖K'}|Tω| ≤ C‖ω‖_{L¹(K)}`.
 From `scratch/lemma3_route.md`: `Tω` is a finite sum of Cauchy transforms `Cf∘h` with the kernel `1/(π(h(x)-h(y)))`, `h` near 0 only near one point. The first bound is Young's inequality for the kernel `1/|·|` on a bounded set (for smooth `f`, then by density, or directly for `f ∈ L^p`, `isWeakDbarSol_cauchyTransform`); the second is the bound of the kernel off the diagonal. **[P/std]**, about 150 lines.
 *This is a gap of the paper:* p. 886 says that the data with compact support "can be solved using the operator (2.2)", but (2.2) comes with a sup bound, and the data here are only in `L^p(K)`.

## Theorem 17 [P, given the Needs]
*Proof.* Let `‖·‖` be the `L^p` norm with `e^{-φ}dA`; `N = ‖⟨ω⟩‖`.
1. *Ends.* `ω_i = ω∘ψ_i⁻¹` on `{|ζ| > s₀}`, 0 elsewhere in `𝔻`. For `|ζ| > s₀`: `e^{-φ}dA ≃ e^{-pΦᵢ}dm1`, and `⟨ω⟩ ≃ (1-|ζ|²)|ω_i|` (M04). `DbarEstimate` for `(Φᵢ,λᵢ)`: `u_i` with `∂̄u_i = ω_i`, `‖u_ie^{-Φᵢ}‖_{L^p(dm1)} ≤ C N`.
2. *Cut.* `X_i` smooth, 1 for `|ζ| ≥ s₀''`, 0 for `|ζ| ≤ s₀'`, `s₀ < s₀' < s₀'' < 1`. `ω_k = ω - Σ∂̄(X_iu_i)` has support in a compact `K` and `‖ω_k‖_{L^p(K)} ≤ CN`: there `φ`, `Φᵢ` and the densities are bounded and `|u_i∂̄X_i| ≤ C|u_i|`.
3. *A function without zeros in `K` that belongs to `A^p_φ(S)`.* Let `0 < ε' < ε` and `φ'' = (φ - (1+ε')φ̃₀)/p`, `φ̃₀` continuous on `S`, `= -log(1-|ψ_i|²)` near each end. Near the ends `Δφ'' = (μ - (1+ε')A_D)/p`, and `μ = A+ν ≥ (1+ε)A ≥ (1+ε)(1-θ)A_D`: comparable to `A_D` for `θ` small. N4: `f`, `|f| ≤ Ce^{φ''}`, no zeros in `K`.
 `∫_{end}|f|^pe^{-φ}dA ≤ C∫e^{-(1+ε')φ̃₀}dA ≤ C∫(1-|ζ|²)^{ε'-1}dm < ∞`. (With `ε' = 0` the integral diverges: the function of Lemma 5 for the weight `Φ` itself is not in the space.)
4. *Compact part.* `v = f·T[ω_k/f]`, `∂̄v = ω_k`. On `K'`: `‖v‖_{L^p(K')} ≤ C‖ω_k‖_{L^p(K)}`. Off `K'`: `|v| ≤ C|f|‖ω_k‖_{L¹(K)}`, and `f ∈ A^p_φ(S)`. So `‖v‖ ≤ CN`.
5. `u = ΣX_iu_i + v`. ∎ (about 350 lines)
For `p = ∞` and `φ` in place of `pΦ` this is Theorem 6. **If M10 is written with a parameter `p ∈ [1,∞]`, the two theorems are one.** At present M10 (`HasDbarSup`) is written for `p = ∞` and smooth data. Smooth data are enough for P7p, whose data are `f ∂̄X`; so Theorem 17 may be stated for smooth forms, as Theorem 6 is, and then `dbar_disc_eLpNorm` is needed for smooth data only.

## Proposition 7 for `L^p` (P7p) [P, given Theorem 17]
**`Λ` separated: `IsInterpolatingLp S A φ p Λ ⟺ ∀ i, IsInterpP p (Φᵢ) (pts i s₀ Λ)`.**
A shorter gluing than in the paper (one step in place of two), good for `p = ∞` too; proposed to M11.

*Norms.* On `S`, data norm `|v|_Λ = (Σ|v_λ|^pe^{-φ(λ)})^{1/p}`. If `g ∈ MemAp` then `|g|_Λ ≤ C_P‖g‖`; more generally if `u` is holomorphic on the discs `D(λ,δ')`, `λ ∈ Λ₁`, then `|u|_{Λ₁} ≤ C_P‖u‖` (M13 D2 near the ends; finitely many points elsewhere).

**(⟸), points near the boundary.** Let `K` be a common constant of interpolation for the `Λ_i` (M13 D1). For `τ > 0` let `X_i` be a smooth cut-off on `S`, 0 off `E_i(s_τ)`, 1 on `E_i(s_τ')`, `s₀ < s_τ < s_τ' < 1`, `⟨∂̄X_i⟩ ≤ τ` (a function of `log 1/(1-|ζ|²)` that goes from 0 to 1 on an interval of length `C/τ`; M04 compares the lengths). `Λ_τ = Λ ∩ ⋃E_i(s_τ'')`, with `s_τ''` such that `D(λ,δ') ⊆ {X_i = 1}` for `λ ∈ Λ_τ`.
Let `v` be data on `Λ_τ`, `|v| = 1`. Take `f_i` in `D_i` with `f_i = v` on the points of `Λ_τ` in the end `i`, 0 on the rest of `Λ_i`, `‖f_i‖ ≤ K`. `g = ΣX_if_i - u`, `∂̄u = Σf_i∂̄X_i`, `‖u‖ ≤ C₁₇τKC`. `g` is holomorphic, `‖g‖ ≤ C`, and `g - v = -u` on `Λ_τ`, where `u` is holomorphic near each `λ`: `|g-v|_{Λ_τ} ≤ C_PC₁₇τKC ≤ 1/2` for `τ` small. Iterate: the errors are `2^{-k}`. So `Λ_τ` is interpolating on `S`, and `Λ∖Λ_τ` is finite.

**(⟸), finitely many points.** If `Λ'` is interpolating for `A^p_φ(S)`, separated, and `a ∈ S∖Λ'`, then so is `Λ'∪{a}`. It suffices to find `g ∈ A^p_φ(S)`, `g = 0` on `Λ'`, `g(a) ≠ 0`. Let `f₀ ∈ A^p_φ(S)`, `f₀(a) ≠ 0` (step 3 of Theorem 17, `K = {a}`), and `h_a` of Prop. 4: bounded, zero only at `a`, `|h_a| ≥ c` on `Λ'`. The data `f₀/h_a` on `Λ'` have finite norm; let `f₁` interpolate them; `g = f₀ - h_af₁`. (The paper: "it is immediate to build functions such that `f|_Λ = 0` and `f(λ) ≠ 0`". It uses Prop. 4 in this way.)

**(⟹).** The same two steps with the roles exchanged. For `v` on `Λ_i ∩ {|ζ| > s_τ''}`, `f ∈ A^p_φ(S)` with these values and 0 on the rest of `Λ`; `g = X_i(f∘ψ_i⁻¹) - u` in `D_i`, with `DbarEstimate` for `(Φᵢ,λᵢ)` in place of Theorem 17. Constant of interpolation on `S`: open mapping, as in M13 D1. Finitely many points in `𝔻`: the same argument with `h_a = φ_a` and M13 C9. ∎ (about 450 lines; 300 if M11 already has it for `p = ∞` with a parameter)

## Theorem 16 [P, given the above]
1. P7p: `Λ` interpolating for `A^p_φ(S)` ⟺ every `Λ_i` interpolating for `(Φᵢ, p)` in `𝔻`.
2. M13 `disc_interpP_iff`: ⟺ `D⁺_{λᵢ}(Λ_i) < 1` in `𝔻` for every `i`.
3. M14 for `unitDisc`: ⟺ `LCp R ε s` at every end for `λᵢ = (push μ - A_D)/p`, all `R ≥ R₁`.
4. Near the boundary `λᵢ - push(ν)/p = (push A - A_D)/p`, and `|push A - A_D| ≤ θA_D` with `θ` as small as wanted (N2). `LCp_of_measure_close` in both directions: ⟺ `LCp R ε s` for `push(ν)/p`, all `R ≥ R₁'` (another `ε`).
5. M14 for `S`, measure `ν/p` (`IsWeight` is used in M14 only through the bounds of the measure; **state M14 for a measure `μ` with `HasBoundedLaplacian` and no `φ`**): ⟺ `upperDensity S (ν/p) Λ < 1`.
6. `densityRatio S (ν/p) = p·densityRatio S ν` (`p ≠ 0, ∞`), so ⟺ `upperDensity S ν Λ < 1/p` (`upperDensity_const_mul`). ∎ (about 150 lines)

## Attacks
- *`p = 1`.* `DbarEstimate` holds for `p = 1`; Young's inequality `L¹ → L¹` is true for the kernel `1/|·|` on bounded sets; D5 is fine; no duality is used. OK.
- *Is `D⁺` at the critical value excluded?* Yes, by the perturbation in M13 D3, D6, for all `p`.
- *`Λ` separated is a hypothesis in Theorem 16.* For `p < ∞` it also follows from interpolation, as in M13 D7; not claimed by the paper.
- *Metric of the paper in §4:* "`dA(z) = (1-|z|)^{-2}`" is only up to constants. In step 4 what counts is `A` with curvature -1: with `4A`, or with `dm/(1-|z|²)²`, "Laplacian bigger than one" would have another meaning. With the definitions of `Defs.lean` the constant is right (check above).
- *`Δφ > 1` only near the ends would be enough* (N3, N4 use the weight only there); not stated.
- *If `A^p_φ(S)` were trivial?* It is not: step 3 of Theorem 17.

## Is it worth it?
Theorem 16 costs about 1100 lines here, and about 500 of M13. It needs no hypothesis from the literature. Condition: M10 and M11 written with `p ∈ [1,∞]` from the start, M02 with N5, M08 and M09 for weights given near the ends. Added later, the cost would be about 600 lines more. If it must be postponed, state Theorems 16 and 17 and prove them after Theorem 1; nothing in Theorem 1 depends on them.

| Part | Lines |
|---|---|
| definitions, translation of the norms | 150 |
| Theorem 17 | 350 |
| P7p | 450 |
| Theorem 16 | 150 |
| `exists_isHypArea` | 120 (M01/M03) |
| **total** | **about 1200** |

Risks: the `L^p` bound of `T` (N5) is outside my modules and not yet proved in Lean; `ν` as a measure and `μ = A + ν` avoid subtraction of measures on `S`, but step 4 needs `push μ - A_D` near the boundary: define `λᵢ` by M08 as a measure with density.

## Lean statements of the lemmas
These elaborate (`scratch/bpC_M14b.lean`, section `M16`, every proof is `sorry`); `theorem16` is in `scratch/bpC_M14.lean`. **`theorem17`, N4 and N5 are not checked by Lean**: they need `Form01` of M01, and are given above only in outline.
```lean
theorem exists_isHypArea : ∃ A : Measure X, IsHypArea S.carrier A := sorry
/-- N3: the disc weights for the exponent `p`. -/
theorem exists_disc_weight_Lp {A ν : Measure X} (hA : IsHypArea S.carrier A) {φ : X → ℝ}
    (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν) (h₂ : ν ≤ M • A) {p : ℝ}
    (hp : 1 ≤ p) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (hs₀ : s₀ < 1) (i : Fin S.numEnds) :
    ∃ (Φ : ℂ → ℝ) (m : Measure ℂ) (C s₁ : ℝ), IsWeight 𝔻 Φ m ∧ HasBoundedLaplacian 𝔻 m ∧ s₁ < 1 ∧
      (∀ x ∈ S.funnel i s₀, |Φ (S.collar i x) - (φ x + Real.log (1 - ‖S.collar i x‖ ^ 2)) / p| ≤ C) ∧
      ENNReal.ofReal p • m.restrict {ζ | s₁ < ‖ζ‖} + areaD.restrict {ζ | s₁ < ‖ζ‖} =
        (S.push i s₀ (A + ν)).restrict {ζ | s₁ < ‖ζ‖} := sorry
/-- P7p, finitely many points. -/
theorem IsInterpolatingLp.insert {A ν : Measure X} (hA : IsHypArea S.carrier A) {φ : X → ℝ}
    (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν) (h₂ : ν ≤ M • A) {p : ℝ}
    (hp : 1 ≤ p) {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ)
    (h : IsInterpolatingLp S.carrier A φ p Λ) {a : X} (ha : a ∈ S.carrier \ Λ) :
    IsInterpolatingLp S.carrier A φ p (insert a Λ) := sorry
/-- P7p. -/
theorem interpLp_iff_disc {A ν : Measure X} (hA : IsHypArea S.carrier A) {φ : X → ℝ}
    (hw : IsWeight S.carrier φ (A + ν)) {ε M : ℝ≥0} (hε : 0 < ε) (h₁ : ε • A ≤ ν) (h₂ : ν ≤ M • A) {p : ℝ}
    (hp : 1 ≤ p) {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (hs₀ : s₀ < 1) (Φ : Fin S.numEnds → ℂ → ℝ) (m : Fin S.numEnds → Measure ℂ)
    (hΦ : ∀ i, IsWeight 𝔻 (Φ i) (m i) ∧ HasBoundedLaplacian 𝔻 (m i)) {C : ℝ}
    (hC : ∀ i, ∀ x ∈ S.funnel i s₀, |Φ i (S.collar i x) - (φ x + Real.log (1 - ‖S.collar i x‖ ^ 2)) / p| ≤ C) :
    IsInterpolatingLp S.carrier A φ p Λ ↔ ∀ i, IsInterpP (ENNReal.ofReal p) (Φ i) (S.pts i s₀ Λ) := sorry
```
