# M09 Multiplier: Lemma 5

Agent B, 2026-12-22. Nothing is proved in Lean. [S] = the statement elaborates in `scratch/bpB_Skeleton.lean`.

## Purpose
Lemma 5 of the paper: `f ∈ H(S)` with separated zeros and `|f| ~ e^φ` off them, without zeros in a given compact set. Method of the paper: multipliers of the discs `D_i` near the ends, `1` in the core, a Cousin II problem solved with Lemma 3.
The gluing step is stated as a separate lemma (G3), used again for Lemma 10 (M12).

## The logarithm in the Cousin II step
The paper asks for `f_i = g_0/g_i` on the inner annulus, with bounded `g`'s, "by reducing to a dbar-equation". That needs a logarithm of `f_i` on the annulus. Two ways:
(a) as in the paper: divide `f_i` by a Blaschke product so that it has no zeros in the whole *disc* `|ζ| ≤ t`; then it has a logarithm in the disc (`AnalyticOnNhd.exists_eqOn_exp_comp_ball`);
(b) **chosen here**: do not divide. Take a thin annulus free of zeros and multiply by a power `ζ^{-k}`, where `k` is the winding number. The part of `f_i` inside the annulus is thrown away anyway, so its zeros do not matter.
(b) is a deviation of two lines from the paper, and it is needed in any case for Lemma 10, where (a) fails: there the function lives only on the annulus and its winding number cannot be removed by dividing out zeros. (b) also saves the
division by Blaschke factors with its estimates.

## Imports
M01 (forms), M02 (compact data), M07, M08, `TauCeti.Analysis.Complex.BranchLogRoot`.

## Lemmas

**G1 [S] (logarithm on an annulus).**
```lean
theorem exists_zpow_mul_exp {a b : ℝ} (ha : 0 < a) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < b})
    (h0 : ∀ ζ : ℂ, a < ‖ζ‖ → ‖ζ‖ < b → f ζ ≠ 0) :
    ∃ (k : ℤ) (L : ℂ → ℂ), DifferentiableOn ℂ L {ζ | a < ‖ζ‖ ∧ ‖ζ‖ < b} ∧ ∀ ζ : ℂ, a < ‖ζ‖ → ‖ζ‖ < b → f ζ = ζ ^ k * Complex.exp (L ζ)
```
*Proof.* If `b ≤ a` it is trivial. Let `U = {w | log a < re w < log b}`, open and convex; `w ∈ U ↔ exp w` in the annulus (`Complex.norm_exp`).
1. `f ∘ exp` is holomorphic and zero-free on `U`; `Convex.exists_continuousOn_differentiableOn_eqOn_exp_comp` (with `interior U = U`) gives `ℓ` holomorphic on `U`, `exp ∘ ℓ = f ∘ exp`.
2. `w₀ ∈ U`. `exp(ℓ(w₀+2πi) - ℓ(w₀)) = 1`, so the difference is `k·2πi`, `k ∈ ℤ` (`Complex.exp_eq_one_iff`). The functions `w ↦ ℓ(w+2πi)` and `w ↦ ℓ(w) + 2πik` are continuous on `U` (invariant under `+2πi`), have the same exponential and agree at `w₀`: they are
equal on `U` (`ContinuousOn.eqOn_of_eqOn_exp_comp`, `U` preconnected).
3. `N(w) = ℓ(w) - k w` satisfies `N(w+2πi) = N(w)`, hence `N(w+2πin) = N(w)` for `n ∈ ℤ` (induction, both signs).
4. `L(ζ) = N(Complex.log ζ)`. Then `exp L(ζ) = f(ζ) exp(-k log ζ) = f(ζ) ζ^{-k}` (`Complex.exp_log`, `Complex.exp_mul_intCast`).
5. `L` is holomorphic at `ζ₀`: let `λ(ζ) = log ζ₀ + log(ζ/ζ₀)`, holomorphic near `ζ₀` since `ζ/ζ₀` is near 1 (`slitPlane`), `exp λ(ζ) = ζ`. So `log ζ = λ(ζ) + 2πi n(ζ)` (`Complex.exp_eq_exp_iff_exists_int`) and `L(ζ) = N(λ(ζ))` near `ζ₀` by 3. ∎ 90 lines.

**G2 (a zero-free annulus).** `f` holomorphic on `{a < |ζ| < 1}`, not identically 0 there, `a < s < s' < 1`. There are `s ≤ α < β ≤ s'` with `f ≠ 0` on `{α < |ζ| < β}`.
*Proof.* The annulus is preconnected (`TauCeti.Complex.isPreconnected_ball_diff_closedBall`), so the zeros in the compact `{s ≤ |ζ| ≤ s'}` are finite (`AnalyticOnNhd.preimage_zero_mem_codiscreteWithin`). The set of their moduli is finite; an open interval minus a
finite set contains an open interval. ∎ 40 lines.

**G3 (gluing) [S].** Hypothesis `HasCompactDbar S` (Lemma 3, M02). For each end `i` let `inner_i < α_i < β_i < 1`, `g_i : ℂ → ℂ` holomorphic on `{α_i < |ζ| < 1}`, zero-free on `{α_i < |ζ| < β_i}`. Choose any `α_i < α_i' < β_i' < β_i`. Then there are `F : X → ℂ`
holomorphic on `S` and `C ≥ 1` with
(a) `C⁻¹ |g_i(ψ_i x)| ≤ |F x| ≤ C |g_i(ψ_i x)|` for `x ∈ S`, `x ∈ (ψ_i).source`, `|ψ_i x| ≥ α_i'`; (b) `C⁻¹ ≤ |F x| ≤ C` for all other `x ∈ S`, that is, on the core `S \ ∪_i {|ψ_i| ≥ α_i'}`.
```lean
theorem exists_glue (hd : HasCompactDbar S.carrier) (hc : IsCompact (closure S.carrier)) (α α' β : Fin S.numEnds → ℝ) (g : Fin S.numEnds → ℂ → ℂ)
    (hα : ∀ i, S.inner i < α i ∧ α i < α' i ∧ α' i < β i ∧ β i < 1)
    (hg : ∀ i, DifferentiableOn ℂ (g i) {ζ | α i < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (h0 : ∀ i, ∀ ζ : ℂ, α i < ‖ζ‖ → ‖ζ‖ < β i → g i ζ ≠ 0) :
    ∃ F : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F S.carrier ∧ ∃ C : ℝ, 1 ≤ C ∧
      (∀ i, ∀ x ∈ (S.collar i).source, α' i ≤ ‖S.collar i x‖ → ‖S.collar i x‖ < 1 →
        C⁻¹ * ‖g i (S.collar i x)‖ ≤ ‖F x‖ ∧ ‖F x‖ ≤ C * ‖g i (S.collar i x)‖) ∧
      ∀ x ∈ S.carrier, (∀ i, x ∈ (S.collar i).source → ‖S.collar i x‖ < α' i) → C⁻¹ ≤ ‖F x‖ ∧ ‖F x‖ ≤ C
```
*Proof.* G1 on `{α_i < |ζ| < β_i}`: `g_i = ζ^{k_i} e^{L_i}`. Put `β_i' = (α_i'+β_i)/2`, `θ_i(ζ) = 1 - smoothCutoff (α_i'²) (β_i'²) (|ζ|²)`: 0 for `|ζ| ≤ α_i'`, 1 for `|ζ| ≥ β_i'`. Define `G : S → ℂ`:
- `G = ζ^{-k_i} g_i`, `ζ = ψ_i x`, if `|ζ| > β_i'`; `G = exp(θ_i(ζ) L_i(ζ))` if `α_i < |ζ| < β_i`; `G = 1` at the points of `S` in no `{|ψ_i| ≥ α_i'}`.
These agree on overlaps (`θ = 1` and `e^L = ζ^{-k}g`; `θ = 0`) and the three kinds of sets are open in `S` and cover it (`{x ∈ source_i : α_i' ≤ |ψ_i x| ≤ 1}` is compact, hence closed: image of a compact annulus under `ψ_i.symm`, X Hausdorff). So `G` is smooth on `S`.
The form `η = Σ_i L_i(ψ_i)·∂̄(θ_i(ψ_i))` (N-forms: `smul`, `dbarForm`, finite sum) is smooth on `S`, zero off the compact `K₀ = ∪_i {α_i' ≤ |ψ_i| ≤ β_i'} ⊆ S`, and `∂̄G = G η` (each of the three cases; `L_i` holomorphic). Its length is bounded on `K₀` (continuous
coefficient on a compact set, `hypDensity` bounded below: N6). Let `u` solve `∂̄u = η`, `|u| ≤ C'` (Lemma 3). `F = G e^{-u}`: smooth and `∂̄F = e^{-u}(∂̄G - G∂̄u) = 0`, so holomorphic.
Bounds: `e^{-C'} ≤ |e^{-u}| ≤ e^{C'}`. (b): `G = 1`. (a): if `|ζ| ≥ β_i'`, `|G| = |ζ|^{-k_i}|g_i|` and `|ζ|^{-k_i}` lies between two positive constants for `α_i' ≤ |ζ| ≤ 1`; if `α_i' ≤ |ζ| ≤ β_i'` (compact), `|G| = e^{θ Re L}` and `|g_i|` both lie between
positive constants. ∎ 170 lines.
The zeros of `F` in `S` are exactly the points `x` with `|ψ_i x| ≥ β_i` and `g_i(ψ_i x) = 0`, by (a), (b) and `h0`.

**G4 (Lemma 5) [S].**
```lean
def HasMultipliers (V : Set X) (φ : X → ℝ) : Prop :=
  ∀ K ⊆ V, IsCompact K → ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧
    (∃ C : ℝ, ∀ x ∈ V, ‖f x‖ ≤ C * Real.exp (φ x)) ∧
    (∀ ε > 0, ∃ c > 0, ∀ x ∈ V, (∀ w ∈ V, f w = 0 → ENNReal.ofReal ε ≤ hypEDist V x w) → c * Real.exp (φ x) ≤ ‖f x‖) ∧
    IsUniformlySeparated V {w ∈ V | f w = 0} ∧ ∀ x ∈ K, f x ≠ 0
theorem lemma5 (h : IsGoodPair S φ μ) : HasMultipliers S.carrier φ
```
(`IsGoodPair`: M10.)
**General form (M16-N4), proved first [S]; `lemma5` is a corollary (the `φ_i` come from M08):**
```lean
theorem hasMultipliers_of_ends (hc : IsCompact (closure S.carrier)) (hf : HasFunction (closure S.carrier)) (hd : HasCompactDbar S.carrier)
    (hφ : ContinuousOn φ S.carrier) (h : ∀ i, ∃ (φ' : ℂ → ℝ) (μ' : Measure ℂ) (t C : ℝ), IsDiscWeight φ' μ' ∧ t < 1 ∧
      ∀ x ∈ funnel S i t, |φ' (S.collar i x) - φ x| ≤ C) : HasMultipliers S.carrier φ
```
φ is only continuous on `S`; no measure on `S` appears. In the core φ is used only through its boundedness on compact sets. (Take `σ_i > max(t_i, inner_i)` in step 1.) `hf` is needed because step 5 and 6 use the comparison of distances of M04.
*Proof.* 1. For each `i`, `K ∩ {x ∈ source_i : |ψ_i x| ≥ (1+inner_i)/2}` is compact and `|ψ_i| < 1` on it: choose `σ_i ∈ ((1+inner_i)/2, 1)` larger than `|ψ_i|` on it.
2. `(φ_i, μ_i)` associated (M08), `f_i` its multiplier (`exists_multiplier_disc`). `f_i` is not identically 0 near the circle (its zeros are separated). G2 on `{σ_i ≤ |ζ| ≤ (1+σ_i)/2}` gives `α_i < β_i`. Take `α_i' = (2α_i+β_i)/3`.
3. G3 with `g_i = f_i` gives `F, C`. Zeros of `F`: `Z = ∪_i Z_i`, `Z_i = {x : |ψ_i x| ≥ β_i, f_i(ψ_i x) = 0}`. None in `K`, as `|ψ_i| < σ_i ≤ α_i` there.
4. *Upper bound.* Funnel part: `|F| ≤ C|f_i| ≤ C C₁ e^{φ_i} ≤ C C₁ e^{C₂} e^φ` with `C₂` from `abs_sub_le`, `t = σ_i`. Core: `|F| ≤ C` and φ is bounded below on the core, whose closure in `S` is compact (closure S compact, frontier removed: Step 0 of N5).
5. *Lower bound.* Let `d_S(x, w) ≥ ε` for all `w ∈ Z`. Core: `|F| ≥ C⁻¹`, φ bounded above. Funnel part, `ζ = ψ_i x`, `|ζ| ≥ α_i'`: let `ω` be a zero of `f_i` in `D`. If `|ω| ≥ β_i`, then `ω = ψ_i w`, `w ∈ Z`; by N2, `β(ζ,ω) ≥ min(c, cε) =: ε₁`. If `|ω| < β_i`, then `|ω| ≤ α_i` (no
zeros in the annulus), and `β(ζ,ω) ≥ artanh α_i' - artanh α_i =: ε₂ > 0`. So `|f_i(ζ)| ≥ c(min(ε₁,ε₂)) e^{φ_i(ζ)}` and `|F| ≥ C⁻¹|f_i| ≥ c' e^{φ}`.
6. *Separation.* Points of the same `Z_i`: `β ≥ δ`, N2 gives `d_S ≥ min(1, cδ)`. Different ends: N4 gives a positive lower bound of `d_S` between `funnel i σ_i` and `funnel j σ_j`. With `δ'` the least of these, the discs of radius `δ'/2` are disjoint (triangle inequality for
`hypEDist`, N5). ∎ 170 lines.

**G5 (a multiplier in the space; for `L^p`).** Let `N` be a norm on `S` and `N'_i(f) = ‖f e^{-Φ_i}‖_{L^p(m₁)}` on `D`, `m₁ = dm/(1-|ζ|²)`, `1 ≤ p < ∞`, `(Φ_i, m_i)` disc weights, `CompareNorm S i N N'_i` (M10). Then `HasFiniteMultiplier S N` (M10): for `K ⊆ S` compact there is `f` holomorphic on `S`, `N f < ∞`, `f ≠ 0` on `K`.
*Proof.* Let `a•A ≤ m_i` for all `i`, and `κ = a/8`. E9 (M08) with `s = 4κ = a/2`: `Φ_i + κ log(1-|ζ|²)` is a disc weight. Let `φ'' = Σ_i χ_i·(Φ_i + κ log(1-|ζ|²))∘ψ_i`, `χ_i` a smooth cut-off, 0 near `|ψ_i| ≤ (1+inner_i)/2`, 1 near the circle: continuous on `S`. `hasMultipliers_of_ends` gives `f`,
`|f| ≤ Ce^{φ''}`, `f ≠ 0` on `K`. In the core `f` is bounded, so its part has finite norm (`finite_of_isCompact`). In the end `i`: `N'_i(f∘ψ_i⁻¹) ≤ C‖(1-|ζ|²)^κ‖_{L^p(m₁)}` and `∫(1-|ζ|²)^{pκ-1}dm = π/(pκ) < ∞`. ∎ 60 lines.
This is step 3 of M16 (Theorem 17), with `κ` for `ε'/p`. It does not need a function `φ̃₀` on `S`. For the sup norm `lemma5` is enough. With `κ = 0` the integral diverges, so the multiplier of Lemma 5 for the weight itself is *not* in the space when `p < ∞`: a point that "mutatis mutandis" (§4 of the paper) hides.

## Interface
`exists_zpow_mul_exp`, `exists_glue`, `HasMultipliers`, `hasMultipliers_of_ends` (M16-N4), `lemma5`, G5.

## Needs
- **Forms (M01, posted).** `Form01.mulFun` (called `smul` above), `Form01.dbar` (called `dbarForm` or `∂̄`), `Form01.length`, `IsDbarSol`, `+`, `0`. To add there: finite sums and subtraction (`η + mulFun (-1) η'`); smoothness of `mulFun g (Form01.dbar θ)` on `V` when `θ` is smooth on `V` and
  `g` is smooth near the support of `∂̄θ`; `u` smooth on `V` with `IsDbarSol V u 0` is holomorphic on `V`.
- **`exists_bounded_cousin` (M02, posted)** would give G3 at once for compact `X`: `c_{i0} = L_i/sup|L_i|` on slightly smaller sets, `F = ζ^{-k_i} g_i e^{-G_i}`, `F = e^{-G_0}`. But the unit disc in `ℂ` also needs G3 (for Theorem 6 and Lemma 10 on `D_i`), and M02 assumes `X` compact. If agent A states it for
  `IsCompact (closure S)` and `HasCompactDbar S`, use it: G3 drops to about 70 lines.
- **M02.** `HasCompactDbar S.carrier` (written in M10).
The following are in M04/M03 (posted) as `hypEDist_funnel`, `hypEDist_ends`, `hypEDist_triangle`, `isCompact_core`, `exists_local_comparison`:
- **N2 (M04).** `∀ i, ∀ t ∈ Ioo inner_i 1, ∃ c > 0, ∀ x y ∈ funnel i t`: `ofReal (min 1 (c β(ψx,ψy))) ≤ hypEDist S x y`, and if `β(ψx,ψy) ≤ c` then `hypEDist S x y ≤ ofReal (c⁻¹ β(ψx,ψy))`.
- **N4 (M04).** For `i ≠ j`, `t_i, t_j`: `∃ c > 0, ∀ x ∈ funnel i t_i, ∀ y ∈ funnel j t_j, ofReal c ≤ hypEDist S x y`.
- **N5 (M03).** Symmetry, triangle inequality; `S \ ∪_i {x ∈ source_i | t_i ≤ ‖ψ_i x‖}` is contained in a compact subset of `S`.
- **N6 (M03/M04).** On a compact `K ⊆ S` and a chart, `hypDensity` is bounded above and away from 0.

## Size and risks
G1 90, G2 40, G3 170, G4 180, G5 60 (only for `p < ∞`): about **540 lines**. Main risk: smoothness of the piecewise `G` and `η` in G3 (three open sets, charts). Suggestion: prove `ContMDiffAt` pointwise by `congr_of_eventuallyEq`.

## Attack
- G1 with `a = 0` would need `log a = -∞`; excluded by `0 < a` (true: `inner_i > 0`).
- G3(a) at `β_i' ≤ |ζ| < 1` where `g_i` may vanish: the inequality is `0 = 0`; correct.
- Lower bound, 5: a zero of `f_i` with `|ω| < β_i` is not a zero of `F`; it is treated separately. This is the point where using (b) instead of (a) needs a line.
- The statement for `Z = ∅` says `|f| ≥ c e^φ` everywhere: correct, the proof covers it.
- The printed Lemma 5 is **correct**; the logarithm is the only omitted detail. Proved on paper: all, given the Needs.
