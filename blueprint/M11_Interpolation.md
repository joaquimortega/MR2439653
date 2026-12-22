# M11 Interpolation: Proposition 7

Agent B, 2026-12-22. Nothing is proved in Lean. [S] = the statement elaborates in `scratch/bpB_Skeleton.lean`.

## Purpose
Prop. 7: a separated `Λ ⊂ S` is interpolating for `A_φ(S)` iff each `Λ ∩ A_i` is interpolating for `A_φ(A_i)`; and the form that M15 uses, with `A_{φ_i}(D_i)` instead of `A_φ(A_i)`.

## Imports
M08, M10 (`IsGoodPair`, `theorem6`, D2, D3), M09 (`lemma5`), Mathlib `Analysis/Normed/Operator/Banach`, `Topology/ContinuousMap/Bounded`.

## Statements [S]
```lean
theorem proposition7 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) :
    IsInterpolating S.carrier φ Λ ↔ ∀ i, IsInterpolating (funnel S i (t i)) φ (Λ ∩ funnel S i (t i))
theorem interpolating_iff_disc (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ) (μ' : Fin S.numEnds → Measure ℂ)
    (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsInterpolating S.carrier φ Λ ↔ ∀ i, IsInterpolating (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ funnel S i (t i)))
```

## Lemmas
Notation: `‖f‖_V = supNorm V φ f`; `τ(x) = 2 artanh |ψ_i x|` on the funnel `i`; `C₆` the constant of Theorem 6.

**I1 (constant of interpolation).** `V` open, φ continuous on `V`, `Λ ⊆ V`, `IsInterpolating V φ Λ`. Then `∃ K ≥ 1, ∀ v, ∀ N ≥ 0, (∀ l ∈ Λ, ‖v l‖ ≤ N e^{φ l}) → ∃ f` holomorphic on `V`, `f = v` on `Λ`, `‖f x‖ ≤ K N e^{φ x}` on `V`.
*Proof.* `E` = the `g` in `V →ᵇ ℂ` such that `g e^φ` is holomorphic on `V`: a linear subspace, closed because a uniform limit of `g_n` gives a locally uniform limit of `g_n e^φ` (φ locally bounded), holomorphic in charts (`TendstoLocallyUniformlyOn.differentiableOn`); so complete.
`Y = Λ →ᵇ ℂ` with the discrete topology on `Λ`. `R : E → Y`, `R g = g|_Λ`, linear, norm `≤ 1`, surjective by hypothesis. `ContinuousLinearMap.exists_preimage_norm_le`. ∎ 150 lines. This is M15-L3: write it once, here.

**I2 (approximate interpolation is enough).** `V, φ, Λ` as in I1 (without the hypothesis of interpolation). If there is `M` such that for each `v` with `|v| ≤ N e^φ` on `Λ` there is `h` holomorphic on `V`, `|h| ≤ M N e^φ` on `V`, `|v - h| ≤ ½N e^φ` on `Λ`, then `IsInterpolating V φ Λ`.
*Proof.* `v₀ = v`, `v_{n+1} = v_n - h_n`, `|v_n| ≤ 2^{-n}N e^φ`, `|h_n| ≤ M2^{-n}N e^φ`. `f = Σ h_n` converges in `E` (complete), `|f| ≤ 2MN e^φ`, and `f = v` on `Λ` by telescoping. ∎ 45 lines. This is "reiterate the procedure ... with a convergent series".

**I3 (step (i)).** Assume the right side of `proposition7`. There is `T ≥ 1` such that
`Λ^T = {λ ∈ Λ : ∃ i, λ ∈ funnel i t_i, τ(λ) ≥ τ_i + T}`, `τ_i = 2 artanh t_i`, is interpolating for `A_φ(S)`.
*Proof.* `K` from I1, a common constant for all `i`; `k` from N1 for the `t_i`; `ℓ` from D3. `T = max(1, C₆ K ℓ k)`. We check I2 with `M = K + 1`. Let `|v| ≤ N e^φ` on `Λ^T`; extend by 0 to `Λ`.
1. `f_i` holomorphic on `funnel i t_i`, `f_i = v` on `Λ ∩ funnel i t_i`, `|f_i| ≤ K N e^φ`.
2. `χ_i` = cut-off of D3 with `s = τ_i` and thickness `T`. `p = Σ_i χ_i f_i`, smooth on `S`. By D3 `dbarLen S p ≤ (ℓk/(2T)) K N e^φ` (disjoint supports).
3. Theorem 6 in the form D2: `h` holomorphic on `S` with `|h - p| ≤ C₆ ℓ k K N/(2T) e^φ ≤ ½N e^φ`. So `|h| ≤ (K + ½)N e^φ`.
4. On `Λ^T`: `χ_i = 1`, `p = v`; so `|v - h| ≤ ½N e^φ`. ∎ 80 lines.
*Compared with the paper.* The paper first corrects inside the funnel, to get a function small near the inner curve, and then cuts off a second time. Since Theorem 6 is a statement on `S`, the first correction is already global and the second cut-off is not needed. The paper has `h = u - fχ`; it must be `fχ - u`,
otherwise `h ≈ -v` on `Λ`; and `g`, `h` are interchanged in "we finally get a function g such that h(λ) = v_λ". Both are slips, without consequences.

**I4 (step (ii), one point).** `Λ' ⊆ S` interpolating for `A_φ(S)`, `λ ∈ S`, and `ε > 0` with `ofReal ε ≤ hypEDist S λ l` for all `l ∈ Λ'`. Then `Λ' ∪ {λ}` is interpolating.
*Proof.* 1. `F₀` from Lemma 5 with `K = {λ}`: `|F₀| ≤ C₄e^φ`, `F₀(λ) ≠ 0`. 2. `h_λ` from `HasBlaschke`: bounded by `M`, `h_λ(λ) = 0`, `|h_λ| ≥ c` on `Λ'`. 3. `v = F₀/h_λ` on `Λ'`: `|v| ≤ (C₄/c)e^φ`. Let `f₁ ∈ A_φ(S)`, `f₁ = v` on `Λ'`. 4. `G = F₀ - h_λf₁ ∈ A_φ(S)`, `G = 0` on `Λ'`,
`G(λ) = F₀(λ) ≠ 0`. 5. For data `w` on `Λ' ∪ {λ}`: `f ∈ A_φ(S)` with `f = w` on `Λ'`; `f + ((w(λ)-f(λ))/G(λ))·G`. ∎ 60 lines. The paper: "it is immediate to build functions such that `f|_Λ ≡ 0` and `f(λ) ≠ 0`". Here is where Prop. 4 is used; only the three properties in `HasBlaschke` count.

**I5 (finiteness).** `Λ` uniformly separated, `K ⊆ S` compact: `(Λ ∩ K).Finite`. *Proof.* `ε` of the separation. The sets `hypDisc S x (ε/2)`, `x ∈ K`, are neighbourhoods (N5'), finitely many cover `K`, each contains at most one point of `Λ` (if `l, l'` are in `hypDisc S x (ε/2)`, then `x ∈ D(l,ε) ∩ D(l',ε)`). ∎ 25 lines.

## Proof of `proposition7`
(→) Data `v` on `Λ ∩ funnel` of finite norm: extend by 0 to `Λ` (same norm), interpolate on `S`, restrict (`MDifferentiableOn.mono`, `supNorm` monotone in the set).
(←) `Λ^T` from I3. `Λ \ Λ^T` lies in `{x ∈ S : no i has τ_i-coordinate ≥ τ_i+T}`, contained in a compact subset of `S` (N5); so finite (I5). Add its points one by one (`Set.Finite.induction_on`), I4 with `ε` the constant of separation (M15-L1). ∎ 50 lines.

## Proof of `interpolating_iff_disc`
Fix `i`, `t = t_i`, `Λ_i = ψ_i(Λ ∩ funnel S i t)`, `P = unitDisc (inner_i)`, whose funnel `{t < |ζ| < 1}` is `ψ_i(funnel S i t)`.
1. `IsInterpolating (funnel S i t) φ (Λ ∩ funnel S i t) ↔ IsInterpolating (funnel P 0 t) φ'_i Λ_i`: compose with `ψ_i`, `ψ_i.symm` (holomorphic, `ψ_i` in the maximal atlas), and `|φ'_i∘ψ_i - φ| ≤ C` (`supNorm_le_of_abs_sub_le`).
2. `Λ_i` is uniformly separated in `D`: if `hypEDist S l l' ≥ δ`, then `β ≥ min(c, cδ)` by N2.
3. `proposition7` for `P, φ'_i, Λ_i`, valid by `isGoodPair_unitDisc`: `Λ_i ∩ funnel P 0 t = Λ_i`; so (1) is equivalent to `IsInterpolating (ball 0 1) φ'_i Λ_i`. Combine with `proposition7` for `S`. ∎ 90 lines.

## Interface
`exists_interpolation_const` (I1), `proposition7`, `interpolating_iff_disc` (this is N2 of M15), I4, I5.

## Needs
N1, N2, N5 as in M08, M09; **N5' (M03):** `hypDisc V x ε ∈ 𝓝 x` for `x ∈ V`, `V` open, `ε > 0`; symmetry and triangle inequality.

## Size and risks
About **530 lines**; the functional-analytic part I1 is the longest. Risk: low.
`L^p`: M16 (P7p) proposes one gluing valid for `1 ≤ p ≤ ∞`, essentially I3 with Theorem 17. If M10 is written for all `p`, write I1-I4 with the norm as a parameter.

## Attack
- *A funnel without points of `Λ`:* interpolation is trivial, `f_i = 0`. *`Λ` finite or empty:* I4 from `∅`, which is interpolating (`f = 0`).
- *Constant `K` of the smaller set:* the data on `Λ ∩ funnel` are extended by 0; no new constant.
- *Separation is needed only for `←`* (finiteness and I4). For `→` it is free.
- *Does the statement depend on the thresholds `t_i`?* It holds for every choice, so the right side does not depend on them.
- *Is T allowed to depend on `K`?* Yes, `K` is fixed first (I1 for the whole `Λ ∩ funnel i t_i`).
- Prop. 7 as printed is **true**. Proved on paper: everything, given the Needs.
