# M11 Interpolation: Proposition 7

Agent B, 2026-12-22. Nothing is proved in Lean. [S] = the statement elaborates in `scratch/bpB_Skeleton.lean`.

## Purpose
Prop. 7: a separated `Λ ⊂ S` is interpolating for `A_φ(S)` iff each `Λ ∩ A_i` is interpolating for `A_φ(A_i)`; and the form that M15 uses, with `A_{φ_i}(D_i)` instead of `A_φ(A_i)`.
The norm is a parameter, as in M10: the sup norm gives Prop. 7, `L^p` gives the statement P7p of M16, with one proof.

## Imports
M08, M10 (`IsWeightedNorm`, `HasDbarN`, `theorem6N`, D3), M09 (`lemma5`), Mathlib `Analysis/Normed/Operator/Banach`, `Analysis/Normed/Group/Completeness`. The part I1 needs only the definitions of M10: put it in a file `Norms.lean` (with these definitions), which M13 can import for its D1.

## Definitions [S]
```lean
structure IsDataNorm (Λ : Set X) (D : (X → ℂ) → ℝ≥0∞) : Prop extends IsLatticeNorm Λ (fun _ ↦ True) D where
  finite_single : ∀ l ∈ Λ, D (indicator {l} 1) < ⊤
  exists_le : ∀ l ∈ Λ, ∃ C : ℝ≥0, ∀ v, ‖v l‖ₑ ≤ C * D v
def IsInterpN (V) (N) (Λ) (D) : Prop := ∀ v : X → ℂ, D (Λ.indicator v) < ⊤ →
    ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ N (V.indicator f) < ⊤ ∧ ∀ l ∈ Λ, f l = v l
def farEnd (S) (i) (s : ℝ) : Set X := {x ∈ funnel S i (S.inner i) | s < 2 * TauCeti.hyperbolicDist 0 (S.collar i x)}
/-- Plancherel-Polya near the ends -/
def HasPP (S) (N) (Λ) (D) : Prop := ∀ i, ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ≥0, ∀ s, 2 * TauCeti.hyperbolicDist 0 (t : ℂ) ≤ s →
    ∀ u, MeasOn S.carrier u → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u (farEnd S i s) → D ((Λ ∩ farEnd S i (s + 1)).indicator u) ≤ C * N u
structure IsInterpSetting (S) (N) (Λ) (D) : Prop where
  isCompact_closure, hasFunction, blaschke        -- as in IsGoodPair
  norm : IsWeightedNorm S.carrier N
  dbar : ∃ C, HasDbarN S.carrier N C              -- theorem6N, or directly the disc estimate if S = unitDisc
  multiplier : HasFiniteMultiplier S.carrier N
  subset : Λ ⊆ S.carrier
  separated : IsUniformlySeparated S.carrier Λ
  data : IsDataNorm Λ D
  pp : HasPP S N Λ D
```
`D` is a norm on the data on the whole `Λ`; for `Λ' ⊆ Λ` the norm of the data is `D(1_{Λ'}v)`. Sup norm: `D = supNorm Λ φ`; `IsInterpN V (supNorm V φ) Λ (supNorm Λ φ) ↔ IsInterpolating V φ Λ` [S].
`L^p`: `D v = ‖v e^{-φ/p}‖_{ℓ^p(Λ)}` on `S`, and `‖v e^{-Φ_i}‖_{L^p(cnt1 Λ_i)}` (M13) in `D_i`.
For `V = funnel S i t` the norm is `N(1_V ·)`; it is an `IsWeightedNorm V` if `N` is one on `S` (each field restricts; 15 lines).

## Statements [S]
```lean
theorem proposition7N (h : IsInterpSetting S N Λ D) (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) :
    IsInterpN S.carrier N Λ D ↔ ∀ i, IsInterpN (funnel S i (t i)) N (Λ ∩ funnel S i (t i)) D
theorem interpN_iff_disc (h : IsInterpSetting S N Λ D) (t) (ht)
    (h' : ∀ i, IsInterpSetting (unitDisc (S.inner i) (S.inner_mem i)) (N' i) (S.collar i '' (Λ ∩ funnel S i (t i))) (D' i))
    (hN : ∀ i, CompareNorm S i N (N' i)) (hD : ∀ i, …the same comparison for D, D' i…) :
    IsInterpN S.carrier N Λ D ↔ ∀ i, IsInterpN (ball 0 1) (N' i) (S.collar i '' (Λ ∩ funnel S i (t i))) (D' i)
theorem proposition7 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) :
    IsInterpolating S.carrier φ Λ ↔ ∀ i, IsInterpolating (funnel S i (t i)) φ (Λ ∩ funnel S i (t i))
theorem interpolating_iff_disc (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ) (μ' : Fin S.numEnds → Measure ℂ)
    (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsInterpolating S.carrier φ Λ ↔ ∀ i, IsInterpolating (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ funnel S i (t i)))
```

## Lemmas
Notation: `τ(x) = 2 artanh |ψ_i x|` on the end `i`; `C₆` the constant of `HasDbarN`; `n = numEnds`; `|v|_{Λ'} = D(1_{Λ'}v)`.

**I1 (constant of interpolation) [S].** `V` open, `IsWeightedNorm V N`, `IsDataNorm Λ₀ D`, `Λ ⊆ Λ₀ ∩ V`, `IsInterpN V N Λ D`. Then `∃ K, ∀ v, D(1_Λ v) < ∞ → ∃ f` holomorphic on `V`, `f = v` on `Λ`, `N(1_V f) ≤ K D(1_Λ v)`.
*Proof.* `E` = the functions `f : X → ℂ`, 0 off `V`, holomorphic on `V`, `N f < ∞`: a vector space, with norm `(N f).toReal` (definite by `exists_le` with `K = {x}`; `NormedAddCommGroup.ofCore`).
*Complete* (`NormedAddCommGroup.completeSpace_of_summable_imp_tendsto`): if `ΣN(h_n) < ∞`, `exists_le` gives uniform convergence of `Σh_n` on compacts, the sum `f` is holomorphic (`TendstoLocallyUniformlyOn.differentiableOn` in charts), and by `fatou` `N(f - Σ_{k<n}h_k) ≤ Σ_{k≥n}N(h_k) → 0`.
`Y` = the `v`, 0 off `Λ`, `D v < ∞`; complete in the same way (pointwise convergence is enough). `W = {(f,v) ∈ E × Y : f = v on Λ}` is closed (the evaluations are continuous on `E` and on `Y`), so complete. The projection `W → Y` is linear, bounded, onto by hypothesis: `ContinuousLinearMap.exists_preimage_norm_le`. ∎ 170 lines.
(With `W` no bound of the restriction `E → Y` is needed.) This is M15-L3 (sup norm) and **also M13-D1** (`N = ‖·e^{-φ}‖_{L^p(dm1)}`, `D = ‖·e^{-φ}‖_{L^p(cnt1)}`): write it once, here.

**I2 (approximate interpolation is enough).** `V, N, D, Λ` as in I1, without the interpolation. If there is `M` such that for each `v` with `|v|_Λ < ∞` there is `h` holomorphic on `V`, `N(1_V h) ≤ M|v|_Λ`, `|v - h|_Λ ≤ ½|v|_Λ`, then `IsInterpN V N Λ D`.
*Proof.* `v₀ = v`, `v_{n+1} = v_n - h_n`, `|v_n|_Λ ≤ 2^{-n}|v|_Λ`, `N(h_n) ≤ M2^{-n}|v|_Λ`. `f = Σh_n` in `E`, `N f ≤ 2M|v|_Λ`. On `Λ`: `v - Σ_{k<n}h_k = v_n → 0` by `exists_le` of `D`, so `f = v`. ∎ 45 lines. This is "reiterate the procedure ... with a convergent series".

**I3 (step (i)).** Assume the right side of `proposition7N`. There is `T ≥ 1` such that `Λ^T = Λ ∩ ∪_i farEnd i (τ_i + T + 1)`, `τ_i = 2 artanh t_i`, satisfies `IsInterpN S N Λ^T D`.
*Proof.* `K` from I1, a common constant for all `i`; `k` from N1 for the `t_i`; `ℓ` from D3 of M10; `C_P` from `HasPP` for the `t_i`. `T = max(1, n²C_PC₆Kℓk)`. We check I2 with `M = nK + 1`. Let `|v|_{Λ^T} = 1` (or any finite value, by homogeneity); replace `v` by `1_{Λ^T}v`.
1. `f_i` holomorphic on `funnel i t_i`, `f_i = v` on `Λ ∩ funnel i t_i`, `N(1 f_i) ≤ K`.
2. `χ_i` = cut-off of D3 with `s = τ_i` and thickness `T`. `p = Σ_i χ_i f_i`, smooth on `S`. By D3, pointwise, `len ∂̄p ≤ (ℓk/(2T)) Σ_i 1_{funnel}|f_i|`; so `N(len ∂̄p) ≤ ℓk nK/(2T)`.
3. `u` with `∂̄u = ∂̄p`, `N(u) ≤ C₆ℓknK/(2T)`. `h = p - u` is holomorphic on `S`, `N(h) ≤ nK + 1`.
4. On `farEnd i (τ_i+T)`: `χ_i = 1`, `p = f_i`, so `u = f_i - h` is holomorphic there. `HasPP` with `s = τ_i + T`: `|u|_{Λ ∩ farEnd i (s+1)} ≤ C_PN(u)`. On `Λ^T`, `v - h = f_i - h = u`; sum over `i`: `|v-h|_{Λ^T} ≤ nC_PC₆ℓknK/(2T) ≤ ½`. ∎ 95 lines.
*Compared with the paper.* The paper first corrects inside the funnel, to get a function small near the inner curve, and then cuts off a second time. Since Theorem 6 is a statement on `S`, the first correction is already global and the second cut-off is not needed (M16, P7p, proposes the same). The paper has `h = u - fχ`; it must be `fχ - u`,
otherwise `h ≈ -v` on `Λ`; and `g`, `h` are interchanged in "we finally get a function g such that h(λ) = v_λ". Both are slips, without consequences.

**I4 (step (ii), one point).** `IsInterpSetting S N Λ D`, `Λ' ⊆ Λ`, `λ ∈ Λ \ Λ'`, `IsInterpN S N Λ' D`. Then `IsInterpN S N (Λ' ∪ {λ}) D`.
*Proof.* 0. `D(1_Λ g) < ∞` for `g` holomorphic on `S`, `N g < ∞`: `HasPP` at the ends, and `finite_single` for the other points of `Λ`, finitely many by I5. 1. `F₀` from `HasFiniteMultiplier` with `K = {λ}`: `N(F₀) < ∞`, `F₀(λ) ≠ 0`. 2. `h_λ` from `HasBlaschke`: bounded, `h_λ(λ) = 0`, `|h_λ| ≥ c` on `Λ'` (separation).
3. `v = F₀/h_λ` on `Λ'`: `|v|_{Λ'} ≤ c⁻¹|F₀|_Λ < ∞`. Let `f₁` be holomorphic on `S`, `N f₁ < ∞`, `f₁ = v` on `Λ'`. 4. `G = F₀ - h_λf₁`: `N G < ∞`, `G = 0` on `Λ'`,
`G(λ) = F₀(λ) ≠ 0`. 5. For data `w` on `Λ' ∪ {λ}`: `f` with `f = w` on `Λ'`; `f + ((w(λ)-f(λ))/G(λ))·G`. ∎ 80 lines. The paper: "it is immediate to build functions such that `f|_Λ ≡ 0` and `f(λ) ≠ 0`". Here is where Prop. 4 is used; only the three properties in `HasBlaschke` count.

**I5 (finiteness).** `Λ` uniformly separated, `K ⊆ S` compact: `(Λ ∩ K).Finite`. *Proof.* `ε` of the separation. The sets `hypDisc S x (ε/2)`, `x ∈ K`, are neighbourhoods (N5'), finitely many cover `K`, each contains at most one point of `Λ` (if `l, l'` are in `hypDisc S x (ε/2)`, then `x ∈ D(l,ε) ∩ D(l',ε)`). ∎ 25 lines.

## Proof of `proposition7N`
(→) Data `v` on `Λ ∩ funnel` of finite norm: extend by 0 to `Λ` (same norm), interpolate on `S`, restrict (`MDifferentiableOn.mono`, `mono` of `N`).
(←) `Λ^T` from I3. `Λ \ Λ^T` is contained in a compact subset of `S` (N5); so finite (I5). Add its points one by one (`Set.Finite.induction_on`), I4. ∎ 50 lines.

## Proof of `interpN_iff_disc`
Fix `i`, `t = t_i`, `Λ_i = ψ_i(Λ ∩ funnel S i t)`, `P = unitDisc (inner_i)`, whose funnel `{t < |ζ| < 1}` is `ψ_i(funnel S i t)`.
1. `IsInterpN (funnel S i t) N (Λ ∩ funnel S i t) D ↔ IsInterpN (funnel P 0 t) (N' i) Λ_i (D' i)`: compose with `ψ_i`, `ψ_i.symm` (holomorphic, `ψ_i` in the maximal atlas), `hN` and `hD`.
2. `proposition7N` for `P, N' i, Λ_i, D' i`: `Λ_i ∩ funnel P 0 t = Λ_i`; so (1) is equivalent to `IsInterpN (ball 0 1) (N' i) Λ_i (D' i)`. Combine with `proposition7N` for `S`. ∎ 80 lines.

## The sup norm: `proposition7`, `interpolating_iff_disc`
`IsInterpSetting S (supNorm S φ) Λ (supNorm Λ φ)` from `IsGoodPair`: `isWeightedNorm_supNorm`, `theorem6`, `lemma5`; `IsDataNorm`: immediate; `HasPP` with `C = 1`, as `Λ ⊆ S`. For the discs: `isGoodPair_unitDisc`, and `Λ_i` is uniformly separated in `D`: if `hypEDist S l l' ≥ δ`, then `β ≥ min(c, cδ)` by N2.
`hN`, `hD`: factor `e^C`, `|φ'_i∘ψ_i - φ| ≤ C` on `funnel i t` (`abs_sub_le`). ∎ 70 lines.

## The `L^p` norm (for M16; file `LpNorm.lean`)
`IsInterpSetting` for `N = ‖· e^{-φ/p}‖_{L^p(A)}`, `D = ‖· e^{-φ/p}‖_{ℓ^p(Λ)}`, and in `D_i` for `N'_i = ‖· e^{-Φ_i}‖_{L^p(m₁)}`, `D'_i = ‖· e^{-Φ_i}‖_{L^p(cnt1 Λ_i)}`, `1 ≤ p < ∞`:
- `norm`, `dbar`, `multiplier`: M10 D6 and M09 G5; for `D_i`, `dbar` is D6(c) and does not use `theorem6N`. `data`: `Λ` is countable; `eLpNorm` for a weighted counting measure; every function is a.e. measurable for it. 40 lines.
- `hD`: `|v|^pe^{-φ(λ)} ≃ |v|^pe^{-pΦ_i}(1-|ζ|²)` at `ζ = ψ_i λ`. 15 lines.
- `pp`: M13-D2 and the bound after it, **in the local form**: `(1-|λ|²)^{1/p}|u(λ)|e^{-Φ(λ)} ≤ C_D‖u e^{-Φ}1_{D(λ,1/2)}‖_{L^p(m₁)}` for `u` holomorphic *only on `D(λ,1/2)`*. If `τ(λ) > s+1` then `D(λ,1/2) ⊆ {τ > s}`, as `τ = dd 0 ·`. Sum over `λ`, each point in at most `P(δ,1/2)` discs. On `S`: `CompareNorm` and `hD`. 50 lines.
 Its proof in M13 uses `f` only on `D(λ,1/2)`: state it there with this hypothesis.
**P7p = `interpN_iff_disc`** with these instances; `IsInterpolatingLp.insert` of M16 is I4.

## Interface
`IsInterpN.exists_const` (I1; for M15-L3 and M13-D1), `proposition7N`, `interpN_iff_disc` (P7p of M16), `proposition7`, `interpolating_iff_disc` (this is N2 of M15, with `t_i = s₀` for all `i`), I4, I5.

## Needs
N1, N2, N5 as in M08, M09; **N5' (M03):** `hypDisc V x ε ∈ 𝓝 x` for `x ∈ V`, `V` open, `ε > 0`; symmetry and triangle inequality. For `L^p`: M13-D2 in the local form.

## Size and risks
I1, I2 215; I3-I5 200; `proposition7N`, `interpN_iff_disc` 130; definitions 40; sup norm 70: about **655 lines** for Theorem 1; it was 530 with the sup norm only. `L^p`: **105 lines** more. The functional-analytic part I1 is the longest. Risk: low.
Balance for Theorem 16. With M07 D2' (10), M08 E9 and E10 (95), M09 G5 (60), M10 D6 (330) and these 105, modules M07-M11 pay about 600 lines. They replace in M16 the proofs of Theorem 17 (350) and P7p (450), in M02 the estimate N5 (150), and in M13 D1 (about 150).

## Attack
- *A funnel without points of `Λ`:* interpolation is trivial, `f_i = 0`. *`Λ` finite or empty:* I4 from `∅`, which is interpolating (`f = 0`).
- *Constant `K` of the smaller set:* the data on `Λ ∩ funnel` are extended by 0; no new constant.
- *Separation is needed only for `←`* (finiteness and I4). For `→` it is free.
- *Does the statement depend on the thresholds `t_i`?* It holds for every choice, so the right side does not depend on them.
- *Is T allowed to depend on `K`?* Yes, `K` is fixed first (I1 for the whole `Λ ∩ funnel i t_i`). `C_P` does not depend on `s`, hence not on `T`: this is why `HasPP` has `∃ C` before `∀ s`.
- *In I3, is `u` holomorphic near `Λ^T`?* Only where `χ_i = 1`; hence the margin `+1` in `Λ^T`. For the sup norm it is not needed, but it does no harm.
- *`p < ∞`: data of finite norm are not bounded by `N e^φ` uniformly near the circle:* never used.
- Prop. 7 as printed is **true**. Proved on paper: everything, given the Needs.
