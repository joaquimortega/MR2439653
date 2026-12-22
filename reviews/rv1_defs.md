# rv1: review of FiniteRiemannSurfaces/Defs.lean (definitions, Theorem 1)

Compared with the rendered pages of literature/2008BLMS.pdf (all 11). The factor 1/π was computed before opening STATE.md or the handover.
Labels: **[Lean]** compiled in `scratch/Rv1Check.lean`; **[hand]** proved on paper; **[known]** relies on a published theorem not checked here; **[suspect]** not proved.

## Verdict
- No definition is wrong, and I found no counterexample to Theorem 1 when `X` is a compact connected Hausdorff Riemann surface with its Borel σ-algebra.
- One thing must change before the statement is frozen: F1. The `Prop`s `Theorem1A` and `Theorem1B` do not contain those hypotheses, and `Theorem1B (X := ℂ)` is false.
- (1.1) as printed does miss a factor 1/π, and the Lean correction is the right one.
- I did not prove Theorem 1. Its truth in the disc is [known] ([1, 9, 14] of the paper).

## F1. SHOULD FIX (blocker for a frozen statement): the hypotheses on X are dropped from Theorem1A / Theorem1B
**[Lean]** The `variable` line `[IsManifold ..] [CompactSpace X] [T2Space X] [ConnectedSpace X] [BorelSpace X]` has no effect on a `def` that does not use the instances. `#check` gives

    @Theorem1B : {X : Type} → [TopologicalSpace X] → [ChartedSpace ℂ X] → [MeasurableSpace X] → Prop

and `Theorem1B (X := ℂ)` is accepted. `FiniteSurface X` does not ask for compactness either, although its docstring says "compact Riemann surface".

**Counterexample [hand]: `Theorem1B (X := ℂ)` is false.**
- Surface: `S = {|z| > 1}`, one collar `ζ = 1/z` on `{1/2 < |z| < 2}`, `inner = 1/2`. All fields of `FiniteSurface ℂ` hold. `S` is a punctured disc, which is not finite in the sense of Definition 2.
- Weight: work in `ζ = 1/z`, `0 < |ζ| < 1`. The hyperbolic density is `1/(|ζ| log(1/|ζ|))`. Take `φ = -log log(1/|ζ|)`; then `Δφ = 1/(|ζ|² log²(1/|ζ|))`, so the hyperbolic Laplacian is exactly 1.
- `E = {1/2 ≤ |ζ| < 1}` is sampling. If `|f| ≤ C/log(1/|ζ|)`, then `f` extends with `f(0) = 0`. The maximum principle for `f/ζ` gives, for `|ζ| < 1/2`, `|f|e^{-φ} ≤ 2|ζ| log(1/|ζ|) max_{|ζ|=1/2}|f| ≤ C' sup_E |f|e^{-φ}`.
- For every `Λ ⊆ E` the lower density is 0. The distance from `ζ` to `E` is at least `log(log(1/|ζ|)/log 2) → ∞` as `ζ → 0`. So for each `r` some `D(z,r)` misses `Λ`, the numerator is 0 there, and the infimum is 0.
- Hence the left side is true and the right side false.

A theorem `theorem main : Theorem1B (X := X)` in the same section would pick up the instances, so the final result can still be correct. But the `Prop` alone does not say what its docstring says.

**Correction** (compiled for B as `Theorem1B'`; `#check` shows that all binders are kept):

    def Theorem1B (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
        [CompactSpace X] [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] : Prop := ...

The same for `Theorem1A`. Better still, state the final theorems directly, without a `def ... : Prop`.

## F2. SHOULD FIX (documentation): record the erratum for (1.1)
The Lean formula is right. The printed one makes Theorem 1 false.

**Calculation [hand; also checked numerically at r = 1, 3, 8].** In the disc let `ρ = tanh(r/2)`, `g_r(0,w) = log(ρ/|w|)`, `φ = n log 1/(1-|z|²)`.
- `i∂∂̄φ = φ_{zz̄} i dz∧dz̄ = 2φ_{zz̄} dm = ½Δφ dm`, and `Δφ = 4n/(1-|z|²)²`.
- `∫ g_r i∂∂̄φ = 4πn ∫₀^ρ log(ρ/t) t/(1-t²)² dt = πn log 1/(1-ρ²)`.
- `(1/2π) ∫ g_r Δφ dm = n log 1/(1-ρ²)`. This is the Lean denominator.
- Seip's critical growth of `Σ g_r` is `n log 1/(1-ρ)`, up to O(1). So the critical value is 1 in Lean and 1/π in print.

**Second check, on any surface.** If `|f| ≃ e^φ` as in Lemma 5, then `Δ log|f| = 2πΣδ_λ`. The zero set is critical, and `Σ g_r / ((1/2π)∫ g_r Δφ) → 1`.

**The convention for g does not matter.** Multiplying `g` by a constant leaves the ratio unchanged, so no normalization of the Green function removes the factor.

**Counterexample to the printed (A) [known: Seip].** In the disc take the lattice `a^m(bk+i)` with `2π/(b log a) = 2n`. It is separated and its printed density is 2/π < 1, but it is not interpolating, since the true density is 2.

Action: no change in Lean. State the erratum with this calculation in the notes and in fixed/. "Missing" is right: `(i/π)∂∂̄φ = Δφ/(2π)`.

## F3. SHOULD FIX (recommended): no sanity lemma supports the definitions
Three definitions are infima or suprema over functions `ℂ → X` or `X → ℝ`. Errors there compile silently. Suggested lemmas, all true by the hand checks below:
- `hypEDist (ball 0 1) a b = ofReal (2 artanh |(a-b)/(1-āb)|)` for `X = ℂ`;
- `hypDensity (ball 0 1) (refl) ζ = ofReal (2/(1-|ζ|²))`;
- `green (ball 0 ρ) 0 w = log(ρ/|w|)` for `0 < |w| < ρ`;
- `green V z z = 0`, the junk value, to be documented.

## Remarks (no change needed)
- **R1. Value at the pole.** The family does not restrict `v z`, so the real supremum at `w = z` is over an unbounded set and `green V z z = 0`, not `+∞`. Harmless: `μ` has no atoms in `S` (`μ ≤ C•A`), and the sum has `d > 1/2`. Add it to the docstring.
- **R2. X need not be the double.** `S` may lie in any compact `X`. This gives the same surfaces: every bordered surface lies in its double, and conversely `S ∪ frontier S` is a bordered compact surface. Correct the header ("inside its compact double").
- **R3. Analytic versus smooth boundary.** The paper has a smooth border. The bordered surface has a complex structure up to the border, so the border is analytic in the double. All the notions in Theorem 1 are conformally invariant, so nothing is lost.
- **R4. φ is continuous** in `IsWeight`; the paper only says subharmonic. With bounded Laplacian φ has a continuous representative, so this is equivalent.
- **R5. μ is a separate variable** but is determined by φ (`IsSubharmonicWeight.measure_unique` in each chart, and `μ Sᶜ = 0`).
- **R6. Without BorelSpace** `Measure.map e` may be the junk value 0 and the hypotheses fail. F1 settles this.
- **R7. `perronFamily` and `IsSubharmonicOn` need V open.** `S` and `hypDisc S z r` are open. Say so in the docstrings.
- **R8. `X : Type`** (universe 0). Harmless.

## Definition by definition
| Lean | Result |
|---|---|
| `FiniteSurface` | Definition 2 [hand]. Disc: sphere, one collar, included. Any genus: included. Punctures: excluded when `X` is compact, because the frontier is only circles. Closed surfaces: excluded by `numEnds_pos`. Surface on both sides of a curve: excluded by `mem_carrier_iff`. |
| `discDist`, `hypEDist` | Curvature -1 [hand]. `artanh` is evaluated in [0,1), so no junk. `p = q` gives 0 (`n = 0`) **[Lean]**, also for `p ∉ V`; harmless because `z, λ ∈ S` and `hypDisc` asks `w ∈ V`. |
| `hypDensity` | `2/(1-|ζ|²)` in the disc [hand]. Derivative 0 gives `2/0 = ∞`, harmless in an infimum. Needs `p ∈ e.source`, true where it is used. |
| `IsSubharmonicOn` | Equivalent to subharmonic for continuous u on open U [hand]: the maximum principle for `u - h` uses the submean inequality only at one point, in any chart. So `chartAt` does not matter. |
| `perronFamily`, `green` | See below. The condition at the pole changes by O(1) with the chart, so it is independent of it. The family contains 0 and is bounded above off the pole, so the real supremum is not junk there. |
| `IsWeight` | Standard Laplacian `∂xx+∂yy`, `Δ log|z| = 2πδ` (toolkit source). `Δφ dm` is invariant under holomorphic changes of chart. Finiteness is asked only on compact subsets of the chart part of `S`, so infinite mass at the boundary is allowed and the hypothesis is not vacuous. |
| `HasBoundedLaplacian` | The paper's condition: `4e^{-2ν}φ_{zz̄} = e^{-2ν}Δφ`, `e^ν = hypDensity`. Independent of charts. |
| `supNorm`, `MemA`, `IsInterpolating`, `IsSampling` | Correct. Only values on `S`, `Λ`, `E` enter. Empty set: norm 0. |
| `IsUniformlySeparated` | The paper's definition. The discs are not empty, since `d(λ,λ) = 0`. |
| `densityRatio` | (1.1) with the factor of F2. For `r > 0` the denominator is positive (`c > 0`) and finite (`D(z,r)` is relatively compact in `S`), so 0/0 and ∞ do not occur. |
| `upperDensity`, `lowerDensity` | limsup/liminf at `atTop` in real `r`: small `r` is irrelevant. |

**Types [Lean, `pp.numericTypes`].** `1/2` is real division inside `ofReal` (not 0). `2` is ℝ in `2 * artanh` and `2 * π`, ℝ≥0∞ in `2 / ofReal ..`. `r : ℝ` in both limits. The smoothness index is `1 : WithTop ℕ∞` over ℂ, so holomorphic. No wrong type found.

## Questions asked
**Green function when D(z,r) is not simply connected: yes [hand].** `V = D(z,r)` is open, connected and relatively compact in `S`.
- Upper bound: `v ≤ (1+ε) g_V` for each `v` in the family, by the maximum principle.
- Lower bound: take regular `V_k ↑ V` with closure in `V`; `g_{V_k}`, extended by 0, is in the family and increases to `g_V`.
- No simple connectivity or boundary regularity is used. If `V` omits an isolated point (possible at a local maximum of `d(z,·)`), that point is removable and `g_V` does not change.

**Finite or empty Λ: true.**
- `Λ = ∅`: `D⁺ = 0` **[Lean]**; interpolating trivially.
- `Λ` finite: `D⁺ = 0` [hand]. The numerator is bounded because `g_r ≤ g_S` is bounded for `d > 1/2`. The denominator tends to ∞ uniformly in `z`: comparing with the universal cover, `∫ g_r dA ≥ ∫_{B_r} g dA = 2π log cosh²(r/2)`. Interpolation is the finite case of Proposition 7.
- (B) with `E` finite or empty: both sides false, given that `A_φ(S)` is infinite-dimensional (from Lemma 5).

**The sup and inf run over all z ∈ S, also the compact core: harmless [hand, sketch].** The paper only says that the condition matters near the boundary. Let `G = g_r(z,·)`, extended by 0. Its Laplacian is `-2πδ_z + ω` with `ω` of mass 2π. Average `G` over discs of fixed radius `R`:
- for separated Λ the total error from `δ_z` and `ω` is `O_R(1)`;
- the compact core contributes `O_R(1)`, since `∫_K g_S(z,·)dA` is bounded in `z`;
- `∫ G dμ → ∞` uniformly in `z`.

So the densities over all of `S` equal those near the boundary. The paper omits this step; the formal proof will need it. The same estimate shows that the cut-off 1/2 does not matter.

**Annulus `{e^{-R} < |z| < e^R}` [hand; numerical check].**
- Density `(π/2R)/(|z| cos(π log|z|/2R))`; curvature -1.
- The core geodesic has length `π²/R`, which is the paper's `R = π²/Length(γ)` (p. 879). So the paper uses curvature -1, as Lean does.
- `φ = n log 1/cos(π log|z|/2R)` has hyperbolic Laplacian exactly `n`; the critical density in Lean is 1.

## Not proved
- The disc theorem in sup norm (both directions) [known], and the transfer to `S`.
- The counterexample in F1 is proved on paper, not in Lean.
- [suspect] `hypDensity` is continuous, hence measurable, on `S`: true by uniformization, but it will need a proof when `withDensity` is used.
