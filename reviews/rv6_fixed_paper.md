# rv6: referee report on the corrected paper (`fixed/finite_riemann_surfaces_fixed_red.tex`)

Read: the published PDF (text, and p. 880 as an image), all of the red TeX, `Final.lean`, `Defs.lean` and the definitions they use, NOTEBOOK.md (after forming my own view), and parts of blueprint M12, M14 and of rv1, rv3, rv5.
`[hand]` = proved by me on paper; `[num]` = checked numerically; `[src]` = read in a file. Line numbers are those of the red TeX. Numbering of the paper: Theorem 16 = L^p interpolation, Theorem 17 = L^p dbar.
No project file was changed except this one. The replacements A1-A6 were compiled together in a scratch copy (no errors; still 12 pages, the published paper has 11).

## Verdict
No red change states a false theorem. The new proof of the converse of Theorem 9 is **correct**, but it can be replaced by a much shorter one (B1).
Six places need action: two red passages are imprecise or incomplete (A1, A2), one corrected statement still lacks a hypothesis (A3), and three problems of the published text were not touched (A4-A6).

---
## A. Needs action

### A1. Theorem 17, last red sentence (l. 738): the choice of `φ₀` is missing. Sure.
"`e^{-(1+ε')φ₀}` is integrable with respect to `dA`" is false for an arbitrary `φ₀` with `Δφ₀ = 1`, which is all that the paper asks (l. 706).
*Counterexample [hand].* `S = D`, `P(z) = Re((1+z)/(1-z))`, `φ₀ = log 1/(1-|z|²) - P`. Then `Δφ₀ = 1`, but `e^{-(1+ε')φ₀} = (1-|z|²)^{1+ε'} e^{(1+ε')P}` is not integrable, since `P ~ 2/(1-r)` at `z = r → 1`.
*Repair [hand].* There is `φ₀` with `Δφ₀ = 1` and `|φ₀(z) - d(z,z₀)| ≤ C`. In a funnel the logarithm `ν` of the density of the metric satisfies `Δν = 1` (curvature -1) and `ν = d + O(1)`. Cut it off; the error of the Laplacian has compact support and is corrected with the Green potential, which is bounded.
As the area of `D(z₀,r)` is `O(e^r)`, `∫ e^{-(1+ε')d} dA < ∞`. The density `D_{φ-φ₀}` depends only on the Laplacian, so Theorem 16 is not affected.

    ... is integrable with respect to $dA$ if we choose $\phi_0$ such that $|\phi_0(z)-d(z,z_0)|<C$ for a fixed $z_0\in S$. This is possible, and the density in Theorem~\ref{samplinglp} does not depend on the choice of $\phi_0$.}

### A2. Theorem 1, points far from the boundary (l. 674): order of the quantifiers. Sure.
The text fixes one big `R` and claims an error `≤ ηr + C_η` **for any** `η > 0`. For a fixed `R` the error is of order `r/R`, not `ηr`.
*Calculation.* With `c(R,a) = ∫_{a<d<R} g_R dA`, the mean value property gives `c(R,0) g_r(z,ζ)` for the weight, but only `c(R,1/2) g_r(z,λ)` for the points, because of the restriction `1/2 < d(w,λ)`. Here `c(R,0) = 2π log cosh²(R/2)`, and `c(R,0)/c(R,1/2) - 1 ≈ 0.25/R` [num: 0.071, 0.029, 0.013 for R = 5, 10, 20].
This is a relative error, so it contributes about `(C/R) r`. It is harmless only if `R` can be taken big with a gap `δ` that does not depend on `R`, and this must be said.
The rest of the argument is right [hand]: the compact part, the disc `D(z,R)` and the shell `r-R < d < r+R` contribute at most `C_R`, uniformly in `z`, because `g_r(z,w) ≤ C e^{-d(z,w)}` for `d ≥ 1` and the area is `O(e^r)`; near the boundary `D(w,R)` is an embedded hyperbolic disc, so the mean value property is exact.
Replace from "This is not a problem: if, for a fixed big $R$" to "at least $cr-C$. This}":

    This is not a problem: assume that there is $\delta>0$ such that, for every big $R$, the quotient in \eqref{densities} for $r=R$ is at most $1-\delta$ (at least $1+\delta$ for the sampling part) for all the centers $w$ outside a compact $K_R\subset S$. We multiply the corresponding inequality by $g_r(z,w)$ and integrate in $w$ with respect to the hyperbolic area. Since $g_r(z,\cdot)$ is harmonic outside of $z$, the mean value property gives the same inequality for $g_r(z,\cdot)$ with an error that is at most $(C/R)r+C_R$, uniformly in $z\in S$, while $\int g_r(z,\cdot)i\ddbar\phi$ is at least $cr-C$. We take $R$ big and then $r\to\infty$. This}

### A3. Lemma 10 (l. 513): still false as stated without a hypothesis on `Λ`. Sure.
The lemma says "A sequence `Λ ⊂ S`", neither separated nor discrete.
*Counterexample.* Let `Λ` be an infinite sequence that converges to a point of the core, away from the funnels. It is a uniqueness set for `A_φ(S)`, but all `Λ_i` are empty and none is a uniqueness set. (The proof adds "the finite number of points" outside the funnels.)
Lean has the hypothesis: `hf : ∀ K ⊆ S.carrier, IsCompact K → (Λ ∩ K).Finite`. NOTEBOOK N-06 does not mention it. All uses in the paper are for separated `Λ`.

    A  sequence $\Lambda\subset S$ \red{without accumulation points in $S$} is a uniqueness sequence

### A4. Proposition 4 (l. 230-251, untouched): a factor `2π` in the periods. Sure.
If `u = log|f|`, then `*du = d arg f` and `∫_γ *du ∈ 2πZ`, not `Z` (for `f = z`, `*d log|z| = dθ`, with integral `2π`). In the same way `∫_{γ_i} *d log|h_j| = δ_ij` must be `2πδ_ij`. With the usual `*d` the function `v` in the proof has periods in `Z`, so it is in general not `log|f|`. The statement of Proposition 4 is not affected. Smallest repair:

    $\int_{\gamma_i} *d u \in\mathbb Z$\red{, where from now on $*d$ is normalized with the factor $1/2\pi$}.

Not in NOTEBOOK.

### A5. Theorem 1, untouched gap: separation in (A) and general sets `E` in (B). Sure that it is not in the text; the facts are standard.
Section 3 treats only separated sequences. The paper does not show that an interpolating sequence is separated, nor that a sampling set `E` contains a separated sampling sequence. Both follow from one estimate [hand]: for `f ∈ A_φ(S)`, `|f|e^{-φ}` is Lipschitz in the hyperbolic distance with constant `C‖f‖`. Suggested sentence, before "In \eqref{densities} the supremum":

    \red{We may consider only separated sequences: if $f\in A_\phi(S)$ then $|f|e^{-\phi}$ is Lipschitz in the hyperbolic metric with constant $C\|f\|$, thus an interpolating sequence is separated, and if $E$ is a sampling set then any maximal subset $\Lambda\subset E$ with $d(\lambda,\lambda')\ge\delta$ if $\lambda\ne\lambda'$ is also sampling, for $\delta$ small.}

This is an addition of proof, not a correction of an error; the author may prefer only to note it in NOTEBOOK.

### A6. Subsection 2.1 (l. 263-291, untouched): the disc is not excluded. Sure, minor.
A closed disc is a smooth bordered compact surface, so `S = D` satisfies Definition 2, but it has no closed geodesic and no funnel in the sense of 2.1. "Near each `γ̃_i` there is a closed geodesic" is false for it. The results for `D` are the known ones that the paper quotes. After "homotopic to $\tilde\gamma_i$" add:

    \red{ (we assume that $S$ is not a disk; in that case the results are known)}

---
## B. Red changes that could be smaller

### B1. Converse of Theorem 9 (l. 654-659): two paragraphs can become one.
The present argument is right (section C). A shorter one needs no iteration, no decay and no use of [Seip95b] [hand, all steps checked]:
1. If `Λ_i` is not a uniqueness set for `D_i`, Lemma 10 applied to `Λ' = Λ \ ∪_{j≠i} A_j` (its parts are `Λ_i` and, for `j ≠ i`, the empty set, which is never a uniqueness set) gives `f ∈ A_φ(S)`, `f ≢ 0`, `f = 0` on `Λ'`.
2. Let `v` be the harmonic measure of `γ̃_i`. `q = sup_{∪_{j≠i}A_j} v < 1` by the maximum principle. The proof of Proposition 4 gives `h` with `|Mv - log|h|| < C`, `C` independent of `M`. If `M(1-q) > 2C`, then `|h| ≤ e^{Mq+C} < e^{M-C}`, which is the lower bound of `|h|` at `γ̃_i`.
3. Sampling for `f h^m`: `|f(z)|e^{-φ(z)}|h(z)|^m ≤ C δ^m ‖f‖`, `δ = sup_{∪_{j≠i}A_j}|h|`. Let `m → ∞` where `|h| > δ`: `f = 0` on an open set.

Replacement for everything after "since Lemma~\ref{uniqueness} gives this only for one of them." up to the end of the red text:

    If some $\Lambda_i$ is not, then by Lemma~\ref{uniqueness} the sequence $\Lambda\setminus\bigcup_{j\ne i}A_j$ is not a uniqueness sequence for $A_\phi(S)$: there is $f\in A_\phi(S)$, $f\not\equiv 0$, that vanishes in it. Let $v$ be the harmonic function in $S$ with boundary values $1$ in $\tilde\gamma_i$ and $0$ in the other boundary curves; thus $\sup_{A_j}v<1$ if $j\ne i$. By the proof of Proposition~\ref{blashcke}, for any $M>0$ there is $h\in\H(S)$ with $|Mv-\log|h||<C$, where $C$ does not depend on $M$. Therefore $h$ is bounded and, if $M$ is big enough, $\delta:=\sup_{\bigcup_{j\ne i}A_j}|h|$ is smaller than $|h|$ near $\tilde\gamma_i$. Since $\Lambda$ is sampling and $f$ vanishes in $\Lambda\setminus\bigcup_{j\ne i}A_j$, we have $\sup_S|fh^m|e^{-\phi}\le C\sup_\Lambda|fh^m|e^{-\phi}\le C\delta^m\|f\|$ for all $m\ge 1$. When $m\to\infty$ we get $f=0$ where $|h|>\delta$, thus $f\equiv 0$, which is a contradiction. This proves Theorem~\ref{sampling}.}

This uses the corrected Lemma 10, so N-07 ("without Lemma 10") would change. It may also shorten the Lean proof of `eq_zero_of_isSampling` (M12, B1), if the bounded conjugation statement of M06 is available there.

### B2. Theorem 13, `f(0) = 1` (l. 629-630). Correct, but no change of the points `z_n` is needed.
`χ_n(z_n) = 1` and `⟨dχ_n⟩ < ε_n → 0` give `χ_n → 1` at any fixed point. Smaller, in place of the red sentence and "$f(0)=1$":

    Assume that $f(\red{a})=1$ \red{for some $a\in\D$}.

### B3. (2.1), `‖z‖²` → `|z|²` (l. 317). Not an error.
The published formula has `‖z‖²` (checked on the image of p. 880), which is the same as `|z|²` for a complex number. The change can be dropped, or kept as typography.

### B4. Proposition 4, the four signs (l. 222, 256-258). A matter of convention, not strictly errors.
The paper never says that `g ≥ 0`. If `g(z,w) = log|w-z| + ...` is the negative Green function, then `|log|h_z| - g| < C`, `g - log|k_z|` harmonic and `h_z = f_z k_z` are all correct as printed, and (1.1) does not change, since the sign cancels in the quotient.
Only "`|g(z,w)| > C(ε)`" is wrong in both conventions. So the smallest correction is that one sign and "(with the sign convention $g\le 0$)"; the added paragraph in Theorem 1 would then need `|g_r|`.
I would keep the red version, because `g > 0` is the usual convention and that of Lean, but N-10 should not call it an error without this remark.

### B5. Small.
- l. 470, "The function `hχ-u` is holomorphic ...; reiterating as before": correct, a clarification. Optional.
- l. 462, `2ε` for `ε`: correct (the series gives `ε/(1-ε)`), and harmless as printed, since `ε` is arbitrary.
- l. 43-44: the comment "so that the paper ends on p. 886 as published" is no longer true. The corrected PDF has 12 pages and `\pagerange` says 876--886. B1 is not enough to recover the page.

---
## C. The red changes, one by one

| Place | Judgement |
|---|---|
| (1.1), `i/π` | Correct and needed, whatever the normalization of `g` (the quotient is invariant). `i∂∂̄φ = ½Δφ dm`, and Jensen's formula has `(1/2π)Δφ dm = (i/π)∂∂̄φ`. For `φ = n log 1/(1-abs(z)²)`: `∫ g_r i∂∂̄φ = πn log 1/(1-ρ²)`, `ρ = tanh(r/2)` [hand, num]. Consistent with `1/p` in Theorem 16: in the disc `D⁺ < (α-1)/p`, which is Seip's condition. |
| Lemma 3, `T[ω]` | Correct, slip. |
| Prop. 4, signs | Correct for `g > 0`; see B4. `h = k/f` is consistent. `g < C(ε)` is needed and true. The factor `2π` is still wrong: A4. |
| Lemma 5: `∪_i`, `H(A_i)` | Correct, slips. The logarithm of `f_i` exists because `f_i` is zero-free in a whole disc `abs(z) ≤ e^{S_i}` ("any prefixed compact of the disk"). |
| Theorem 6: `w = ω`, `C`, `T[w_k]`, `∂̄u = w_k` | Correct. The constant is needed: `∂̄ũ_i = χ_i w + u_i ∂̄χ_i`. |
| Prop. 7: `h = fχ_ε - u`, `2K`, `2ε` | Correct: `h - v = -u` on `Λ`; the sum is `(K+ε)/(1-ε) ≤ 2K` for `ε ≤ 1/3`, since `K ≥ 1`. |
| Def. 8, Thm 9, Lemma 10: indices | Correct. |
| Lemma 10, "at least one of" | Correct and needed. By negation: `Λ` is not a uniqueness set iff **no** `Λ_i` is one. Hypothesis missing: A3. |
| Lemma 10, power of `z` | Correct and needed (winding number on the annulus); `z^k` is bounded above and below on `1 < abs(z) < e^{R_i}`. (Zeros on `abs(z) = 1` must also be factored out; trivial.) |
| Lemma 10, end | Correct. The patch needs functions for **all** `i`; this is why the negation is "none". |
| Thm 13: `φ*`, `-Re g_n`, `F_n`, `Λ`, "bounded from below" | Correct. `abs(h_n) = abs(f_n) e^{Re g_n}`, so the weight is `φ_n + Re g_n`. The remark about the harmonic function is needed, as weak limits fix `φ*` only up to one. |
| Lemma 14, `∂D_i` | Correct. |
| Thm 9, direct part | Correct: all `Λ_i` are uniqueness sets, so at least one is, so `Λ` is one. |
| Thm 9, converse, decay | **Correct** [hand]. `sup_Λ abs(fχ-u)e^{-φ} = sup_Λ abs(u)e^{-φ}`, so `N(s+T) ≤ (C''/T)N(s)` with `C''` independent of `T`, `s`, `f`; `T = 2C''` gives the exponent `α = log 2/T`, because `e^{-τ} = (1-abs(z))/(1+abs(z))`. |
| same, iteration | **Correct.** `fh ∈ A_{φ_i}(D_i)` vanishes in `Λ_i`, so the first step applies to it. The maximum principle near `Z(h)` is allowed, since `φ` is harmonic plus bounded on small discs. The iteration is necessary in this route: optimizing `T` alone gives only a bounded exponent. |
| same, conclusion | **Correct.** `γ log 1/(1-abs(z)²) - φ_i` has Laplacian `γ - Δφ_i`, positive and bounded for big `γ`; `fk → 0` at the circle. Hence every `Λ_i` is a uniqueness set, and Theorem 13 applied to `D_i` finishes. |
| Thm 1, points far from the boundary | Right idea, needed; wording to correct: A2. |
| `abs(g_r-g) ≤ Ce^{-r}` | **Correct and needed.** The printed "→ 0" as `z` approaches the boundary is false for fixed `r` (in the disc the difference is `-log tanh(r/2)`). `g - g_r` is harmonic in `D(z,r)` and equals `g(z,·)` on its boundary; `g(z,w) ≤ Ce^{-d(z,w)}` for `d ≥ 1`, because the group has exponent less than 1 [hand; num on an annulus of length 1: constant about 8.5]. With `O(e^r)` points and area the change of numerator and denominator is `O(1)`, against `cr`. |
| Section 4: `dA ≃ ... dm`, "mutandis" | Correct. |
| Thm 17, `C(p,S,φ)` | Correct and needed: the constant must depend on `ε` and `M`. |
| Thm 17, bound of `T` in `L^p` | Correct (Schur test near `K`, bounded kernel far from `K`). |
| Thm 17, weight `(φ-(1+ε')φ₀)/p` | Correct idea and needed: `abs(f)^p e^{-φ} ≃ 1` is not integrable. The Laplacian is at least `(ε-ε')/p`. `φ₀` must be chosen: A1. |

---
## D. Other remarks on the unchanged text (no action needed, or optional)
- Definition 8: `Δ` is the invariant Laplacian, which is different in `S` and in `D_i`. "`Δφ_i = Δφ`" is meant for the measures `∂∂̄φ`. Also `ψ_i` with density `dm` has Euclidean Laplacian 1, not invariant Laplacian 1; "≃ 1" would be exact.
- l. 638: "with the metric `φ_i`" should be "with the weight `φ_i`".
- l. 612: `h` is in `A_{φ*+v}`, not in `A_{φ*}`; harmless, multiply by `e^{-(v+iṽ)}`.
- l. 699: "The spaces `A^p_φ` can be empty": they can be `{0}`.
- l. 662: to pass from `A_φ(A_i)` to `A_{φ_i}(D_i)` in the interpolation part, Proposition 7 is used for the pair `(D_i, A_i)`; the text says it only implicitly (l. 496).
- `R = π²/Length`, "Laplacian bigger than one" and `1/p` are all consistent with curvature -1. The text does not state the curvature.
- I found no other wrong sign, constant or index. I did not check the numbers of the results cited from other papers.

## E. Final.lean against the corrected paper: differences not in NOTEBOOK.md
1. **Lemma 10**: hypothesis `hf` (finitely many points in compacts). See A3.
2. **Funnels and discs `D_i`.** In Lean `D_i` is the unit disc of an annular coordinate `S.collar i` of `X`, and `S.funnel i t = {t < |ζ| < 1}` with any `t`. In the paper `A_i` is bounded by the closed geodesic and `D_i = {|z| < e^{R_i}}` in the standard coordinate. This changes the statements of Prop. 7, Thm 9, Lemma 10 and Lemma 14. N-11 speaks only of the proof.
3. **Definition 2**: `S` is given inside a compact surface `X`, with annular coordinates across the boundary. The disc is included.
4. **Metric**: Kobayashi definition of the distance and of the density.
5. **Definition 8**: only asks that the Laplacian of `φ'` is bounded above and below, and equal to that of `φ` for `|ζ| > s`, some `s`; the paper fixes `e^{R_i/2}`. More general.
6. **Definitions 11, 12**: `IsWeakLimit` uses general charts `IsZoom` in place of `D(z_n, d(z_n,p)/2)` (explained in M12, not in NOTEBOOK).
7. **Lemma 14**: no separation needed (only in the docstring). **Lemma 3**: also continuous data, with weak solutions. **Prop. 4**: the zero is simple. Stronger than the paper.
8. The remark that `g_r` can be replaced by `g` is not in `Final.lean`; N-03 says so.

Theorems 1 (A), (B), 6, 13, 16 and 17 agree with the corrected paper up to N-13, N-14, N-15.
*Status [src].* In the branch as I read it, `theorem9`, `theorem13`, `theorem16` and `theorem17` still depend on `sorry`. So agreement of the statements is not yet a proof of them.

## F. NOTEBOOK.md
- N-10: add the remark on the convention (B4).
- Missing entries: A1, A3, A4, A5, A6, and items 2, 3 and 5 of section E.
- N-07: if B1 is adopted, change the description of the proof.
- The other entries agree with my own calculations. I read the counterexample of M12 A1 for N-06 and found no error.

## Limits of this review
Everything marked `[hand]` is my own calculation and was not formalized. The cited theorems (Seip95b, Ortega02 Theorem 2, Scheinberg, Wermer, Diller, BerOrt95, OrtSei98) were taken as stated in the paper; I did not open them.
