# Notebook: mistakes, clarifications and simplifications

Ortega-Cerdà, *Interpolating and sampling sequences in finite Riemann surfaces*, Bull. LMS 40 (2008). Entries marked (paper) are errors, gaps or slips of the published text.

- **N-01, error (paper).** (1.1), p. 877: a factor `1/π` is missing. With `φ = n log 1/(1-|z|²)` in the disc and `ρ = tanh(r/2)`, `∫ g_r i∂∂̄φ = πn log 1/(1-ρ²)`, while the critical value of `Σ g_r` is about
  `n log 1/(1-ρ²)`. Use `(i/π)∂∂̄φ`. It affects Theorems 1 and 16. Calculated by three readers, one of them before seeing the others.
- **N-02, clarification.** The sup and inf over all `z ∈ S` in (1.1) include the compact core of `S`; the paper only treats `z` near the boundary (p. 885). An averaging argument is needed.
- **N-03, error (paper).** p. 885: "`sup_{w ∈ D(z,r)} |g_r(z,w) - g(z,w)| → 0` as `z` approaches the boundary" is false for fixed `r`: in the disc the difference is the constant `-log tanh(r/2)`. It tends to `0` as `r → ∞`.
  The remark is not used in the proof of Theorem 1. The corrected paper replaces it by `g(z,w) - g_r(z,w) ≤ C e^{-r}` for all `z ∈ S`, which is enough because `D(z,r)` has at most `C e^r` points of `Λ` and
  area at most `C e^r` (argument on paper; not formalized).
- **N-04, gap (paper).** Proof of Theorem 17: Lemma 3 only gives sup bounds; an `L^p` bound of the same operator is needed.
- **N-05, gap (paper).** Proof of Theorem 17: the function of Lemma 5 for the natural weight is not in `A^p_φ`; use the weight `(φ - (1+ε')φ₀)/p`.
- **N-06, error (paper).** Lemma 10 is false as printed: "all the `Λ_i` are uniqueness sequences" must be "at least one". Counterexample: an annulus, `Λ` separated, dense at one end and empty at the other (complete in
  `blueprint/M12_WeakLimits.md`). It also needs that `Λ` has no accumulation points in `S`: a sequence that converges to a point of the core is a uniqueness sequence and all its `Λ_i` are empty. In Lean this is the
  hypothesis `hf` of `lemma10`.
- **N-07, gap (paper).** Proof of Theorem 9: it uses Lemma 10 as printed. The theorem is true: if `Λ` is sampling for `S`, then `Λ ∩ A_i` is a uniqueness set for every single funnel (cut-off and Theorem 6, iterated);
  with this, Theorem 13 and Lemma 14 give Theorem 9 without Lemma 10. This proof is in the corrected paper and in Lean (`eq_zero_of_isSampling`).
  *Shorter alternative* (found in the review rv6, checked by hand, not formalized): if `Λ_i` is not a uniqueness set, Lemma 10 applied to `Λ ∖ ⋃_{j≠i} A_j` gives `f ≠ 0` in `A_φ(S)` that vanishes there. Take `v` harmonic with
  boundary values 1 at the end `i` and 0 at the others, and `h ∈ H(S)` with `|Mv - log|h|| < C`, `C` independent of `M` (proof of Proposition 4). For `M` big, `δ = sup |h|` over the other funnels is smaller than `|h|` near the
  end `i`. Sampling for `f h^m` gives `|f||h|^m e^{-φ} ≤ C δ^m ‖f‖`; `m → ∞` gives `f = 0`.
- **N-08, gap (paper).** Proof of Lemma 10: the quotient on the annulus can have a winding number, so it need not have a logarithm; a factor `ζ^{-k}` repairs it.
- **N-09, slips (paper).** Thm. 6: a constant is missing in `sup⟨w_k⟩e^{-φ} ≤ sup⟨w⟩e^{-φ}`, and `∂ū` should be `∂̄u`. Prop. 7: `h = fχ - u`, and `g`, `h` are mixed. Thm. 13: `e^{-φ_n - Re g_n}`; `Σ` should be `Λ`; `f(0) = 1`
  must be `f(a) = 1` for some `a ∈ 𝔻`. Prop. 7 also: the bound of the interpolating function is `2K`, not `2`, and `2ε` in the inner half. Prop. 4: `log|h_z| + g`, and at the end `g(z,w) < C(ε)`.
- **N-10, sign (paper).** Prop. 4: the bound must be `|log|h_z| + g(z,·)| ≤ C`, with `C` independent of `z` (`blueprint/M06_Blaschke.md`; [16, Lemma 1] is not needed: integral cocycles on a finite cover). The printed signs are consistent if `g` is the negative Green
  function, but the density (1.1) uses the positive one.
- **N-11, deviation.** The collar theorem (§2.1) is replaced by a localization argument near the ends (Schwarz-Pick and one bounded nonconstant function near the closure of `S`), because uniformization is not available
  (`blueprint/M04_Collar.md`).
- **N-12, clarification.** First sentence of Lemma 3 (a solution for every form): the paper refers to Scheinberg ([10, Prop. 7.1–7.4]). For a finite surface neither that result nor Runge's theorem is needed: near each boundary curve the surface is an annulus, one cuts off the form there and solves the
  equation in the unit disc (exhaustion by discs and Taylor polynomials), and what is left has compact support, so the second sentence of the lemma applies. This is the argument of the proof of Theorem 6. The paper does not say what a form is there: `lemma3_solvable` is for smooth forms,
  `lemma3_solvable_weak` for measurable, locally bounded coefficients, and `lemma3_solvable_iff` says that local integrability of the coefficients, which is necessary by the definition of a solution in the sense of distributions, is sufficient. (Added on 26 December 2026; before, the sentence was not formalized, as the paper does not use it.)
- **N-13, restriction.** Theorems 6 and 17 are stated for smooth forms, with classical solutions; the paper does not state the regularity of the data. This is enough for every use in the paper.
- **N-14, clarification.** Theorem 17: the paper writes `C = C(p, S)`. The constant must depend also on the bounds of the Laplacian (`ε`, `M`); in Lean it is chosen after `φ`, as in Theorem 6 ("There is a constant `C`" after `φ` is
  given), so uniformity over the weights with the same bounds is not claimed.
- **N-15, clarification.** The weights are assumed continuous; the paper only says subharmonic with bounded Laplacian (such a function has a continuous representative). In Theorems 16 and 17 the hypothesis is written `Δφ = A + ν` with
  `εA ≤ ν ≤ MA`, and the density is computed with `ν`, that is with `Δ(φ - φ₀)`; the function `φ₀` of the paper does not appear.
- **N-16, slips (paper).** §2.1: `∫*du ∈ ℤ` is the condition with `*d` normalized by `1/2π`. A disc satisfies Definition 2 but has no closed geodesic, so it must be excluded there (the results for it are the known ones). In Lean the ends are
  given by any annular coordinate, and the disc is not excluded.
- **N-17, gap (paper).** Theorem 1: the text does not show that an interpolating sequence is separated, nor that a sampling set contains a separated sampling sequence. Both follow from a Lipschitz estimate for `|f|e^{-φ}`
  (`lipschitz_weighted`, `IsInterpolating.isUniformlySeparated`, `IsSampling.exists_separated`).
- **N-18, clarification.** Theorem 17: `e^{-(1+ε')φ₀}dA` is a finite measure only for a good choice of `φ₀` (in the disc, `log 1/(1-|z|²)` minus a Poisson kernel is a counterexample). The density in Theorem 16 depends only on `Δφ₀`. In Lean
  `φ₀` does not appear (N-15).
- **N-19, differences of the Lean statements.** `S` is an open subset of a compact surface `X` with annular coordinates at the boundary curves; the Poincaré metric is defined with holomorphic discs (Kobayashi-Royden); the associated
  weights of Definition 8 are any weights at a bounded distance from `φ` with the same Laplacian near the boundary; the weak limits use charts that contain every fixed hyperbolic disc in the end; Lemma 14 does not need the separation of `Λ`.
