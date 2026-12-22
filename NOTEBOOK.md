# Notebook: mistakes, clarifications and simplifications

Ortega-Cerdà, *Interpolating and sampling sequences in finite Riemann surfaces*, Bull. LMS 40 (2008). Draft: entries marked (paper) are calculations by hand, not yet proved in Lean.

- **N-01, error (paper).** (1.1), p. 877: a factor `1/π` is missing. With `φ = n log 1/(1-|z|²)` in the disc and `ρ = tanh(r/2)`, `∫ g_r i∂∂̄φ = πn log 1/(1-ρ²)`, while the critical value of `Σ g_r` is about
  `n log 1/(1-ρ²)`. Use `(i/π)∂∂̄φ`. It affects Theorems 1 and 16. Calculated by three readers, one of them before seeing the others.
- **N-02, clarification.** The sup and inf over all `z ∈ S` in (1.1) include the compact core of `S`; the paper only treats `z` near the boundary (p. 885). An averaging argument is needed.
- **N-03, error (paper).** p. 885: "`sup_{w ∈ D(z,r)} |g_r(z,w) - g(z,w)| → 0` as `z` approaches the boundary" is false for fixed `r`: in the disc the difference is the constant `-log tanh(r/2)`. It tends to `0` as `r → ∞`.
  The remark is not used in the proof of Theorem 1. The corrected paper replaces it by `g(z,w) - g_r(z,w) ≤ C e^{-r}` for all `z ∈ S`, which is enough because `D(z,r)` has at most `C e^r` points of `Λ` and
  area at most `C e^r` (argument on paper; not formalized).
- **N-04, gap (paper).** Proof of Theorem 17: Lemma 3 only gives sup bounds; an `L^p` bound of the same operator is needed.
- **N-05, gap (paper).** Proof of Theorem 17: the function of Lemma 5 for the natural weight is not in `A^p_φ`; use the weight `(φ - (1+ε')φ₀)/p`.
- **N-06, error (paper).** Lemma 10 is false as printed: "all the `Λ_i` are uniqueness sequences" must be "at least one". Counterexample: an annulus, `Λ` separated, dense at one end and empty at the other (complete in
  `blueprint/M12_WeakLimits.md`).
- **N-07, gap (paper).** Proof of Theorem 9: it uses Lemma 10 as printed. The theorem is true: if `Λ` is sampling for `S`, then `Λ ∩ A_i` is a uniqueness set for every single funnel (cut-off and Theorem 6, iterated);
  with this, Theorem 13 and Lemma 14 give Theorem 9 without Lemma 10.
- **N-08, gap (paper).** Proof of Lemma 10: the quotient on the annulus can have a winding number, so it need not have a logarithm; a factor `ζ^{-k}` repairs it.
- **N-09, slips (paper).** Thm. 6: a constant is missing in `sup⟨w_k⟩e^{-φ} ≤ sup⟨w⟩e^{-φ}`, and `∂ū` should be `∂̄u`. Prop. 7: `h = fχ - u`, and `g`, `h` are mixed. Thm. 13: `e^{-φ_n - Re g_n}`; `Σ` should be `Λ`; `f(0) = 1`
  can only be assumed after moving the points `z_n`. Prop. 7 also: the bound of the interpolating function is `2K`, not `2`, and `2ε` in the inner half. Prop. 4: `log|h_z| + g`, and at the end `g(z,w) < C(ε)`.
- **N-10, sign (paper).** Prop. 4: the bound must be `|log|h_z| + g(z,·)| ≤ C`, with `C` independent of `z` (proof on paper in `blueprint/M06_Blaschke.md`; [16, Lemma 1] is not needed: integral cocycles on a finite cover).
- **N-11, deviation.** The collar theorem (§2.1) is replaced by a localization argument near the ends (Schwarz-Pick and one bounded nonconstant function near the closure of `S`), because uniformization is not available
  (`blueprint/M04_Collar.md`).
- **N-12, not included.** First sentence of Lemma 3 (a solution without bounds for every form): needs Runge; the paper uses the lemma only for compact support.
- **N-13, restriction.** Theorems 6 and 17 are stated for smooth forms, with classical solutions; the paper does not state the regularity of the data. This is enough for every use in the paper.
- **N-14, clarification.** Theorem 17: the paper writes `C = C(p, S)`. The constant must depend also on the bounds of the Laplacian (`ε`, `M`); in Lean it is chosen after `φ`, as in Theorem 6 ("There is a constant `C`" after `φ` is
  given), so uniformity over the weights with the same bounds is not claimed.
- **N-15, clarification.** The weights are assumed continuous; the paper only says subharmonic with bounded Laplacian (such a function has a continuous representative). In Theorems 16 and 17 the hypothesis is written `Δφ = A + ν` with
  `εA ≤ ν ≤ MA`, and the density is computed with `ν`, that is with `Δ(φ - φ₀)`; the function `φ₀` of the paper does not appear.
