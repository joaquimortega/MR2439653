# Formalization of Ortega-Cerdà, *Interpolating and sampling sequences in finite Riemann surfaces* (2008)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, *Interpolating and sampling sequences in finite Riemann surfaces*, Bull. London Math. Soc. **40** (2008), 876–886. [doi:10.1112/blms/bdn071](https://doi.org/10.1112/blms/bdn071). MR2439653.

The formalization was directed by the author of the paper.

Let `S` be an open finite Riemann surface with its Poincaré metric and let `φ` be a subharmonic function with bounded Laplacian. The paper describes the interpolating and the sampling sequences of the space `A_φ(S)` of the holomorphic functions with
`sup_S |f| e^{-φ} < ∞`, in terms of densities defined with the Green functions of the hyperbolic discs, and gives some variants in `L^p`.

## What is proved

All the numbered results of the paper, as corrected in [`NOTEBOOK.md`](NOTEBOOK.md), with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The results that the paper
quotes for the unit disc (the weighted `∂̄` estimates, the multiplier, the density theorems for interpolation and sampling) are proved too, and so are the facts used about Green functions and about the Poincaré metric near the ends.

| Paper | Lean | Proof |
|---|---|---|
| Theorem 1 (A), (B): interpolation and sampling in terms of densities | `FRS.Final.theorem1A`, `FRS.Final.theorem1B` | `Main.lean`, `Density/` |
| Lemma 3, first sentence: `∂̄u = ω` has a solution for every form | `FRS.Final.lemma3_solvable`, `lemma3_solvable_weak`, `lemma3_solvable_iff` | `Solvable.lean` |
| Lemma 3, second sentence: bounded linear solutions for data with compact support | `FRS.Final.lemma3` | `Lemma3.lean` |
| Proposition 4: functions with one zero | `FRS.Final.proposition4` | `Blaschke.lean` |
| Lemma 5: the multiplier | `FRS.Final.lemma5` | `Multiplier.lean` |
| Theorem 6: weighted uniform estimates for `∂̄` | `FRS.Final.theorem6` | `Dbar.lean` |
| Proposition 7: interpolation is local at the ends | `FRS.Final.proposition7` | `Interpolation.lean` |
| Definition 8: the associated weights exist | `FRS.Final.exists_associatedWeight` | `Extension.lean` |
| Theorem 9: sampling is local at the ends | `FRS.Final.theorem9` | `WeakLimits.lean` |
| Lemma 10 (corrected): uniqueness sets | `FRS.Final.lemma10` | `WeakLimits/Lemma10.lean` |
| Theorem 13: sampling and weak limits | `FRS.Final.theorem13` | `WeakLimits/Theorem13.lean` |
| Lemma 14: weak limits at the ends | `FRS.Final.lemma14` | `WeakLimits/Lemma14.lean` |
| Theorem 16: interpolation in `L^p`, `1 ≤ p < ∞` | `FRS.Final.theorem16` | `Lp.lean` |
| Theorem 17: `L^p` estimates for `∂̄`, `1 ≤ p < ∞` | `FRS.Final.theorem17` | `Lp.lean` |
| The density theorems in the unit disc, `1 ≤ p ≤ ∞` | `FRS.Disc.disc_interpWith_iff`, `disc_interpolating_iff`, `disc_sampling_iff` | `Disc/` |

The first sentence of Lemma 3 (added on 26 December 2026) is not used in the rest of the paper. "Every form" means: smooth forms, with smooth solutions; forms with measurable, locally bounded coefficients, with continuous solutions in the sense of distributions; and, in general, the equation
has a solution in the sense of distributions if and only if the coefficients of the form are locally integrable (this is necessary by definition; the theorem says that it is sufficient).

## Errors found in the paper

The main ones, with all the details in [`NOTEBOOK.md`](NOTEBOOK.md):

- a factor `1/π` is missing in the densities (1.1); it affects Theorems 1 and 16;
- Lemma 10 is false as printed: "all the sequences `Λ_i`" must be "at least one of the sequences `Λ_i`";
- the proof of Theorem 9 uses Lemma 10 as printed. The theorem is true, and one direction has a new argument (`FRS.eq_zero_of_isSampling`);
- the proof of Theorem 17 needs an `L^p` bound and another weight for the auxiliary function.

The corrected paper is [`fixed/finite_riemann_surfaces_fixed.pdf`](fixed/finite_riemann_surfaces_fixed.pdf).

## Statements

- The definitions of the final statements are in [`Defs.lean`](FiniteRiemannSurfaces/Defs.lean), except those of forms, smooth and locally bounded ([`Forms/Basic.lean`](FiniteRiemannSurfaces/Forms/Basic.lean)), associated weights ([`Extension.lean`](FiniteRiemannSurfaces/Extension.lean))
  and weak limits ([`WeakLimits/Defs.lean`](FiniteRiemannSurfaces/WeakLimits/Defs.lean)). The statements are in [`Final.lean`](FiniteRiemannSurfaces/Final.lean).
- `S` is an open connected subset of a compact connected Riemann surface `X` (for example its double), bounded by finitely many disjoint curves with annular coordinates.
- The Poincaré metric is the Kobayashi–Royden metric, with curvature `-1`, defined with holomorphic discs. The Green function is the supremum of the Perron family.
- A weight is a continuous function `φ` whose Laplacian in the sense of distributions is a measure `μ`; "bounded Laplacian" means that `μ` is comparable to the hyperbolic area.
- Theorems 6 and 17 are for smooth forms, with smooth solutions.
- In Theorems 16 and 17 the hypothesis is `Δφ = A + ν` with `εA ≤ ν ≤ MA`, where `A` is the hyperbolic area; the density of `φ - φ₀` is that of `ν`.

## Repository

| Path | Content |
|---|---|
| `FiniteRiemannSurfaces/` | the formalization |
| `OrtegaCerdaMultipliers/` | the formalization of J. Ortega-Cerdà, *Multipliers and weighted ∂̄-estimates* (MR1949832), used for the unit disc; see [`VENDORED.md`](OrtegaCerdaMultipliers/VENDORED.md) |
| `FRSChallenge.lean`, `FRSSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module |
| `reviews/` | independent reviews: definitions (rv1), proof documents (rv2–rv4), statements (rv5), corrected paper (rv6), first sentence of Lemma 3 (rv7, rv8) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) accepts the 18 theorems of `FRS.Final` ("Your solution is okay!", one run with 12 GB). `FRSChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning in `FiniteRiemannSurfaces/` (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the constants of the project are `propext`, `Classical.choice` and `Quot.sound`.
- The formalization has 114 files and about 47000 lines, without the vendored code.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.2.0` (a library of the same author; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build FiniteRiemannSurfaces
```
