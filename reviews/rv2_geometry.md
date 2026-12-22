# rv2: independent review of blueprint M01-M06 (forms, Lemma 3, metric, collar, Green, Blaschke)

2026-12-22. Versions read: M01 15:48, M02 15:55, M03 15:54, M04 15:57, M05 15:57, M06 15:55; `bpA_Interface.lean` 15:56. Paper: text of pp. 876-881. No Lean was run by me.
**Result.** I found no false mathematical step in the proofs that the project needs, and no logical circle between lemmas. No finding blocks. One interface theorem has the wrong quantifier order (F1); the other must-fix items are interfaces:
hypotheses or lemmas that consumers assume and nobody states, and one circle between *files*.

## Findings, most serious first

**F1. M06 `exists_blaschke_bounds`: wrong quantifier order. MUST FIX.**
Stated: `∃ C, ∀ ε > 0, ∃ c > 0, ∀ z, ∃ h, … ∧ (d(z,w) ≥ ε → c ≤ ‖h w‖)`. Here `h` may depend on `ε`. Prop. 4 has one `h_z` for all `ε`, and so does `HasBlaschke` (M10): `∀ z, ∃ h, … ∧ ∀ ε > 0, ∃ c > 0, …`.
*Failing step:* `hasBlaschke` "is a weaker form" (G2) is not a consequence of this statement. The proof itself is good: `h` is chosen in G1 before `ε`.
*Correction:* `∃ C, ∃ c : ℝ → ℝ, (∀ ε > 0, 0 < c ε) ∧ ∀ z ∈ S, ∃ h, (as in exists_blaschke) ∧ (∀ w ∈ S, ‖h w‖ ≤ C) ∧ ∀ ε > 0, ∀ w ∈ S, ofReal ε ≤ hypEDist S z w → c ε ≤ ‖h w‖`. (`c ε = exp(-C - C(ε))`.) This is uniform in `z` and gives `HasBlaschke` at once.

**F2. Hypotheses `HasFunction (closure S.carrier)` and `[PreconnectedSpace X]` are missing in the consumers. MUST FIX (in M08, M14, M15; M03-M05 are right).**
All of M03 (7)-(9), M04 and M05 (8)-(13) need `hH : HasFunction (closure S.carrier)`, and M05 needs `[PreconnectedSpace X]` (the maximum principle uses it). But:
- M14 (`bpC_M14b.lean`: `variable … [T2Space X]`, `(hS : IsCompact (closure S.carrier))`): N1-N6, G1-G6, A1-A5, B, C, `density_iff_disc` have neither.
- M08 `exists_isAssociatedWeight` has only `hc`; its proof uses `hypDensity_collar_global`, which needs `hH`. Its paragraph N1 also states only compactness.
- M15 `uniform_discs`, `lipschitz_weighted` and what depends on them: the same.
*Why it matters:* I do not say that these statements are false. For compact connected `X`, `hH` is a theorem (M02), and for `X = ℂ` it is `H = id`; for a general noncompact `X` it would need Behnke-Stein, which nobody proves. So the statements cannot be derived from M03-M05 as written.
*Correction:* add `[PreconnectedSpace X]` and `hH` to the variable blocks of M14, M15 and to M08 E6. `IsGoodPair` (M10) already has the field `hasFunction`, so M09-M12 are fine.

**F3. M02 section G: circle between files, and probably superfluous. MUST FIX (decide).**
The interface puts the `L^p` bounds "inside the same theorem (one existential for T)". They need M03 (8) (bounds of `hypDensity`) and `IsHypArea`, which M04 proposes to define. "G goes in a separate file", the other option of M02, is impossible while `T` exists only inside an existential.
Also, the current M10 (D6, `CoreReduction`; version of 16:01) reduces the `L^p` data to bounded data without this operator bound and without Young's inequality. M16 still lists N5.
*Correction:* delete G from `exists_dbar_operator` (saves 130 lines and the import) once the author of M16 confirms that `coreReduction_lpNorm` replaces N5. If G stays: make `T` a `def`, or let M02 import M03 and define `IsHypArea` in M03.

**F4. M01: lemmas on smooth forms that M02 (E), M09 and M10 use are not in the interface. MUST FIX (easy, about 60-80 lines not counted).**
Missing: (a) `u` smooth on the open `U` ⇒ `(Form01.dbar u).IsSmoothOn U`; (b) `IsSmoothOn` for `mulFun a ω`, sums, finite sums and differences, with `a` smooth only near the support of `ω`; (c) `IsSmoothOn` is local (from an open cover);
(d) the strong form of Lemma 8(b): `u` smooth on `V`, `IsDbarSol V u 0` ⇒ `u` holomorphic on `V` (8(b) is only for weak solutions); (e) smooth in all charts of `charts X` ⇔ `ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞`, the form in `HasCompactDbar`;
(f) `x ↦ ω.length V x` is measurable on `V` for smooth `ω` (M10 step 4 uses it; `length` uses `chartAt ℂ x`, which changes with `x`, so `measurable_hypDensity` is not enough: use Lemma 4 on finitely many charts).
*Failing step:* M02 E1 says "all factors are smooth", with no lemma for `dbar χ_b`; M09 asks for (a), (b), (d) under Needs. All are true.

**F5. M05: `green V z z = 0` must be a lemma. MUST FIX (10 lines).**
M14 G1 is stated for **all** `w`, `w = z` included (`∀ w, 0 ≤ green V z w`; `green V z w ≤ green V' z w`); M05 excludes `w = z` everywhere.
The M14 form is true: changing the value of a member at `z` to any `c` keeps it in the family (`K` enlarged by `z`; no condition sees `v z`), so the set is unbounded and the real supremum is `0`.
*Correction:* add `green_self (hz : z ∈ V) : green V z z = 0`, and state `green_nonneg`, `green_mono` for all `w`.

**F6. M03/M04: two uniform statements on compact sets are used many times and never stated. MUST FIX (40 lines).**
(a) `L ⊆ V ∩ e.source` compact ⇒ `∃ a A > 0, ∀ x ∈ L, ofReal a ≤ hypDensity V e x ≤ ofReal A` (M09 N6; M04 3, 6, 8; M02 G; M10 for the length of a form). (b) For such `L`: `∃ a A δ > 0`, uniform in `x ∈ L`, with the three conclusions of `exists_local_comparison` (M04 6 and 7: "finite cover and Lebesgue number").
Both follow from M03 (8). M09 cites `exists_local_comparison` for N6, but that is only a statement near one point.

**F7. M05 §9 `green_hypDisc_collar`: the outer disc must lie in the collar. MINOR.**
The upper bound applies `green_chart_disc` to `D = {ζ | 2β(ζ_x,ζ) < (1+ε)r}`, whose hypothesis is `D ⊆ e.target`. `hypDisc_collar` with radius `R` does not give this, since `(1+ε)r` can exceed `R`.
*Correction:* take `t` also from `hypEDist_collar` with `R' = (1+ε)R`; its second part gives `inner i < ‖ζ‖` on `D`.

**F8. Smaller points. MINOR.**
- M03 (12): `F '' hypDisc V z r = hypDisc V' (F z) r` needs `z ∈ V` (for `z ∉ V` the left side is empty, while `F z`, a junk value, may lie in `V'`). The same for the equality of distances: `p, q ∈ V`.
- M03 interface: the joint continuity on `V × V` (M14 N1, M04 `hypEDist_ends`) is only in the text; add the theorem.
- M04 `area_hypDisc`: the skeleton has only the last two parts; M05 §13 needs the first one (`A(D(z,ρ)) ≤ Cρ²`, uniform in `z`). Add it to the skeleton.
- `bpA_Interface`, `exists_dbar_operator`: `[MeasurableSpace X]` without `[BorelSpace X]`. Needed if G stays; if not, remove both.
- M01 §6 names `integral_finset_sum`; in this Mathlib the name is `integral_finsetSum`.
- Names: M01 `change`, `length`, `IsDbarSol` against `compat`, `len`, `SolvesDbar` in `bpB_Skeleton`; the last one does not contain real differentiability. M01 says so itself; fix it before writing code. `funnel` and `IsHypArea` have two or three definitions; keep one.
- Overview table: M05 depends also on M04 (§8(ii), §9, §13), and M03 on M01 (`HasFunction`, transitions). No circle: M04 does not use M05.
- `exists_bounded_cousin` is stated for compact `X`; M09 asks for `IsCompact (closure S)` + `HasCompactDbar S`. M09 has its own proof (G3), so nothing breaks. The proof in M02 E would work with these hypotheses, and the change would save about 100 lines in M09. Suggestion only.

**Doubts (not errors).** (i) M05 §12(i) offers two proofs; I checked the first (Taylor) and not the second in detail. (ii) The line counts look low for M05 §3, §6 and M06 F (gluing in charts); I have no measurement.

## Checked in detail (proofs redone by hand)
- **M01** 1-8, with the signs and Jacobians of Lemma 7 and the definitions of `dbar` and `IsWeakDbarSol` in the toolkit.
- **M02** B-F: (*) after shrinking `r_w`; the constants `6rM` and `12m`; `m = 0` and infinite supremum; in E the four cases of smoothness, the cocycle identity, `‖G‖ ≤ C` with `C` independent of `c`, the sign of `G_a - G_b`. G: kernel norm `4r_j`, separation `δ_j`. `S` not connected, `S = ∅`, `K = ∅` are fine.
- **M03** 1-11: chain lemma, constants `4/ρ`, `σ/ρ`, `8/ρ`, `δ = min σ (σρ₁/2ρ)`; `p` on the frontier in (7); `z ∉ V`, `r ≤ 0`; semicontinuity and measurability with the value `0` off the target.
- **M04** 0-8: `localize` line by line (order `σ`, then `s`, `k`, `B`, `δ`; uniform in the disc and its centre); ratio lemma; both parts of `hypEDist_collar` (induction along the chain, `t_j < T < s`); `exists_dist_ratio`; completeness; `hypEDist_funnel`, `hypEDist_ends`; uniform discs; areas (`4π sinh²(a/2)`).
- **M05** 1-13: every use of the maximum principle has an explicit compact `K ⊆ W` and `W ≠ univ`; behaviour at the pole; the claim `v ≤ log(2M/|H - H z|)`; Perron step; §8 with the constant `G*/(1-θ)` independent of `z`; §10; §12 for irregular `∂V`, with truncation, countable subfamily and dominated convergence; §13.
- **M06** A-G: star refinement, one integer or real number per pair, (E1)-(E3) against the cocycle, `P` and `f`, uniformity in `z`, moving the zero from outside `S`. Sign of Prop. 4: the correction `+ g` is right.
- **Paper.** Lemma 3 is used in Lemma 5, Theorem 6 and §4 only for compact support; M02 gives this in full (linear, bounded, `C_K`). The omission of its first sentence is declared (N-12). Prop. 4 is covered, after F1. The replacement of the collar theorem gives all that M08-M16 ask, with ratio → 1 where asked.
- **Consumers.** M08 N1, N3, N8; M09 N2, N4, N5; M10; M11 N5'; M12 N2', N4', N5'; M14 N1-N6, G1-G6; M15 N4; M16 N2: provided in the form asked, except F2-F6.
- **Library.** About 95 names searched; the only wrong one is in F8. Signatures read for about 35, among them Harnack, removable singularity, Dirichlet problem, strong maximum principle, Schwarz (closed target balls), Lebesgue number, conjugate on simply connected sets, log potential, Cauchy transform, Young. They fit. The 25 Tau Ceti modules that I looked up are compiled in the store.
- **Numerics** (python, 200000 random cases each): ratio lemma, comparison of `1-|z|²`, `|a-b| ≤ 2β`, `tanh x ≥ x/2`, the bound `G*`: no violation. Area formula for `a = 0.5, 1, 3`. Annulus `0.3 < |z| < 1`, explicit Green function: `g ≤ log 1/ρ` up to rounding for `z` up to `0.9999`, consistent with §8(ii).

## Not verified
- No compilation: I read the statements of `L3*.lean`, `bpA_Core.lean` and part of the proofs, and rely on the authors for "compiled without sorry" and for the axioms.
- The proofs of the Tau Ceti theorems (Riemann-Roch, vanishing) under `exists_simple_pole`; only the route in `lemma3_route.md` was read.
- The proofs of M07-M16; I read there only the needs and the uses of M01-M06. M08-M12 changed during the review: I re-read the Needs of M08, M09 and the proof of Theorem 6 in M10; not the new M11, M12.
- G7 of M15 (marked as not proved in M05), the declared extension of M02 G to data only in `L^p`, line counts, and references [4], [10], [16] of the paper.
- The PDF was read as extracted text, not as page images.
