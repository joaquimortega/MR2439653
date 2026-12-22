# rv3: review of M13 DiscDensity, M14 Densities, M15 Main, M16 Lp

Independent referee, 2026-12-22. Versions read: M13-M16 of 15:50 (not changed during the review); M02-M12 as they were around 16:01-16:03. M07-M12 were being edited meanwhile, so provider claims refer to that state.
Method: the proofs of M13-M16 followed by hand; a few constants (A1-A4, `c₀`, B1 case 2, B3, D5) also checked numerically (Python, outside the project); library lemmas looked up in the sources. **No Lean build was run.** Labels: [hand], [num], [src] (read in the source), [doubt].

## Verdict
**I found no false statement and no wrong constant in M13, M14, M15 or M16.** The normalization agrees with Seip's thresholds. The defects are in the interfaces: hypotheses that are missing, too strong, or in a form that the consumer cannot use. None changes the mathematics; F1-F6 have to be fixed before the files are written, because the statements are used by other modules.

| Module | Verdict |
|---|---|
| M13 | ready after fixes (F3, F4, F5) |
| M14 | ready after fixes (F1, F2, F7) |
| M15 | ready after F1; its proof of Theorem 1 is complete given M11, M12, M13, M14 |
| M16 | not ready as written: Theorem 17 and P7p must be aligned with M10, M11 (F2, F5, F6). The mathematics is right |

---
# Findings

### F1. MUST FIX. M14 and the lemmas of M15: hypotheses of the providers are missing
*Where.* `scratch/bpC_M14.lean`, `bpC_M14b.lean` (`variable` lines, section `Needs`, all theorems with `include hS`); M14 "Needs: All for `S : FiniteSurface X`, `closure S.carrier` compact"; section `M15` of the skeleton.
*What.* The only hypothesis is `hS : IsCompact (closure S.carrier)`. [src] The providers ask more:
- M03 (from item 7 on) and M04 (all statements): `HasFunction (closure S.carrier)`;
- M05 (all statements): also `[PreconnectedSpace X]` (the maximum principle, step 2, uses that `X` is connected).

So N3-N6, G1-G6, `mass_lower`, `shell_estimate`, both `_iff` theorems, `density_iff_disc`, `uniform_discs`, `lipschitz_weighted` cannot be derived from the interfaces in the stated generality. They are probably still true (`S` lies in one component; a relatively compact open set of a noncompact Riemann surface has such a function), but that is not available: M02 proves `hasFunction_of_closure_ne_univ` for compact connected `X` only.
*Correction.* Add `[PreconnectedSpace X]` and `(hH : HasFunction (closure S.carrier))` to the `variable` line, `include hS hH`. For Theorem 1: `closure S.carrier ≠ univ`, as the collars contain points with `‖ζ‖ > 1`. For `unitDisc`: `H = id`. M15 should list `IsGoodPair` (M10, D5) in its Needs, since `interpolating_iff_disc` and `theorem9` take it; it contains `hH`.

### F2. MUST FIX. M14 asks for a weight `φ`; M16 applies it to a measure without one
*Where.* `hw : IsWeight S.carrier φ μ` in `upperDensity_lt_one_iff`, `one_lt_lowerDensity_iff`, `C3`, `C4`, the two `…_of_LC…`, `density_iff_disc`; consumer: M16, Theorem 16, step 5, with `μ = ν/p`.
*What.* M16 deliberately does not provide a function with Laplacian `ν`, so the M14 theorems cannot be applied. M16 says so in the text ("state M14 for a measure `μ` with `HasBoundedLaplacian` and no `φ`"), but the statements of M14 were not changed.
*Checked.* [hand] No step of B, C, D, E of M14 uses `φ`; only `c₁A ≤ μ ≤ C₁A`, and M08-E3' gives the bounds in the collar charts from `HasBoundedLaplacian` alone. `μ Sᶜ = 0` also follows from `HasBoundedLaplacian`, if countably many charts cover `X` (clear for compact `X` and for the disc).
*Correction.* Delete `φ`, `hw` (and `φ'`, `hw'`) from these statements.

### F3. MUST FIX. M13-A5 is stated only for `IsDW`, but M14 needs it for a push-forward
*Where.* `theorem A5 (h : IsDW c C φ μ)`; used in M14-D1 step 4, D1 end, D2, and for the bound `F ≤ C_R` in C2.
*What.* There the measure is `push i s₀ μ`. It is 0 on `{‖ζ‖ ≤ s₀}`, so `c • areaD ≤ μ` fails for every `c > 0`, and it is not the Laplacian of a weight on `𝔻`. `A5` cannot be applied.
*Correction.* State A5 for a measure, in two parts: (upper) `μ ≤ C • areaD` gives the three upper bounds; (lower) if `c • areaD.restrict {w | dd z w < R} ≤ μ` then `ofReal (c (R-2)) ≤ discMass R μ z`. The constants are right: `2c log cosh(R/2) - c/π ≥ c(R - 1.71)` [hand]. The `IsDW` version is a corollary.

### F4. MUST FIX. M13, D1, D7 and F1: the order is circular for `p = ∞`
*Where.* `theorem D1 … (hΛ : LocFin Λ)`; `D7` takes `IsInterpWith ∞ φ Λ K`; Part F, F1 "interpolating ⟹ D7".
*Failing step.* In `disc_interpolating_iff` (→), `Λ ⊆ 𝔻` is arbitrary. D7 needs the constant `K`; `K` comes from D1; D1 needs `LocFin Λ`; and `LocFin` is obtained from separation, the conclusion of D7. The remark in M15-L3 ("gives M13 D1 for `p = ∞`") does not help: M15 imports M13.
*Correction, either:*
- (a) a lemma `IsInterpolating 𝔻 φ Λ → LocFin Λ` [hand]: if `Λ ∩ K` is infinite, `K ⊆ 𝔻` compact, take different `λ_n ∈ Λ ∩ K`, `λ_n → λ* ∈ K`, and data `(-1)^n` at `λ_n`, 0 elsewhere. The norm is finite, as `φ` is bounded on `K`; no function continuous at `λ*` has these values. About 20 lines;
- (b) take the constant from M11-I1 with `D = supNorm Λ φ`, which has no finiteness hypothesis, and put I1 in a file that M13 can import. M11 now proposes such a file (`Norms.lean`). Then `Norms` must be added to the imports of M13, and to the dependency column of M00.

Also needed in both cases: a lemma that passes from `supNorm Λ φ v < ∞` to `eLpNorm (wt φ v) ∞ (cnt1 Λ) < ∞`. In this Mathlib `eLpNorm f p μ = ∞` if `f` is not a.e. strongly measurable [src, `LpSeminorm/Defs.lean:101`], so one must first show that every function is a.e. strongly measurable for `cnt1 Λ`, `Λ` countable. The same lemma is used in C8, D1, D3, D4.

### F5. MUST FIX (for M16 and M11). M13-D2 is needed in local form
*Where.* `D2` and `theorem D2_plancherel`: hypothesis `MemP p φ f`, `f` holomorphic on all of `𝔻`.
*What.* P7p (M16) uses it for `u` holomorphic only on the discs `D(λ,δ')`, `λ ∈ Λ_τ`, and M11 (`HasPP`) says the same: "state it there with this hypothesis". The function `u` there solves `∂̄u = Σ f_i ∂̄X_i ≠ 0`, so it is not in `MemP`.
*Correction.* [hand] The proof only uses `f` on `D(λ,1/2)`. State:
`DifferentiableOn ℂ f (𝔻 ∩ {z | dd z λ < 1/2}) → (1-|λ|²)^{1/p}|f λ|e^{-φ λ} ≤ C_D ‖1_{D(λ,1/2)} f e^{-φ}‖_{L^p(dm1)}`, then the sum for `f` measurable and holomorphic on the union of the discs. `D2_plancherel` is a corollary. The library lemma `enorm_le_max_mul_eLpNorm_ball` asks `q ≠ ∞` [src]; treat `p = ∞` apart (one line).

### F6. MUST FIX. M16: Theorem 17 is announced for measurable forms, but nothing provides it
*Where.* M16, "Statement (sk)": `∀ ω : Form01 X, (measurable) → … ∂̄u = ω weakly`; it is not in the skeleton.
*What.* M10 (now `theorem6N` with D6) and M02-G are for **smooth** forms, and M02 says explicitly that data only in `L^p` are not provided. The paper says "for any (0,1)-form ω … whenever the right-hand side is finite", without regularity.
*Correction.* State Theorem 17 for smooth forms with a classical solution, and record it in NOTEBOOK.md as a restriction, together with that of Theorem 6. This is enough for Theorem 16, whose data are `f ∂̄X`. Write the Lean statement and elaborate it.
*Related, same severity.* M16 still contains its own proofs of Theorem 17 and P7p and asks for N5 (M02) and N4 (M09); meanwhile M10-D6, M09-G5, M08-E10 and M11 (`interpN_iff_disc`, I4) do all this with the norm as a parameter. The two plans use different constants, cut-offs and statements. Choose one, and reduce M16 to: the instances, `theorem17`, `theorem16`, `exists_isHypArea`. If the version of M16 is kept: in step 1 the datum `ω_i` is cut off sharply at `|ζ| = s₀`, so `u_i` is smooth only on `{|ζ| > s₀}` and only after a change on a null set; this must be said before "`ω_k` smooth" is used in M02-G.

### F7. MUST FIX (small). M14-B4: one of the two proofs offered is not valid
*Where.* B4: "move `λ` to 0 by a Möbius map; the sub-mean inequality is preserved, being local for the continuous function `P_i` off the pole, **or** …".
*What.* `P_i` need not be continuous at `∂V`; M05 says "continuity at `∂V` is false in general and not claimed", only lower semicontinuity. The equivalence between the local and the global sub-mean inequality needs upper semicontinuity, and the discs `D(λ,δ')` can cross `∂V`.
*Correction.* Keep only the second alternative [hand]: `ball λ (c_δ(1-|λ|²)) ⊆ D(λ,δ')`, G2 on the Euclidean circles centred at `λ`, polar coordinates, and `areaD ≥ 4(1+c_δ)^{-4}(1-|λ|²)^{-2} dm` or a similar bound there. (Averaging the members `v` of the family, which are continuous off the pole, would also work.)

### F8. MINOR. `DbarEstimate` is never discharged in Lean
`disc_interpolating_iff`, `disc_sampling_iff`, `disc_interpP_iff` have no hypothesis `hD`; so a theorem `dbarEstimate : DbarEstimate` is needed. M07-D3 provides the content (real constants `a, b`, `hyperbolicArea`; here `c, C : ℝ≥0`, `areaD = 4 • hyperbolicArea`). Say who writes the translation (about 15 lines); with `a = 4c`, `b = 4C` it fits.

### F9. MINOR. Edge cases of the statements
- M14 `G1` is stated for all `w`, M05 for `w ≠ z`. True at `w = z` (all values are 0: the family is unbounded there, and the real `sSup` is 0), but it needs a line, or add `w ≠ z`.
- M13-N3: "for `w ≠ z`, `green (hypDisc 𝔻 z r) z w = gR r (dd z w)`" must say `z, w ∈ 𝔻`; for `‖w‖ ≥ 1`, `dd` is junk. All uses have `w ∈ 𝔻`.
- C2 has `ε < 1`, C3 of M14 and E3 have `ε < 1`, but `interp_of_discSum_le` and the `_iff` theorems of M14 only have `ε > 0`. Replace `ε` by `min ε (1/2)` in the proofs; the hypotheses are monotone in `ε`.
- `IsHypArea`, `funnel`, `core` are defined in M14 but used by M04, M05, M08, M10. Move them to M04 (M04 already proposes it).

### F10. MINOR. Modules
M07 says that the 44 vendored files are not `module`s and that a file importing them cannot be a `module`. All skeletons of M13, M14 start with `module` and `public import`. M13 imports M07, M14 imports M13 (Part A), M15 imports all. Either split Part A of M13 into a file that does not import M07, or do not use `module` from M13 on. Decide before writing.

---
# Verified in detail

**Normalization and thresholds.**
- `A4`: `∫ gR R dA = 4π log cosh(R/2)` [hand, num: R = 1, 2, 5, 9, relative error below 1e-9]. `c₀ = 1.517 ≤ 2` [num].
- `φ = -α log(1-|ζ|²)`: `μ = α areaD`, `F_R = 2α log cosh(R/2) + O(1) ~ αR`; Jensen with `|f| ≤ e^φ` gives the same main term. Critical value 1, factor `1/π` right [hand].
- Seip's lattice `a^m(bk+i)`: Lean density `2π/(α b log a)`, so interpolation iff `b log a > 2π/α`, sampling iff `<`, as in Seip's theorem [hand]. The quotient `N_R/F_R`, sampled at 12 random centres for three lattices, gave at R = 12 the ranges 0.95-1.20, 0.96-1.00, 2.88-3.01 against the predicted 1, 1, 3.02 [num]. This is only a rough check: the range for the first lattice did not shrink from R = 9 to R = 12, so no rate is claimed.
- `L^p`: `|f|^p e^{-φ}dA = 4|f e^{-Φ}|^p dm/(1-|z|²)` and `|v|^p e^{-φ} = |v e^{-Φ}|^p(1-|λ|²)` with `Φ = (φ + log(1-|z|²))/p`. With `φ = nφ₀` the condition is `D⁺ < (n-1)/p`, the known threshold of `A^p_{n-2}`, also for `p = 1` [hand].

**M13.**
- A1-A3 [hand, num: 4·10⁵ random triples, no violation]; constant 4.1 in A3 (value 4.086). A5, A6.
- B1 (cancellation of `log‖z-w‖`, sign), B2, B3 [hand, num], B4.
- C1 (including `d = 1/2`, where `kap = 0` and `q ≤ 4`), C2 (order `R`, then `θ`), C3, C4 (sign), C5 (constant `2C log cosh((R+1)/2)`).
- C6: all point masses cancel; `ω = (2π/a)(M_q - S_q)dA`; bounds `εc/2` and `C`; (a) uses `G ≥ 0`, (b) uses `V ≥ 0`; extension of `τ₁` across `Λ` (simple zeros, removable quotient).
- C7-C9: one `K` for all `p`; values at `λ`.
- D2-D4: `η₀` and `K'` do not depend on `z`; `e` injective; `e''Λ₁` is `δ/2`-separated. D5: mass of the ring 1.97, 2.65, 3.11 for R = 1, 2, 5 [num]; no loss in `R`. D6: the weight `φ̃` that absorbs the Möbius factor of `dm1`; strict factor `1 + η/2`. D7 (the lemma itself).
- E1-E3 (`2 log cosh(d/2) ∈ [d - 2 log 2, d]`). E4: `log 8`, contradiction, one radius. E5: `|f_t| = e^{φ+M}`, `M ≤ C(R - d)`, the disc of radius `L+2` fits, numbers 3/8, 1/4, 1/8; `m₀` independent of `t`. E6 (average over a circle that may contain points of `Λ`). E7: constants `2K`, `4K`; moved points stay beyond 1/2; strict factor `1 - η/9`.
- F1-F4, limsup and liminf (`upperDensity_lt_iff`, `lt_lowerDensity_iff` [src]), empty and finite `Λ`.

**M14.**
- A1-A5.
- B1: three cases. Case 2 also [num]: with `s₃ = 0.6`, the minimum over the admissible `z` of `E₀` is 4.0, 11.6, 26.6, 56.6 for r = 20, 40, 80, 160, against `r/4 - C'`. Case 3: minimum principle also when `z ∈ W`; the integral `≥ 2πs₃[log((1-s₃)/(1-ϱ)) - 1]`.
- B2: position of the shell, signs in step 5, `C*` independent of `η'`, so the choice of `η'` is not circular. B3; B4 with F7.
- C1-C5: fixed radius, good and bad points, one radius is enough, order of the constants. The averaging is right also when `D_S(z,r)` meets the core or is not simply connected.
- D1, D2: `(1+η)²R ≤ R+1` for `η = 1/(4R)`; `ε` does not depend on `R`; `s` does. E1-E3 (`(1-ε)(1+ε/4) ≤ 1-ε/2`).
- The remark on p. 885 (N-03) is right.

**M15.** L1-L5, both directions of (A) and (B). In L2 the pulled-back measure has only the upper bound; this is enough, since `lipschitz_wt` allows `c = 0`. The way out: G7 has the right sign and constant.

**M16.** Statement of Theorem 16 (`ν` = Laplacian of `φ-φ₀`), steps 1-6 given F2; step 4 needs the ratio of areas `→ 1`, provided by `area_collar_ratio`; exponent `ε'-1` in Theorem 17, step 3; the iteration in P7p (`C_P` independent of `τ`).

**Library.** All Mathlib, Tau Ceti and AnalysisToolkit names quoted in the texts of M13-M16 exist [src]. I read the statements of about 30 of them; they have the form that the proofs need, except for `q ≠ ∞` (F5). `OC.theorem2_uniform` and `OC.measClassDisc_of_le_hypArea` are as described: one `u` for all `p`, constant uniform in the class. The `.olean` files of the five Tau Ceti modules exist, that of `Poisson.Integral` does not.

**Providers.** M04 gives N3-N6 of M14 and N4 of M15 with the right quantifiers; M03 gives N1, N2; M05 gives G1-G6 (up to F1, F9); M08 gives M13-N2, M15-N1, M16-N3 (E10); M11 `interpolating_iff_disc` and M12 `theorem9` give N2, N3 of M15; M07-D3 gives N1 of M13.

**Paper.** Theorems 1 and 16 correspond to pp. 877 and 885 with the corrected factor; Theorem 17 up to F6. The deviations (own proof of the disc theorems, averaging for the core, `ν` in place of `φ₀`) are justified.

---
# Not verified
- No statement was elaborated or compiled by me; "elaborates" is the claim of the author.
- The proofs inside the providers (M02-M12) were read only as far as needed for the statements. In particular `localize` (M04), G3 and G4 (M05) and Theorem 9 (M12) carry much weight and need their own review.
- V1 and V2 of M15 only in outline. Sizes in lines: no opinion.
- The port of the 44 files of MR1949832 to v4.37. [doubt] The meaning of `eLpNorm` for non-measurable functions may differ between the two versions; if so, the port of `theorem2_uniform` must also show that `u` is measurable (it is locally integrable, so this should be easy).
- The models in MR1655834 quoted in D1, D3: they exist; I did not compare hypotheses.
- `exists_isHypArea`: read, not checked in detail.
