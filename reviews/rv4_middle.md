# rv4: review of blueprint modules M07-M12 (disc tools, extension, multiplier, dbar, interpolation, weak limits)

Read against the paper (pp. 879-885), `scratch/bpB_Skeleton.lean`, the interfaces of M01-M04 and M06, the needs of M13-M16, and the library sources.
Everything below was checked by hand unless it says otherwise. No Lean was compiled. "Skeleton" = `scratch/bpB_Skeleton.lean`.

## Verdict
- **No blocking error.** The mathematics of the six modules holds after recomputation. Lemma 10 is false as printed, the corrected form is right, and Theorem 9 does follow from B1 + Theorem 13 + Lemma 14.
- Two Lean statements lack a hypothesis that their proofs use (F1, F2). Two auxiliary statements in M12 are false as written, because of the value 0 of a Bochner integral that does not converge (F3).
- M07 ready. M08 ready after F1. M09 ready after F2. M10 ready. M11 ready (F6 is one constant). M12 ready after F3; F4, F5, F7, F8 are small.

---
## Findings

### F1. MUST FIX. M08, E6 `exists_isAssociatedWeight`: `HasFunction (closure S.carrier)` is missing
**Where.** M08 E6; Needs N1 (l. 116); skeleton, `theorem exists_isAssociatedWeight`.
**What.** The statement assumes only `hc : IsCompact (closure S.carrier)`. The proof uses N1, `k⁻¹·2/(1-|ζ|²) ≤ hypDensity ≤ k·2/(1-|ζ|²)` on a funnel. M04 proves this (`hypDensity_collar_global`) under `hc` **and** `hH : HasFunction (closure S.carrier)`.
**Failing step.** "E3' and N1 (`t = r₀`)": the lower bound in N1 needs localisation of small discs (`exists_mapsTo_of_isDisc`, M03), which needs the bounded function. N1 cannot be called.
I do not claim that the statement is false: it is probably true, but not from the Needs.
**Correction.** Add `(hf : HasFunction (closure S.carrier))` to E6 and to N1. Callers have it: it is a field of `IsGoodPair`, and for compact `X` it is `hasFunction_of_closure_ne_univ` (M02). E6₀, E9, E10 do not need it.

### F2. MUST FIX. M09, G3 `exists_glue`: the same hypothesis is missing
**Where.** M09 G3 (l. 39-56), Needs N6 (l. 105); skeleton, `theorem exists_glue`.
**What.** The hypotheses are `hd : HasCompactDbar S.carrier` and `hc`. To use `hd` the proof needs `len η ≤ B < ∞`, and the length divides by `hypDensity`.
**Failing step.** "`hypDensity` bounded below: N6". N6 is `exists_local_comparison` (M03), which has the hypothesis `HasFunction (closure V)`. Without a positive lower bound on `K₀`, `len η` may be `∞` and `HasCompactDbar` says nothing.
**Correction.** Add `(hf : HasFunction (closure S.carrier))` to G3 and to N6. Both callers (`hasMultipliers_of_ends`, `lemma10`) have it.

### F3. MUST FIX. M12, C1(c) and C2(b) are false as written (junk value of the integral)
**Where.** M12 l. 97 (C1(c)) and l. 106 (C2(b)). These are text statements, not yet in the skeleton.
**What.** `VagueDisc ν_n ν` does not force `ν` to be finite on compacts or carried by `D`, and `∫ χ dν = 0` when `χ` is not integrable.
**Counterexamples.**
- C1(c), "`ν_n ≤ b•A`, `VagueDisc ν_n ν` ⟹ `ν ≤ b•A`": take `ν_n = 0`, `ν = δ_2` (mass outside `D`). Or, inside `D`, `ν_n = 0`, `ν = ∞ • volume.restrict D`: each `χ ≠ 0` is not integrable, so both sides are 0.
- C2(b): `P_n = ∅`, `P = ball 0 1`. `count.restrict P` integrates every `χ` to 0 (not integrable, or `χ = 0`), so `VagueDisc` holds; `0 ∈ P`, but no `λ_n ∈ P_n`.

**Correction.** In C1(c) add: `ν Dᶜ = 0` and `ν K < ∞` for compact `K ⊆ D`. In C2(b) and (c) state that `P ⊆ D` is finite in compacts (part (a) gives it; (b) does not repeat it). C2(c) is true even without it, but its proof ("a bump with support disjoint from `P`") uses it.
**No damage further on.** In D2 the limit is the measure of an `IsSubharmonicWeight`, so it is carried by `D` and finite on compacts. In D1 it comes from the compactness theorem, which gives `IsLocallyFiniteMeasure`; push it forward from the subtype `D`. `IsWeakLimit` contains the finiteness of `Λ'`. So `IsWeakLimit`, Theorem 13 and Lemma 14 are not affected.

### F4. MINOR. M12, C2(a): the first route needs one more hypothesis
**Where.** M12 l. 105-107.
**What.** `TauCeti.exists_subseq_tendsto_integral_of_iSup_measure_ne_top` asks `⨆ μ ∈ S, μ K ≠ ∞` for each compact `K`. The hypothesis of C2 controls `P_n ∩ closedBall 0 s` only for `n ≥ n_s`. The earlier `P_n` may be infinite there, for example `P_n` infinite in `closedBall 0 (1-1/n)`: for each `s` only finitely many `n` are bad, but no subfamily avoids them for all `s`.
**Correction.** Add "each `P_n` is finite in compacts of `D`". The masses on `K` are then finite for `n < n_s` and uniformly bounded for `n ≥ n_s`. The only use (D1) satisfies it: the zooms of C3(a) have image with compact closure in `S`, so `Λ ∩ U_n` is finite. The second route in the text (restrictions and a diagonal) works without the change.

### F5. MINOR (missing step). M12, D1 case 1: topology of `S`
`exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn` asks `[LocallyCompactSpace X] [SecondCountableTopology X]` for the whole space. `theorem13` has neither for `X`, only `closure S` compact. The text says "S is second countable, locally compact" without proof.
**Correction.** Work on the subtype `S`: `closure S` is covered by finitely many chart sources, so `S` is second countable; `ChartedSpace.locallyCompactSpace` gives the rest. `IsLocallyBoundedOn.equicontinuousOn` is for normed spaces, so it is used chart by chart, as the text says. About 30 lines more.

### F6. MINOR. M11, I3: a lower bound for `C_P`
Step 3 states `N(h) ≤ nK + 1`. The choice of `T` gives only `N(u) ≤ C₆ℓknK/(2T) ≤ 1/(2nC_P)`, which is `≤ 1` only if `C_P ≥ 1/(2n)`. **Correction.** Take `C_P ≥ 1` (allowed: it is an upper constant).

### F7. MINOR. M12, B1 `eq_zero_of_isSampling`: values outside `S`
The statement does not assume `Λ ⊆ S.carrier`, and `HasDbarSup.exists_holomorphic` says nothing about `g` outside `S`. In Step 1, `sup_Λ |g|e^{-φ}` could then see values off `S`. The statement is true. **Correction.** Replace `g` by `S.carrier.indicator g`, or add `hΛ : Λ ⊆ S.carrier` (all callers have it).

### F8. MINOR. M12, C3(c): closed and open ball
The proof gives `|e_n x| ≤ s`; the statement says `e_n.symm '' ball 0 s`. **Correction.** Replace `s` by `(1+s)/2` at the end.

### F9. MINOR. Imports and dependencies
- M08 l. 11, 52: `IsSubharmonicWeight.exists_differentiableOn_re_approx_of_le_smul` is in `AnalysisToolkit/Weights/LocalApprox.lean`, not in `LocalEstimates`. Its hypothesis is `μ.restrict (ball a R) ≤ M • volume` with `M : ℝ≥0`.
- M00, dependency table: M08 also needs M03, and M10 needs M06.
- **Not compiled in the shared store:** I found no `.olean` for `TauCeti.Analysis.Complex.Annulus.ThreeCircles` (needed in M12 B1, Step 3), nor for its imports `Annulus.Basic` and `VerticalStrip.Basic`. Build them before M12 (`scratch/store_modules.sh`).
- M12 A2 uses `eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt`, which asks `IsManifold I ω`. The project has `IsManifold 𝓘(ℂ) 1 X`. `IsManifold.of_ne_zero` (`TauCeti/Geometry/Manifold/Complex/Analytic.lean`) gives the step; name it in the text.

### F10. MINOR. M07, Part A is out of date
It speaks of the port as future work and calls most files "not modules". According to `STATE.md` the 44 files are already ported, and as modules. Update the table, the warning on modules and Risk 1.

### F11. MINOR. Names, and the measurability of `len`
- M01 and the skeleton use different names for the same objects (`change`/`compat`, `length`/`len`, `IsDbarSol`/`SolvesDbar`). Fix one set before writing M09-M12. The authors know this.
- M10 l. 80 cites `measurable_hypDensity` for the measurability of `len`. That lemma is for one chart, and `len` uses `chartAt ℂ x`, which changes with `x`. A finite cover of `closure S` by charts and the independence of the chart are needed. Add the step.

---
## Verified in detail

**M07.** C1-C6 with constants (chord `≥ 1/3`; `2/3` in C2; `ρ₋ = arsinh √(2/b)`; at most `n` near cells; `12n < P`; separation `s/3`; with `ρ₀ = ρ₋/2` the condition on three moments is empty). D1, D2, D2', D3. The statements of the ported library used here (`multiplier_of_nodes_disc`, `exists_cells`, `lemma4_disc_quant`, `exists_separated_coloring_disc`, `theorem2_uniform`, `measClassDisc_of_le_hypArea`) have the form that is needed; in `theorem2_uniform` one `u` serves all `p`. B4: the two definitions of `dbar` and of `IsWeakDbarSol` are the same text.

**M08.** E1-E3', E5 (product rule), E6₀ and E6 (`M = πr₃²(Q+1)`, final constants), E7, E8, E9 (`Δ log(1-|z|²) = -4/(1-|z|²)²`, also numerically), E10 (`4A = A_D`, `s = 4`, `a = 2ε`). The curvature conventions are used consistently.

**M09.** G1 (winding number, factor `ζ^k`), G2, G3 except F2, G4 steps 1-6, G5 (`κ = a/8`, integral `π/(pκ)`).

**M10.** `theorem6N` steps 1-6 with constants, `theorem6`, D2, D3 (`ℓk/(2T)`), D4, D5, D6(a)-(d), in particular `coreReduction_lpNorm`. In this Mathlib `eLpNorm f = ∞` for `f` not a.e. strongly measurable, and `eLpNorm_mono` asks measurability of `f`; `MeasOn` handles this correctly.

**M11.** I1-I5, both directions of `proposition7N`, `interpN_iff_disc`, the sup instances. In `HasPP` the constant comes before `s`, as the proof needs.

**M12.**
- **A1, the counterexample to the printed Lemma 10, is correct.** Recomputed by hand and numerically: the invariant Laplacian of `φ` is 1; for `q = 2`, `k₀ = 4` the Jensen sum at `m = 8, 12, 16, 20` is 6.2, 14.1, 22.1, 30.1 against `m log 2` = 5.5, 8.3, 11.1, 13.9. And `1 ∈ A_{φ₂}(D₂)`, `Λ₂ = ∅`.
- A2 ("at least one `i`") is correct for `Λ` locally finite in `S`.
- **B1**, all three steps: `α` does not depend on `f`; `4γ - b = 1`; three circles with `r = r₃` is allowed by the library lemma. B2.
- C1: the estimates are right. `discPotentialKernel` is the renormalised kernel, which decays like `(1-|ζ|²)²`; the plain Green potential would diverge.
- C2(c), C3(a)-(g) (`tanh 1 > ½`, `b = 64C`), D1, D2 (end: `m/2 ≤ m/4`), E, F.
- **Theorem 9 = B1 + Theorem 13 + Lemma 14**: both directions checked. Lemma 10 is not used.

**Library names.** Every external name cited in M07-M12 was searched for in Mathlib, Tau Ceti, the toolkit v0.2.0 and the ported library; all exist. I read the hypotheses of the main ones: three circles, Dolbeault lemma, `montel`, Ascoli, the vague compactness theorem, conformal Laplacian, `norm_cauchyTransform_le_of_support_subset`, `enorm_le_max_mul_eLpNorm_ball`, `eLpNorm_mono`, `eLpNorm_add_le`, `eLpNorm_const_smul_le`, `eLpNorm_lim_le_liminf_eLpNorm`, `exists_analyticOnNhd_ball_re_eq`, `IsWeakDbarSol.exists_differentiableOn_ae_eq`.

**Interfaces.** M02 (`hasCompactDbar`), M03, M04 and M06 (`hasBlaschke`) give what is used, with `HasFunction` where stated. The needs of M13 (N1, N2), M14 (E3, E3', `unitDisc`), M15 (N1-N3) and M16 (N3, N4, Prop. 7 for `L^p`) are served with the right quantifiers.

**Paper.** Lemma 5, Theorem 6, Proposition 7, Theorem 9, Theorem 13 and Lemma 14 correspond to the print. The deviations are justified: smooth data in Theorem 6, the factor `ζ^{-k}`, any `t` in place of the geodesic, the corrected Lemma 10, B1. The slips recorded in the notebook, N-06 to N-09, are real.

---
## Not verified
- No Lean was compiled: not the skeleton, not the claim that the port of the 44 files builds, not the corrected statements proposed here.
- The proofs of M01-M04, M06 and M13-M16 were read only as far as their interfaces. In M05 I read only the hypotheses on `V`.
- The proofs inside the ported library (only the statements were read).
- `.olean` files: only the Tau Ceti modules named in M12 and a few others were looked for, not all imports of M07-M12.
- The hypotheses of the less central library lemmas (for example `exists_preimage_norm_le`): only the existence of the name was checked.
- E6 without `HasFunction` (F1): neither proved nor refuted.
- The line estimates.
