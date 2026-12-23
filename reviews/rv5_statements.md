# rv5: review of the Lean statements (branch scaffold)

Read: every `.lean` file under `port/FiniteRiemannSurfaces/`, NOTEBOOK.md, rv1-rv4, blueprint M01-M16 (last part of M14 only through the Lean files), the paper as extracted text.
"Lean" = elaborated by me; "hand" = argument on paper only. The test file (compiles, no errors) is `/tmp/claude-1000/s/889324249558/scratchpad/rv5/Refute.lean`. No project file was changed.

**Verdict.** Two statements must be changed. I found no other false statement. `Theorem1A`, `Theorem1B`, `theorem16`, `theorem17` state the theorems of the paper, up to the notebook entries and the small differences in m1-m3.

## MUST FIX

### F1. `Disc/Sufficiency.lean`, `FRS.Disc.C4`: the term `- χ w` is inside the integral
The right side has no `∂`, so the body of `∫ z in 𝔻, …` extends over ` - χ w`. Checked in Lean: the right side is by `rfl` equal to `∫ z in 𝔻, (… * χ z - χ w)`, and for `g` integrable on `𝔻`
`(∫ z in 𝔻, g z - a) = (∫ z in 𝔻, g z) - π * a`.
The identity needed (M13, C4) is `(∫ K χ) - χ w`. The two differ by `(π - 1) χ(w)`.
*False (hand):* the identity of M13 C4 is right (kernel recomputed), and a `q` as in the hypotheses exists (C1, C3); so the statement as written fails for every test function `χ` with `χ w ≠ 0`.
*Use:* the cancellation of the point masses in C6. *Same slip* in the Lean block of `blueprint/M13_DiscDensity.md` (line 407).
*Proposed (elaborates):*
```lean
      (∫ z in 𝔻, 4 * qk q z w / ((1 - ‖z‖ ^ 2) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) * χ z) - χ w := sorry
```
I looked at every other integral and `∑'` in the files for the same slip and found none.

### F2. `Norms.lean`, `FRS.IsInterpN.exists_const` (I1): `[BorelSpace X]` and `[IsManifold 𝓘(ℂ) 1 X]` are missing
`#check` shows only `TopologicalSpace`, `ChartedSpace`, `MeasurableSpace`. **The statement is refuted in Lean**: `Rv5.exists_const_false` derives `False` from it (axioms: propext, Classical.choice, Quot.sound).
*Counterexample:* `X = ℂ` with the σ-algebra `⊥`, `V = ball 0 1`, `Λ = Λ₀ = {0}`, `D v = ‖v 0‖ₑ`, `N f = (⨆ x ∈ V, ‖f x‖ₑ) + (if f 0 = 0 then 0 else 1)`. For `⊥`, `MeasOn V f` forces `f = 0` on `V`, so the axioms of `IsWeightedNorm` say almost nothing.
Interpolation holds with constants, but `1 ≤ N ≤ K ‖v 0‖ₑ` fails for small `v 0`.
*`IsManifold` (hand, no counterexample):* without it `MDifferentiableOn` at each point sees only `chartAt x`, so a locally uniform limit of holomorphic functions need not be holomorphic; the completeness step of the proof of I1 has no justification.
*Proposed (elaborates):*
```lean
theorem IsInterpN.exists_const [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] {V Λ Λ₀ : Set X} (hV : IsOpen V) …   -- the rest unchanged
```
The modules that need it (Interpolation, LpNorm, Main, Lp, Disc) work with both instances. The other statements of Norms.lean do not need them.

## MINOR

Differences with the paper that NOTEBOOK.md does not list:
- **m1.** `theorem17`: the paper writes `C = C(p, S)`; in Lean `C` comes after `φ, ν, ε, M`, so it may depend on `φ`. It must depend on `ε, M` in any case. Same reading as Theorem 6.
- **m2.** `IsWeight` asks that `φ` is continuous; the paper says only subharmonic with bounded Laplacian.
- **m3.** `theorem16`, `theorem17`: the hypothesis is `Δφ = A + ν`, `εA ≤ ν ≤ MA`, and the density is that of `ν = Δ(φ - φ₀)`; the function `φ₀` does not appear. Explained only in M16.

Interface announced in the blueprint, not in Lean. Nothing is false, but the consumers have to prove these first:
- M05: `measurable_green`, `IsSubharmonicOn.le_of_compact`, `IsSubharmonicOn.le_circleAverage` (from the comparison of names; all other names declared in the Lean blocks of M01-M16 exist).
- Stated in prose only: M08 E3' (`HasBoundedLaplacian` in charts of the maximal atlas; used by `N5_mu` and `exists_isAssociatedWeight`), E8; M09 G2, G5; M10 D3, D6(c), D6(d); `IsLocallyLebesgue S.carrier A` from `IsHypArea`; M11 I2, I4, I5 and the `L^p` instance of `IsInterpSetting`; M16 `upperDensity_const_mul`.

Harmless: `gR 0 d` is a junk value, every use has `R > 0`; `3 ≤ R` in `LCp_of_measure_close` is not needed.

## Verified in detail (hand)
- **Defs.** All instances are in the signatures of `Theorem1A`, `Theorem1B` (seen with `#check`); cut-off `1/2 < d < r`; factor `1/π` as in N-01.
- **Changes asked by rv1-rv4** are in place: rv1 F1; rv2 F1-F6, F8; rv3 F1-F6, F8; rv4 F1, F2.
- **Forms, Lemma3, Metric, Collar, Green, Blaschke:** each statement, with points off `V`, `z = w`, `r ≤ 0`, empty or non-connected sets, `V = univ`; no error.
- **`exists_bounded_cousin`:** proof redone from the hypotheses given; `C` does not depend on the cocycle.
- **Extension, GoodPair, Multiplier, Dbar, Interpolation, WeakLimits, LpNorm:** order of quantifiers, supports, casts of `p`, sign and factor in `IsSubharmonicWeight_sub_area`; `exists_disc_weight_Lp` gives what Theorem 16 uses. `IsWeakLimit` contains the finiteness asked in rv4 F3.
- **Disc:** A-F except C4. Constants recomputed by hand: A2, A3, A5, torsion, the kernel of C4, ring mass in D5. `p = ∞` and empty `Λ` considered.
- **Density:** N, G, A, B, C, `LCp_of_measure_close`, the `_iff` theorems, `density_iff_disc`; the constant of `B4_mean` recomputed.
- **Main, Lp:** the statements needed for Theorem 1 (A), (B) and Theorem 16 fit together at the level of the interfaces.

## Not verified
- Most of this review is by hand. In Lean I checked only F1 (parsing), F2 (refutation), the two proposed statements, and the elaborated types of 17 declarations. No numerical computation.
- The proofs that exist in the files and the vendored library were not reviewed; the blueprint proofs only as far as needed to judge the statements. M01-M06 were read after the statements, M07 without a part of D3.
- The paper was read as extracted text, not on the page images; formulas could be damaged by the extraction.
- A statement judged true here is not proved: an error of a constant in Disc or Density that needs a full proof to appear is still possible.
- The branch moved during the review. `Forms.lean` was split into `Forms/{Basic,Smooth,Weak}.lean` (commit `2862434`): I compared the declarations with the version I had read, no statement changed. The 19 new lemmas have no `sorry`; I only looked at their statements.
  Uncommitted changes by someone else in `Forms/Weak.lean`, `Lemma3.lean` and `Lemma3/` (proofs of Lemma 3) were not reviewed. The rest is as in `998418a`.
