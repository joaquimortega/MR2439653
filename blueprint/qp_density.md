# Quality pass: Density and Main

## Changed
- All declarations over 100 lines are split into private lemmas with doc comments (BadTools,
  Distance, DistanceTools, GlobalToLocal, Green, LocalToGlobal, LowerTools, ShellTools);
  `exists_averaging_setting` (MeanValue) is shortened. D1/D2 and C3/C4 now share steps.
- Basic: two private lemmas replaced by Mathlib (`IsOrderedSMul.smul_le_smul_right`,
  `Measure.map_mono_of_aemeasurable`).
- `measurableSet_far` moved from ShellTools to GreenTools and reused in BadTools.
- Redundant imports and one unused hypothesis of a private lemma removed; some doc comments.

## Checked
- Group, `Main`, `Final`, `Lp.*` and the root module build with no errors or warnings.
- `check_statements.py impl-complete`: only the two removed private lemmas are reported.
- Unused explicit hypotheses of private lemmas: scan of the elaborated terms.

## Kept
- `Density.measurable_gR_dd` (GlobalToLocal, private) repeats the private `measurable_gR` of
  Disc/Kernel.lean (another group): make that one public and use it.

## Candidates for a common library
- Density/BadTools.lean, `ofReal_two_pi_mul_le_of_le_circleAverage`: `0 ≤ Q`,
  `q ≤ circleAverage Q l x` give `ofReal (2πq) ≤ ∫⁻ θ in Ioc 0 (2π), ofReal (Q (circleMap l x θ))`.
- Density/BadTools.lean, `ofReal_pi_mul_sq_le_setLIntegral_ball`: that bound on all circles of
  radius `< ρ` gives `ofReal (πρ²q) ≤ ∫⁻ ζ in ball l ρ, ofReal (Q ζ)`.
- Density/LowerTools.lean, `ofReal_integral_le_lintegral`: for integrable real `f`,
  `ofReal (∫ f) ≤ ∫⁻ x, ofReal (f x)`.
- Density/GlobalToLocal.lean, `tsum_subtype_le_add`: if each `x ∈ A` with `f x ≠ 0` is in `B` with
  `f x ≤ g x`, or in `E` (`encard ≤ N`) with `f x ≤ M`, then `∑_A f ≤ ∑_B g + N * M`.
