# Quality pass, group interp (Dbar, Interpolation, Multiplier, Lp, Norms, CutOff, GoodPair)

## Changed
* Q4: the 16 declarations over 100 lines are split into private lemmas with doc comments; no
  declaration of the group is now over 100 lines and no argument is replaced.
* Q2: `Form01.coeff_eq_zero_of_length_eq_zero` moved from `LpNorm/Local` to `Dbar/Local` and
  `measOn_lengthC_of_isOpen` from `Interpolation/Ends` to `Dbar/Local`; the private
  `coeff_eq_zero_of_length` is deleted (the only item `check_statements.py` reports) and
  `measOn_lengthC` follows from the general lemma. New public `exists_compact_compl_funnels`
  (`Multiplier`), used in `Multiplier`, `Dbar` and `MultiplierLp` in place of three copies.
* Q1: a monotonicity lemma for `a • μ` is replaced by `IsOrderedSMul.smul_le_smul_right`.

## Checked and kept
* Q3: `#lint only unusedArguments` reports nothing in the files of the group.
* Q5: all declarations of the group have doc comments.
* `Dbar/Local.collar_symm_mem` (private) restates lemmas of `Collar/Basic` in one step; kept.
* Imports were not checked systematically (`lake shake` was not run).

## For other groups or a later pass
* `dbar_finsetSum` is private both in `Lemma3.lean` and in `LpNorm/Local.lean`: keep one, public.
* `Density/DistanceTools.collar_symm_mem` is close to `FiniteSurface.mem_collar_target`.
* `Green/Subharmonic.isHarmonicOn_poissonMod` has an unused instance argument `IsManifold`.
* The compactness of an annulus `{a ≤ ‖ζ‖ ≤ b}` is proved inline in several files.

## Candidates for a common library
* `LpNorm/Basic.lean`, `eLpNorm_smul_measure_le`: for `1 ≤ p` and `c : ℝ≥0`,
  `eLpNorm F p (c • m) ≤ max 1 c * eLpNorm F p m`.
* `LpNorm/Local.lean`, `dbar_finsetSum`: `dbar (∑ j, a j) z = ∑ j, dbar (a j) z` for functions
  differentiable at `z` (for AnalysisToolkit).
* `Multiplier/Annulus.lean`, `exists_zpow_mul_exp`: a holomorphic function without zeros on an
  annulus is `ζ ^ k * exp (L ζ)`.
* `Multiplier/Annulus.lean`, `exists_zeroFree_annulus`: a nonzero holomorphic function on an
  annulus has a thinner zero-free annulus between any two given radii.
* `MultiplierLp.lean`, `integrableOn_one_sub_norm_sq_rpow`: `(1 - |z|²)^(α-1)` is integrable on
  the unit disc for `α > 0`.
