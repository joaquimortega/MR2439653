# Quality pass: WeakLimits, Blaschke, Cousin

## Changed
* Q4: no declaration of the group is over 100 lines. The long proofs were split into private lemmas, each with a doc comment (`Potential`, `PointSets`, `Lemma10`, `Zoom`,
  `Theorem13/Necessity` and `Sufficiency`, `Blaschke/OneZero`, `Periods`, `Cover`, `Cousin`). `Periods` has a new private definition `CollarCover.cocycle`.
* Q5: the 14 private declarations of `Potential` have doc comments.
* Q1/Q2: removed three private lemmas, using `TauCeti.one_sub_sq_norm_pos_of_norm_lt_one`, `setIntegral_eq_zero_of_forall_eq_zero` and `IsWeight.continuousOn`.

## Checked and kept
* Q1: the general private lemmas were searched by keyword (not all with `exact?`) in Mathlib, Tau Ceti and AnalysisToolkit.
* Q3: a scan of the group's theorems found no argument that neither the proof nor the statement uses. Imports were not reviewed.

## Duplicates with other groups (listed only)
* `exists_norm_deriv_smoothTransition_le` (`WeakLimits/Theorem13/Necessity`) and `exists_abs_deriv_smoothTransition_le` (`CutOff`): the same bound.
* `IsWeight.continuousOn_surface` (`Interpolation`) repeats `IsWeight.continuousOn` (`Extension`).
* `one_sub_sq_pos` (`Disc/Local`) is `TauCeti.one_sub_sq_norm_pos_of_norm_lt_one` for `z ∈ 𝔻`.

## Candidates for a common library (file, name, statement)
* `WeakLimits/Lemma10`, `isPreconnected_annulus`: for `0 ≤ r`, `{ζ : ℂ | r < ‖ζ‖ ∧ ‖ζ‖ < 1}` is preconnected (any outer radius would serve `Blaschke/OneZero` too).
* `WeakLimits/Theorem13/Necessity`, `norm_dbar_le_norm_fderiv`: `‖dbar χ w‖ ≤ ‖fderiv ℝ χ w‖`.
* `WeakLimits/Theorem13/Necessity`, `exists_norm_deriv_smoothTransition_le`: `deriv Real.smoothTransition` is bounded.
* `WeakLimits/Theorem13/Sufficiency`, `exists_subseq_tendsto_of_shrinking`: Montel for holomorphic functions on discs of radius `ρ n → 1`, with convergence along sequences of points.
* `WeakLimits/Theorem13/Sufficiency`, `tendsto_apply_of_tendstoUniformlyOn`: uniform convergence on the smaller discs passes to sequences of points.
* `Blaschke/OneZero`, `exists_quotient`: a holomorphic function with at most one zero, at `a` and simple, is `(z - a) Q` with `Q` zero-free.
