# Quality pass: Disc, part B (Tools, Sampling*, Suff*, Sufficiency)

## Changed
* No declaration of the group is over 100 lines. Split, with private lemmas for the steps:
  `exists_multiplier_disc`, `false_of_peak`, `cutoffDisc`, `exists_sep_discMass_le`,
  `discMass_le_ofReal_potential`, `small_at_zero`, `interp_of_discSum_le`, `exists_smooth_kernel`,
  `exists_smooth_interp`, `exists_tau`, `exists_zeros_comparable`.
* The reduction of the sum of radial potentials to a finite sum, proved three times in
  `SuffWeight`, is one lemma.
* Private `tanh_strictMono'` replaced by `Real.tanh_strictMono`; `tanh_pos_of_pos`, `dd_self` and
  `AnalysisToolkit.contDiff_dbar` used instead of proofs by hand.
* No public statement or name changed. `SamplingAux` and `SuffPotential` are unchanged.

## Checked and kept
* `enorm_le_of_norm_le`, `contDiff_mul_of_tsupport_subset`: `exact?` over Mathlib finds nothing.
  `tsum_indicator_const`: `exact?` times out; a keyword search finds no such lemma.
* The other private lemmas are about the objects of the paper; they were not searched one by one.
* The private `exists_correction` of `SamplingSufficient` and of `Sufficiency` only share a name.
* Imports were not minimised.

## For other groups
* `Disc/Kernel.lean`: private `tanh_lt_tanh` repeats `Real.tanh_strictMono`.

## Candidates for a common library
* `SamplingKey.contDiff_mul_of_tsupport_subset`: `v` smooth with `tsupport v ⊆ ball 0 t` and `f`
  holomorphic there imply that `v * f` is smooth.
* `SuffKernel.tanh_sq_le_tanh_sq`: `0 ≤ x → x ≤ y → tanh x ^ 2 ≤ tanh y ^ 2`.
* `Sufficiency.enorm_le_of_norm_le`: `‖x‖ ≤ K * ‖y‖ → ‖x‖ₑ ≤ K * ‖y‖ₑ`.
