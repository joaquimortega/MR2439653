# Quality pass, group disc (Disc/Basic ... Disc/Density, 11 files)

## Changed
* Q4: the 11 declarations over 100 lines are split into private lemmas with doc comments
  (Jensen: greenRep, jensen_weight, torsion; Local: exists_datum; NecessityAux: the bounded
  overlap; NecessityJensen: both radius lemmas; Necessity: all four). The largest declaration
  is now continuous_logPotential (93 lines, not split). No argument was replaced.
* Q1: private tanh_lt_tanh and tanh_le_self' replaced by Real.tanh_strictMono (Tau Ceti) and
  Real.tanh_le_self; artanh and union-measurability arguments by Real.self_le_artanh,
  Real.artanh_le_self_div_one_sub_sq, eLpNorm_indicator_le.
* Q2: repeated arguments are now one lemma each; exists_restrict_le_volume (Local) is derived
  from restrict_le_volume (Jensen).
* Q3: unused hypothesis of exists_restrict_le_volume removed.
* Q5: doc comments of Basic and of the fields of IsDW; t_aux renamed shiftExp.
* Public declarations added (no old public statement changed): in Kernel measurable_dd,
  measurable_gR, integrable_gR, log_cosh_add_le (were private), tanh_dd_zero_div_two,
  gR_dd_zero_of_norm_lt; in Local inv_toReal_le_one, ae_mem_dm1, aestronglyMeasurable_wt,
  eLpNorm_wt_sub_mul_le; in NecessityLocal eLpNorm_indicator_discs_le.

## Checked and kept
* Full build without errors or warnings. check_statements.py impl-complete reports only
  private declarations (made public, removed, renamed, or with one hypothesis less).
* Batteries unusedArguments linter: nothing in this group.
* Imports were not minimised.

## For other groups (project duplicates, not edited)
* SamplingAux.gR_dd_zero_left is Kernel's gR_dd_zero_of_norm_lt (hypothesis w ∈ 𝔻).
* SamplingAux.tR_lt_tR follows from Real.tanh_strictMono.
* Several files of other groups prove tanh positivity by hand (FRS.Disc.tanh_pos_of_pos).
* Measurability of discInvolution is proved inline in several files (one lemma would do).
* Green/Subharmonic.isHarmonicOn_poissonMod has an unused instance argument (linter).

## Candidates for a common library (all in FiniteRiemannSurfaces/Disc/)
* Jensen.circleAverage_log_norm_sub: 0 < s →
  circleAverage (fun z ↦ log ‖z - w‖) 0 s = log (max s ‖w‖).
* Jensen.continuous_logPotential: for a finite ν ≤ M • volume carried by ball 0 t,
  fun z ↦ ∫ w, log ‖z - w‖ ∂ν is continuous.
* NecessityAux.exists_enorm_le_eLpNorm: ∃ C₀ > 0, for all p ∈ [1, ∞] and g holomorphic on
  ball a (1/10), ‖g a‖ₑ ≤ C₀ * eLpNorm g p (volume.restrict (ball a (1/10))).
* NecessityJensen.countable_zeros: the zeros in the disc of a holomorphic f with f 0 ≠ 0 are
  countable.
