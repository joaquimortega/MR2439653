# Quality pass, group green (Green, Collar, Metric, Extension, WeightTools, Forms, Lemma3)

## Changed
* Q4: no declaration of the group is over 100 lines; the 17 long proofs are split into private
  lemmas (same arguments) or shortened.
* `isHarmonicOn_poissonMod`: unused instance `[IsManifold 𝓘(ℂ) 1 X]` removed (approved). It is
  the only change of a public statement. `#lint in FiniteRiemannSurfaces` reports nothing.
* Q1: private `smul_measure_mono` of Extension replaced by `IsOrderedSMul.smul_le_smul` (the
  statement checker lists it as REMOVED).

## Checked and kept
* Green/Weak: the existing `set_option maxSynthPendingDepth 3` stays (norm on the third
  derivative); explicit `let` instances do not unify with the default ones.
* `exact?` finds nothing for: openness of an annulus, `IntegrableOn` of `log ‖ζ - a‖`,
  Lipschitz from locally Lipschitz with bounded support, `artanh t ≤ 2t` for `t ≤ 1/4`.
* Green.lean (1046 lines) and Extension.lean (1123) are under 1500 lines.

## Project duplicates (Q2, not merged)
* Other groups: `smul_measure_mono` in Density/Basic and WeakLimits/Zoom/Disc; lower bounds of
  `‖1 - conj a * w‖` in WeakLimits/Potential, WeakLimits/Zoom/Disc (also in Green.lean).
* Own group, different import chains: `isCompact_image_symm_closedBall` (Collar/AreaDisc) is
  `isCompact_chart_closedBall` (Green/Subharmonic, not imported by Collar);
  `two_mul_hyperbolicDist_lt_iff` (Green) is close to `pseudoHyperbolicExpr_le_tanh`
  (Collar/Distance).

## Candidates for a common library
* Green/Weak `integral_mul_circleAverage_comm`: circle averaging is symmetric for the pairing
  of bounded integrable functions.
* Green/Weak `abs_taylor_two_le`, `exists_abs_circleAverage_sub_le`:
  `|avg E - E - s²/4 ΔE| ≤ C s³` for smooth compactly supported `E`.
* Green/Pole `exists_isCompact_pseudoDisc`, `isOpen_pseudoDisc`: pseudo-hyperbolic discs.
* Collar/Distance `pseudoHyperbolicExpr_le_tanh`: `hyperbolicDist a ζ ≤ s/2` gives
  `pseudoHyperbolicExpr a ζ ≤ tanh (s/2)`.
* Collar/Localize `exists_norm_lt_one_artanh_le`: intermediate point on a hyperbolic radius.
* Extension `exists_radial_cutoff`: smooth radial cut-off, `0` inside `r₁`, `1` outside `r₂`.
