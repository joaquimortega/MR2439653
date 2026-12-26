# Quality pass (criteria of Tau Ceti)

Final pass (2026-12-23) on the finished formalization, with the criteria of [`GUIDE_quality.md`](GUIDE_quality.md). Six groups of files; what was done in each one is in `qp_disc.md`, `qp_disc2.md`, `qp_density.md`, `qp_green.md`, `qp_interp.md`
and `qp_limits.md`, with the candidates for a common library.

## Mechanical checks on the final tree
* `scripts/lbuild FiniteRiemannSurfaces FRSSolution`: success, no warnings; `FRSChallenge` has the 15 intended `sorry`s.
* `#lint in FiniteRiemannSurfaces` (14 linters): 1725 declarations plus about 700 generated ones, no error.
* Axioms of all the constants of the project: `propext`, `Classical.choice`, `Quot.sound` only.
* `python3 scripts/check_statements.py impl-complete .`: with respect to the tag `impl-complete`, only private helper lemmas changed (shared, replaced by library lemmas, or with fewer hypotheses), and four public ones:
  `isHarmonicOn_poissonMod` lost an unused instance; `gR_dd_zero_left` and `smul_measure_mono` were duplicates; `dd_map` moved to `Disc/Local`.
* `NatBinders` on the comparator list: only `m` in Lemma 3 (the number of local solutions that are added), the number of ends and indices of sequences and partitions.
* `scripts/CompareModules.lean`: the definitions of `FRSChallenge.lean` are those of the project.
* No `sorry`, `axiom`, `native_decide`, `nolint` or `maxHeartbeats` in `FiniteRiemannSurfaces/`. There is one `set_option`, `maxSynthPendingDepth 3` on a private lemma of `Green/Weak.lean`: Lean needs it to find the norm on the third derivative. It hides no linter.

## Q1–Q6
* **Q1, library duplicates: changed.** Several private lemmas replaced by Mathlib and Tau Ceti. The search was by name and keyword, with `exact?` only for a few statements.
* **Q2, project duplicates: changed.** No two theorems have the same statement; the labels of the proof documents were replaced by descriptive names (`NAMES.md`).
* **Q3, hypotheses and imports: changed.** Unused arguments removed (`#lint`). Imports were not minimized systematically.
* **Q4, proofs: changed.** The 88 declarations with more than 100 lines were split; none is left.
* **Q5, names and doc comments: changed.** Every declaration has a doc comment, private ones included.
* **Q6, blueprint.** The proof documents M01–M16 are the plans; they may name helpers that were not used.

## Addition of 26 December 2026 (first sentence of Lemma 3)
Two new files (`Solvable.lean`, `Lemma3/DiscSolvable.lean`) and three general lemmas in `Forms/Weak.lean`; 114 files, about 47000 lines. The same checks on the final tree: no warnings, `#lint` without errors (1769 declarations), standard axioms, no declaration above 100 lines; `FRSChallenge` has the 18 intended `sorry`s.
No public statement changed, except `isWeakDbarSol_iUnion`, which lost two hypotheses.
