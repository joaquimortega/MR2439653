# rv8: final review of the first sentence of Lemma 3

Reviewed: `git diff d15366b..c77bb82` (commits ccfe3be, a09f912, c77bb82). Paper: p. 878 (`2008BLMS.pdf`). By reading and with text scripts only: no Lean was run, no build, so the compilation, `#lint` and the axioms are not checked here.

**Verdict: accept.** The three statements are true, not vacuous and say what the documents say. No fatal or major finding. F1 to F4 should be repaired before publication; the rest is minor.

## Findings

**F1 (medium, pending). The claim "comparator accepts the 18 theorems" has no log yet.** `README.md` (Checks) and `formalization.yaml` ("18 main theorems checked by lake comparator") cite `comparator/last_run.log`. The committed log is the one of 23 December, with 15 theorems; in the working tree it is empty at 04:09 of 26 December, because a run is in progress.
*Repair:* commit the new log when the run ends with "Your solution is okay!" and the 18 names. If it does not, change the two sentences.

**F2 (medium). The documents attribute Runge's theorem to the paper.** The paper only says: "The following claim follows, for instance, from [10, Propositions 7.1–7.4]" (S. Scheinberg, *Uniform approximation by functions analytic on a Riemann surface*). The word "Runge" is not in the paper. I did not see [10], so I do not know which argument it uses. Three places:
- `NOTEBOOK.md` N-12, "the paper quotes Runge's theorem for open surfaces ([10, Prop. 7.1–7.4])";
- `blueprint/M17_Solvable.md` line 4, "with a reference to Runge's theorem on open surfaces";
- `FiniteRiemannSurfaces/Solvable.lean` line 15, "The paper quotes a Runge exhaustion."

*Repair:* "the paper refers to Scheinberg [10, Prop. 7.1–7.4]. For a finite surface neither that result nor Runge's theorem is needed: …". In `Solvable.lean`: "The paper refers to Scheinberg's paper. Here: on a finite surface each end is an annulus, …".

**F3 (low). `README.md`, section Statements, first item, is now false.** It lists where the definitions of the final statements are; `Form01.IsLocBddOn`, used in `lemma3_solvable_weak`, is in `Solvable.lean` and is not in the list.
*Repair:* add "and locally bounded forms (`Solvable.lean`)". Or move the structure to `Forms/Basic.lean`, next to `IsAdm`; then the challenge file must be generated again.

**F4 (low). `isWeakDbarSol_iUnion` has two hypotheses that it does not use.** It is so: the proof is `isWeakDbarSol_iUnion_of_forall hΩ h`, and `_hu`, `_hg` do not enter (both follow from `h`). The only user is `Lemma3.lean` line 432. It is not a final statement, and no document names it.
*Repair:* drop them. Delete the wrapper and give the name `isWeakDbarSol_iUnion` to the general theorem. Its users are then `Lemma3.lean` 432, `Solvable.lean` 443 and `DiscSolvable.lean` 217. In `weak_sol` of `Lemma3.lean` the end becomes (not compiled)
`rw [hΩ, union_eq_iUnion]; exact isWeakDbarSol_iUnion (Bool.forall_bool.2 ⟨h₂o, h₁o⟩) (Bool.forall_bool.2 ⟨h₂, h₁⟩)`,
and the `have hu` above it can go. The new statement is stronger than the old one, so nothing is lost; `check_statements.py` will report the change.

**F5 (low). `lemma3_solvable_iff`: say that one direction is the definition.** `IsWeakSol` contains the local integrability of the datum, so `→` is a projection (`(hu e he).2.1`). All the content is in `←`. `M17` says this; the docstrings in `Final.lean` and `Solvable.lean`, N-12 and the README do not.
*Repair:* add to the docstring: "The direction `→` is part of the definition of `IsWeakSol`; the content is `←`." The challenge file must be generated again, or put the sentence only in `Solvable.lean` and N-12.

**F6 (low). Lists that do not have the new material.**
- `formalization.yaml` line 225, "reviews/rv1–rv6": should be rv1–rv8. Lines 194-195 and `README.md` line 67 name rv7: add rv8.
- `blueprint/M00_overview.md`: the table of modules ends at M16. Add a row M17 (depends on M01, M02, `CutOff.lean`).
- `blueprint/QUALITY_PASS.md`, cited in the README for "no warning" and `#lint`, describes the tree of 23 December (15 `sorry`s in the challenge file, 1725 declarations). Add a line dated 26 December with the new numbers (18; 1770 according to `scratch/lint.txt`).
- `formalization.yaml`, `fidelity.divergences`: add that the paper does not give the regularity of the forms in Lemma 3 and that three classes are treated.

**F7 (low, optional). Repeated proof.** `Form01.IsLocBddOn.locallyIntegrableOn` proves again `locallyIntegrableOn_of_bdd` of `Forms/Weak.lean`, which is private. Without the word `private` it can be used.

## What was checked

**Statements.**
- `lemma3_solvable`: the hypothesis is smoothness of the coefficients on `S` in every chart of the maximal atlas. The conclusion has `IsSmoothOn` and `IsDbarSol`, which contains real differentiability, so `∂̄u` is not a junk value. Values off `S` or off the chart domains do not enter. This is the first sentence for smooth forms.
- `lemma3_solvable_weak`: `IsLocBddOn` asks for a Borel coefficient on `e.target ∩ e.symm ⁻¹' S` (open) and a bound on each compact subset of `e.source ∩ S`. Any growth at the boundary of `S` is allowed. All forms that are smooth or continuous on `S` satisfy it (`of_continuousOn`). Both conditions do not depend on the chart, because the transition factor is continuous and has no zeros.
- `lemma3_solvable_iff`: the right side is the natural condition, local integrability of the coefficients in the charts. It is enough to have it in one atlas, since it is invariant under holomorphic changes of variable (`locallyIntegrableOn_comp_biholomorphic`). In `IsWeakDbarSol` both integrands are integrable, so the Bochner integrals are not junk.
- Universe and instances: `X : Type` and the instances of `Final.lean`, as in `lemma3`. The theorems are before `variable [MeasurableSpace X] [BorelSpace X]`, so these do not enter.
- The points F1 to F5 of rv7 are solved in the code: the admissibility of the remaining form, the cut-off that is smooth on `S` only, the gluing over a closed set `Q`, the radii `1 - 1/(n+1)`, and the class `L¹_loc`.

**Old statements.** In the library only `Final.lean`, `Forms/Weak.lean` and the root file changed; two files are new. In `Weak.lean`, `isWeakDbarSol_comp_of_locallyIntegrableOn` has the same statement as before. `isWeakDbarSol_iUnion` has the same type; only the names of two hypotheses changed (`hu`, `hg` to `_hu`, `_hg`), and no call uses them by name. The 15 old theorems of `Final.lean` are not touched.

**Challenge file.** The 18 theorems of `FRSChallenge.lean` have the same statements and docstrings as `Final.lean` (compared by a script), `IsLocBddOn` is the same text, and there are 18 `sorry`s. `challenge.json` and `config.json` list the same 18.

**Documents.** 114 files and 47018 lines: right. `M17` describes the proof in the code, step by step. `M00`, `M02`, the table of the README and the scope in `formalization.yaml` agree with the code, except for the points above. The new files have no `sorry`, `axiom`, `native_decide`, `set_option` or `nolint`, and no declaration over 100 lines.
