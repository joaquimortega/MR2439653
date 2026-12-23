# Guide for the quality pass (criteria of Tau Ceti)

The formalization is complete (tag `impl-complete`); the pass improves the code without changing what is proved. Work only on the files of your group, in your own worktree and branch.

* **Q4, proofs (the main task).** No declaration over 100 lines: split it into private lemmas that state a natural step of the argument, with a doc comment that says what it proves. Do not split mechanically: a step should have a
  meaningful statement and few hypotheses. Shorten clumsy proofs on the way (`simpa`, `gcongr`, `positivity`, `fun_prop`, term mode where clear); no argument is replaced by another one.
* **Q1, library duplicates.** For the general private lemmas of your files (not about the objects of the paper) search Mathlib, Tau Ceti and AnalysisToolkit by keyword and with `exact?` in a scratch file. Replace duplicates.
* **Q2, project duplicates.** Private lemmas of your group that repeat others of the project: keep one copy. If the other copy is in another group, only list it in the report.
* **Q3.** Remove unused or redundant hypotheses of private lemmas and imports that are not needed.
* **Q5, names and doc comments.** Mathlib names; every declaration has a doc comment, plain and precise.

Fixed: `Defs.lean`, `Final.lean`, `WeakLimits/Defs.lean`, and the statements and names of all public declarations. Never `sorry`, axioms, `native_decide`, `set_option`, `nolint`. Lines up to 100 characters, files up to 1500 lines.

At the end: build your modules and those that import them (no errors, no warnings), run `python3 scripts/check_statements.py impl-complete .` (only private declarations may be reported), write `blueprint/qp_<group>.md` (at most 40 lines: what
changed, what was checked and kept, candidates for a common library with file, name and statement), commit, and report in at most 15 lines.
