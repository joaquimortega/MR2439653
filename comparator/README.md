# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is stated in `FRSSolution` exactly as in `FRSChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound`
and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../FRSChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions and the 15 statements of `FiniteRiemannSurfaces/Final.lean` with `sorry`. Generated. |
| `../FRSSolution.lean` | Imports the project. |
| `challenge.json` | Input of the generator. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json
lake build FRSChallenge
scripts/run_comparator.sh
```

The last command runs all the theorems together. With parts, for example `scripts/run_comparator.sh theorem1A,theorem1B theorem16`, it makes one run for each part and joins the logs. If the kernel check runs out of memory, `scripts/KernelProfile.lean`
finds the expensive proof. `lake comparator` needs `bubblewrap`; the wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` is a symlink to a directory outside the project.
