# rv7: review of the plan for the first sentence of Lemma 3 (`scratch/PLAN.md`)

Reviewed at commit `d15366b`, by reading only: no Lean build, nothing type-checked. Paper read as extracted text (p. 878, and the uses in Lemma 5, Theorems 6 and 17).

**Verdict: accept with small repairs.** Both statements are true, not vacuous, and `lemma3_solvable` says what the first sentence says for smooth forms. The proof is correct. No fatal or major finding.
F1-F4 must be written into the plan before the proof. F5 is a decision about the class of forms. F6-F9 are minor.

## Findings

**F1 (medium, Step 4). `IsAdm K` is asserted, and its field `bdd` does not follow directly.** `IsAdm.bdd` asks for a bound on every compact `L ⊆ e.source`, also when `L` leaves `S` or touches its boundary. `IsLocBddOn S` only gives bounds for `L ⊆ e.source ∩ S`.
It is true because the form vanishes off `K`: bound it on `L ∩ K`, which is compact (`X` is T2) and contained in `e.source ∩ S`, and take `max M 0`.
*Repair:* state a lemma: `ω.IsLocBddOn S`, `S` open, `K ⊆ S` compact, coefficients `0` on `S \ K` ⟹ `(ω.mulFun (S.indicator 1)).IsAdm K`. The field `meas` is then exactly `IsLocBddOn.meas`, since
`e.target.indicator (S.indicator 1 · coeff) = (e.target ∩ e.symm ⁻¹' S).indicator coeff`; `eq_zero` is immediate.
The plan also needs `ω' = ω - ∑ η_i` to be `IsLocBddOn S`, which it does not say. Add: `IsLocBddOn` is closed under `sub` and finite sums, under `mulFun a` with `a` continuous on `S`, and holds if the coefficients are continuous on `S` (for `(v_i∘ζ) ∂̄a_i`, and for smooth `ω` in Step 5).

**F2 (medium, Step 3). The cut-off described is not the one in `CutOff.lean`.** The plan asks for `a_i` smooth on `X`. `S.cutOff` (and any indicator of the funnel) jumps from 1 to 0 across `|ζ| = 1`, so it is smooth on `S` only. This is enough: Steps 2-4 only use `S`, and Step 4 cuts to `S`.
*Repair:* ask only for `IsSmoothOn S.carrier a_i`, with `a_i = (S.funnel i (S.inner i)).indicator (radCut t0' t1 ∘ S.collar i)`. `exists_cutoff_lift` in `Dbar/Local.lean` with `u = 1`, `ρ₂ = t0'`, `ρ₃ = t1` gives this function, its smoothness on `S`, and `∂̄a_i = 0` off the funnel. It is `private`: remove the word (no statement changes).

**F3 (medium, Step 3). The extension by zero is correct, but the reason is missing.** Let `Q_i = ζ⁻¹{t0' ≤ |ζ| ≤ 1}`. It is the image of a compact set, so it is closed in `X`, and `Q_i ∩ S ⊆ funnel i t0`. So `S = funnel i t0 ∪ (S \ Q_i)`, two open sets.
On the first, Step 2 and the change of variables apply; on the second, `a_i`, `∂̄a_i`, `u_i`, `η_i` are all `0`. This covers the points of `S` in the closure of the collar domain but not in it. Points with `|ζ| = 1` are not in `S` and play no role. `t0 < t0'` (strict) is needed, as in the plan.
*Repair:* write this covering and glue with `isWeakDbarSol_iUnion` (it needs `u_i` continuous on `S` and `η_i` locally integrable: F1).
Also, `isWeakDbarSol_comp_of_locallyIntegrableOn` asks for `v` continuous on the whole `φ.target`. For `φ = e.symm ≫ ζ` the target can leave the disc: restrict `φ` to the preimage of `funnel i t0` first. The datum is then `ω.coeff e`, by `Form01.change`.

**F4 (low, Step 1). Index `n - 1` at `n = 0`.** On paper `r_{-1} = 0` and all is right. In Lean `r (0 - 1) = r 0 = 1/2`, and `v_1 - v_0` is holomorphic only on the open `ball 0 r_0`: the estimate can fail.
*Repair:* `r_n = 1 - 1/(n+1)`, `w_n = w · 1_{ball r_{n+1}}`, `v_{n+1} - v_n` holomorphic on `ball 0 r_{n+1}`, `|v_{n+1} - v_n - p_n| ≤ 2^{-n}` on `ball 0 r_n` (empty for `n = 0`). Open balls are enough for `differentiableOn_tsum_of_summable_norm`.
The Taylor estimate needs an intermediate radius: `DifferentiableOn.hasFPowerSeriesOnBall` on a closed ball of radius `R`, `r_n < R < r_{n+1}`, then `HasFPowerSeriesOnBall.tendstoUniformlyOn'`.

**F5 (scope, not an error). The class of the weak theorem is reasonable but not the natural maximal one.** `IsWeakSol S u ω` contains the local integrability of the coefficients of `ω`. So the sharp statement for this notion of solution is
`(∃ u, IsWeakSol S u ω) ↔ ∀ e ∈ charts X, LocallyIntegrableOn (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' S)`,
that is, "any (0,1)-form" with no restriction except that the equation makes sense. `IsLocBddOn` is a proper subclass; its gain is a continuous `u`, so it stays useful as a second statement.
*Route:* the obstacle is only the core, because `exists_dbar_operator` wants bounded data. Prove the smooth theorem first. Then cover `closure S` by the ends (reaching beyond `|ζ| = 1`) and finitely many coordinate discs, with local solutions `u_a ∈ L¹_loc`:
a Cauchy transform on the discs, Step 1 on the ends (`isWeakDbarSol_cauchyTransform` only needs integrable data; use `IsWeakDbarSol.exists_differentiableOn_ae_eq` instead of `.differentiableOn`).
By Weyl `u_a - u_b` is a.e. a holomorphic `c_ab`. The form `θ = ∑ χ_a c_ab ∂̄χ_b` is smooth on `S`, `s_a = ∑_b χ_b c_ab` solves `∂̄s_a = θ`, and `s_a - s_b = c_ab`: these are the private lemmas `isSmoothOn_cousin_form`, `isDbarSol_sum_mul`, `sum_mul_sub_sum_mul_eq` of `Cousin.lean`.
With `∂̄g = θ` from the smooth theorem, `u = u_a - s_a + g` is the solution. If the `u_a` are continuous, so is `u`: the same gluing proves `lemma3_solvable_weak`.
*Cost, my estimate:* 200-350 lines more than the plan, including versions of `isWeakDbarSol_iUnion` and `isWeakDbarSol_comp_…` for `L¹_loc` instead of continuous `u` (their proofs use continuity only for local integrability). Moderate, not small.
*Recommendation:* the smooth theorem is the sentence of the paper and must be the main one. Do the `L¹_loc` version if there is time. If not, keep the plan and record in NOTEBOOK that "locally bounded" is a restriction of ours.

**F6 (low, Step 4). One common `t1`.** Step 3 chooses `t1` for each end, but `S.core t` and `isCompact_core` use one `t`. *Repair:* choose `max_i inner i < t0 < t0' < t1 < 1` once, with `exists_lt_one_forall_lt`.

**F7 (low, Step 5). Wrong citation.** `isSmoothOn_of_locally` is `Form01.isSmoothOn_of_locally`, about forms, not functions. For `u` nothing is needed: `IsSmoothOn` is `ContMDiffOn`, so `ContMDiffAt` at each point is enough. The step itself is correct, on the open set `S ∩ O` with `χ = 1` on `O` (`exists_partition_of_isCompact` with `L = {x}` and one open set gives `χ` and `O`).
*Suggestion:* state it as a separate lemma: a continuous weak solution with smooth data is smooth and solves the equation classically.

**F8 (low, API and place).** Missing for `IsWeakSol`: `sub`, `mono`, `congr`, finite sums. Private but needed: `isWeakDbarSol_finsetSum` (`Lemma3.lean`), `locallyIntegrableOn_of_bdd` (`Forms/Weak.lean`).
The new file must import `Lemma3.lean`, and with F2 also `Dbar/Local.lean`. `Lemma3.lean` imports the files of `Lemma3/`, so `Lemma3/Solvable.lean` would go against that convention; `FiniteRiemannSurfaces/Solvable.lean` is better. Add it to `FiniteRiemannSurfaces.lean`.
In `Final.lean` put the theorems next to `lemma3`, before `variable [MeasurableSpace X] [BorelSpace X]`; after that line they would get two superfluous hypotheses.

**F9 (low, documents that become false).** NOTEBOOK N-12 ("not included … needs Runge"), README line 34, `formalization.yaml` lines 23 and 49 (and the list at 76), `blueprint/M00_overview.md` line 28, `blueprint/M02_Lemma3.md` line 7, the comparator list and `FRSChallenge.lean`.

## (1) Statements: what was checked
- **Smooth theorem.** `IsSmoothOn S u` and `IsDbarSol S u ω` (which includes real differentiability, so `∂̄` is not a junk value) in every chart of the maximal atlas. Values of `ω` and `u` off `S`, and of `coeff e` off `e.source` or for `e` outside the atlas, do not enter. It is the first sentence of Lemma 3 for smooth forms.
  It does not follow from `theorem6`, which needs `|ω| ≤ B e^φ` for a weight with bounded Laplacian.
- **`IsLocBddOn`.** The indicator is over `e.target ∩ e.symm ⁻¹' S`, open, so measurability only concerns values at points of `e.source ∩ S`. It holds for all forms smooth on `S` and for `IsAdm K` forms, so it is not vacuous. Asking for all charts of the maximal atlas is no restriction: the transition factor is continuous and does not vanish.
  `bdd` for compact `L ⊆ e.source ∩ S` allows any growth at the boundary, as it must.
- **Weak theorem.** Both local integrability conditions hidden in `IsWeakDbarSol` hold (measurable and bounded on compact sets). For charts that do not meet `S` the condition is trivial. True as stated.
- **Reading of "any form".** The paper does not give the regularity; "smooth" appears only in the second sentence. Smooth is the usual reading; for the rest see F5.

## (2) Proof: what was checked
- **Step 1.** Correct with F4. `v - v_k = -∑_{n<k} p_n + ∑_{n≥k}(…)` has the right sign; the terms with `n ≥ k` are holomorphic on `ball 0 r_{k-1}` and bounded there by `2^{-n}`; the series converges at every point of the disc; `w_k = w` on that ball; the balls exhaust the disc.
- **Step 2.** Correct, with the right sign. Hypotheses that are needed: `Ω` open, `a` real-`C^∞` on `Ω` (`C¹` is not enough, test functions are `C^∞`), `tsupport α ⊆ Ω` compact. Continuity of `u` is not needed, only `L¹_loc`, which is part of the hypothesis.
  No extension by hand: `z ↦ a z * α z` is smooth on `ℂ` by `ContDiffOn.contDiff_of_tsupport_subset`, as in `IsWeakDbarSol.mul_of_differentiableOn`, and `∂̄(aα) = a ∂̄α + α ∂̄a` holds everywhere, because off `tsupport α` all terms vanish whatever `a` is.
  To split the integral use that `u ∂̄(aα)` and `u α ∂̄a` are integrable. On the surface the datum is `ω.mulFun a + (Form01.dbar a).mulFun u`; `(dbar a).coeff e (e.symm z) = ∂̄(a ∘ e.symm) z` holds for `z ∈ e.target`.
- **Step 3.** Correct with F2, F3. `w_i` satisfies the hypotheses of Step 1: `{t0 ≤ |ζ| ≤ r}` is compact in the collar because `inner i < t0`, and lies in `S` because `r < 1`.
- **Step 4.** Correct with F1, F6. On `funnel j t1`, open, `a_j = 1` and `∂̄a_j = 0`, so `η_j = ω`; the other `η_i` vanish there because the collar domains are open and disjoint. `K = S.core t1 ⊆ S` is compact; `closure S ≠ univ` is `exists_notMem_closure`. Replacing `ω'` by `0` off `S` keeps the rule `change` and does not change the weak equation on `S`.
- **Step 5.** Correct with F7. `χω` is smooth on `X` (cover by `S` and `(tsupport χ)ᶜ`) and admissible for `tsupport χ` by `Form01.IsSmoothOn.isAdm`.
- **Size.** 400-600 lines is realistic for the plan as it is, without F5.
