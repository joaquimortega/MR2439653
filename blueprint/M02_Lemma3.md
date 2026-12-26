# M02 Lemma 3: bounded solution of dbar u = omega for compact data; Cousin problem with bounds

File `FiniteRiemannSurfaces/Lemma3.lean` (split in `Lemma3/Pole.lean`, `Local.lean`, `Operator.lean`, `Cousin.lean`). Paper: Lemma 3, p. 877. Statements type-checked in `scratch/bpA_Interface.lean` [T].
Steps 0-6 and 7a-7c are compiled in `scratch/L3*.lean` [C]. Here: the assembly (Step 7), the extension to measurable data, and the Cousin problem with bounds, with complete paper proofs.

## Notes on the statement of the paper
- The first sentence of Lemma 3 (a solution for *every* smooth ω, no bound) is not in this module: the paper applies the lemma only to forms with compact support (Lemma 5, Theorem 6, Section 4). It is proved in [`M17_Solvable.md`](M17_Solvable.md).
- The constant depends on `K`. A constant uniform in `K` is not claimed (the paper writes `C_K`).
- Hypothesis `closure S ≠ univ` instead of a `FiniteSurface`; it holds by `FiniteSurface.exists_notMem_closure` [C, L3Closure].
- **Addition to the overview:** `exists_bounded_cousin`, used by M06 (periods, function vanishing at one point) and by M09 (Cousin II of Lemma 5). It is stated for `IsCompact (closure S)`, `HasFunction (closure S)` and `HasCompactDbar S`, so that M09 can use it for every good pair, `𝔻 ⊆ ℂ` included.
- There are no `L^p` bounds of the operator here. M10 (D6, `coreReduction_lpNorm`) reduces the `L^p` case to bounded data.

## Imports
Modules. `Pole`, `Local`, `Operator`: M01 only. `Cousin`: M01 and M03 (13) (bounded length of a smooth form on compact sets); M03 imports only M01, so there is no circle. `TauCeti.Analysis.Complex.RiemannSurface.{Divisor.Cohomology.Vanishing, Divisor.RiemannRoch, FunctionField.Divisor, LocalNormalForm, IdentityTheorem}`; `AnalysisToolkit.Complex.CauchyTransform`;
`Mathlib.Geometry.Manifold.PartitionOfUnity`.

## Interface  [T]   (`[T2Space X] [IsManifold 𝓘(ℂ) 1 X]`; the first three also `[CompactSpace X] [ConnectedSpace X]`; `HasFunction`, `HasCompactDbar` are in M01)
```lean
theorem hasFunction_of_closure_ne_univ {S : Set X} (h : closure S ≠ univ) : HasFunction (closure S)
theorem exists_dbar_operator {S K : Set X} (hS : IsOpen S) (hne : closure S ≠ univ) (hK : IsCompact K) (hKS : K ⊆ S) :
  ∃ (m : ℕ) (T : Form01 X → X → ℂ),
    (∀ ω η, ω.IsAdm K → η.IsAdm K → T (ω + η) = T ω + T η) ∧ (∀ (c : ℂ) ω, ω.IsAdm K → T (c • ω) = c • T ω) ∧
    ∀ ω, ω.IsAdm K → ContinuousOn (T ω) S ∧ IsWeakSol S (T ω) ω ∧
      (ω.IsSmoothOn univ → IsSmoothOn S (T ω) ∧ IsDbarSol S (T ω) ω) ∧
      ∀ x, ENNReal.ofReal ‖T ω x‖ ≤ 12 * m * ⨆ y ∈ K, ω.length S y
theorem hasCompactDbar {S : Set X} (hS : IsOpen S) (hne : closure S ≠ univ) : HasCompactDbar S
theorem exists_bounded_cousin {S : Set X} (hS : IsOpen S) (hc : IsCompact (closure S)) (hH : HasFunction (closure S)) (hd : HasCompactDbar S)
  {ι : Type} [Finite ι] {U : ι → Set X}
  (hU : ∀ a, IsOpen (U a)) (hcov : closure S ⊆ ⋃ a, U a) (hfr : ∀ a b, a ≠ b → U a ∩ U b ∩ frontier S = ∅) :
  ∃ C : ℝ, ∀ c : ι → ι → X → ℂ, (∀ a b, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c a b) (U a ∩ U b ∩ S)) →
    (∀ a b, ∀ x ∈ U a ∩ U b ∩ S, ‖c a b x‖ ≤ 1) → (∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d ∩ S, c a b x + c b d x = c a d x) →
    ∃ G : ι → X → ℂ, (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G a) (U a ∩ S)) ∧ (∀ a, ∀ x ∈ U a ∩ S, ‖G a x‖ ≤ C) ∧
      ∀ a b, ∀ x ∈ U a ∩ U b ∩ S, G a x - G b x = c a b x
```

For compact `X` the hypotheses `hc`, `hH`, `hd` are `isClosed_closure.isCompact`, `hasFunction_of_closure_ne_univ`, `hasCompactDbar`.

## Proofs

**A. Steps 0-6**: move `scratch/L3Closure, L3Pole, L3Local, L3Glue` into the library (320 lines, compiled). Proofs in `scratch/lemma3_route.md`.

**B. `hasFunction_of_closure_ne_univ`.** `X \ closure S` is open and not empty. It has two different points `p ≠ w`: a chart ball around one point lies in it. `exists_simple_pole` [C] gives `q` with `order w q = -1` and `q x ≠ ∞` for `x ≠ p, w`.
Put `W = {x | q x ≠ ∞}` (open, `q` continuous), `H = q.finitePart`. `closure S ⊆ W` as `p, w ∉ closure S`. `H` is holomorphic on `W` (`MeromorphicFunction.mdifferentiableAt_finitePart`) and bounded on the compact
`closure S` (`IsCompact.exists_bound_of_continuousOn`). Nowhere constant: `q w = ∞` (`MeromorphicFunction.order_neg_iff`) and `q x ≠ ∞` for `x ∈ W`, so `not_eventuallyConst_of_ne` says that `q` is not eventually constant at any point. For `x ∈ W`, `c`:
`H ∘ e.symm` with `e = chartAt ℂ x` is analytic at `e x`, so either it is eventually `c` near `e x` (then `q` is eventually constant at `x`, excluded) or it is eventually `≠ c` in `𝓝[≠]` (`AnalyticAt.eventually_eq_or_eventually_ne`); move back by the chart. ∎
(60 lines)

**C. Steps 5-6 for measurable data.** Let `f : ℂ → ℂ` be measurable, `‖f‖ ≤ M`, `support f ⊆ closedBall 0 r`, `r > 0`. Then `Cf = cauchyTransform f` is continuous (`continuous_cauchyTransform_of_norm_le`), `‖Cf‖ ≤ 6 r M`, `localSol h f` is
continuous at the points of `S`, holomorphic where `h x ∉ closedBall 0 r`, and `IsWeakDbarSol Ω Cf f` for all `Ω`.
*Proof.* `norm_cauchyTransform_le` and `differentiableAt_cauchyTransform_inv` [C] use continuity of `f` only to get `Integrable f`; replace this by `f` measurable, bounded, zero off a ball. For `‖w‖ ≤ 2r`: `norm_cauchyTransform_le_of_support_subset`
(hypothesis `∀ᵐ`) gives `2M(r+2r)`. For `‖w‖ ≥ 2r`: `norm_mul_norm_cauchyTransform_le` gives `‖w‖‖Cf w‖ ≤ (2/π) M π r² = 2Mr²`, so `≤ M r`. Weak equation: `isWeakDbarSol_cauchyTransform (hf : Integrable f)`. Additivity:
`cauchyTransform_sub_of_memLp` (p = ∞, q = 1) and `cauchyTransform_smul`, with `f + g = f - (-1)•g`. ∎ (Restate the compiled lemmas with these hypotheses from the start: +40 lines.)

**D. `exists_dbar_operator`.** For `w ∈ K` take `q_w` (simple pole at `w`, no pole on `closure S` except `w`), and `h_w, τ_w, r_w` from `exists_coordinate` [C]:
`w ∈ τ_w.source ⊆ S`, `τ_w w = 0`, `h_w = τ_w` on `τ_w.source`, `closedBall 0 (2r_w) ⊆ τ_w.target`, and (*) `x ∈ S`, `h_w x = z`, `‖z‖ ≤ r_w` ⇒ `x ∈ τ_w.source`.
Put `V_w = τ_w.source ∩ τ_w ⁻¹' ball 0 r_w` (open, contains `w`). `IsCompact.elim_nhds_subcover` gives `w_1..w_m`; index by `Fin m`. Let `χ_j` be a smooth partition of unity on the closed set `K` subordinate to `V_j`
(`SmoothPartitionOfUnity.exists_isSubordinate` for `𝓘(ℝ, ℂ)`, with the real structure from `IsManifold.restrictScalars_of_ne_zero`); `0 ≤ χ_j ≤ 1`, `Σ χ_j = 1` on `K`. Define
`f_j ω = (τ_j).target.indicator (fun ζ ↦ χ_j (τ_j.symm ζ) * ω.coeff τ_j (τ_j.symm ζ))`, `T ω x = Σ_j localSol h_j (f_j ω) x`.
1. *`f_j` is admissible for C.* `L_j = τ_j '' tsupport χ_j` is compact in `ball 0 r_j` (`tsupport χ_j` is closed in the compact `X` and contained in `V_j`). `f_j = 0` off `L_j`. It is measurable (`IsAdm.meas` and `χ_j` continuous) and
   bounded by the bound of `coeff τ_j` on the compact `tsupport χ_j` (`IsAdm.bdd`). If `ω` is smooth on `univ`, `f_j ∈ C^∞(ℂ)` (`contDiff_extend` [C]; `χ_j ∘ τ_j.symm` smooth by `IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero`).
2. *Linearity*: `f_j` is linear in `ω`; use C and that `localSol` is `OnePoint.elim 0 (C f)`.
3. *Equation.* Cover `S` by `A_j = τ_j.source` and `B_j = {x ∈ S | h_j x ∉ closedBall 0 r_j}` (`h_j x = ∞` allowed). `B_j` is open (`h_j` continuous into `OnePoint ℂ`, the image of a compact set of `ℂ` is closed) and `A_j ∪ B_j ⊇ S` by (*).
   On `A_j`, `localSol h_j f_j ∘ τ_j.symm = C f_j`, whose `dbar` (strong or weak) is `f_j`, i.e. the coefficient in `τ_j` of `mulFun χ_j ω`. On `B_j` it is holomorphic, and `mulFun χ_j ω = 0` there: `χ_j x ≠ 0` implies `x ∈ V_j`, `‖h_j x‖ = ‖τ_j x‖ < r_j`.
   Strong case: `dbar_localSol` [C] and `Form01.change`. Weak case: M01 Lemma 8(d) with the cover `A_j, B_j ∩ (chart sources)`. So `localSol h_j f_j` solves the equation with datum `mulFun χ_j ω`; add over `j`:
   `Σ_j χ_j(x) ω.coeff e x = ω.coeff e x` (if `x ∈ K` the sum is `1`; if `x ∉ K` the coefficient is `0`).
4. *Regularity on `S`.* On `A_j`: `C f_j ∘ τ_j`, continuous, and `C^∞` in every chart if `f_j` is (`HasCompactSupport.contDiff_cauchyTransform`, transitions are smooth: `contDiffOn` of holomorphic maps); on `B_j` holomorphic. Finite sum.
5. *Bound.* If `f_j(ζ) ≠ 0`, `x = τ_j.symm ζ ∈ K` and `‖ζ‖ < r_j`, so `ball ζ r_j ⊆ closedBall 0 (2r_j) ⊆ τ_j.target`; M01 Lemma 5 with `ρ = r_j`: `‖f_j ζ‖ ≤ (2/r_j) sup_K length`. If the supremum is `∞`: for `m ≥ 1` the bound is trivial, for `m = 0`
   `T = 0`. If it is finite, `‖localSol h_j f_j‖ ≤ 6 r_j (2/r_j) sup = 12 sup` by C. Add `m` terms. ∎ (165 lines)

**E. `exists_bounded_cousin`.** The proof does not use the operator, only `HasCompactDbar S`; nothing in it needs `X` compact or `closure S ≠ univ`.
Let `χ_b` (`b ∈ ι`) be the functions of M01 (13) for the compact `L = closure S`: smooth on `X`, `≥ 0`, `Σ χ_b ≤ 1`, `tsupport χ_b ⊆ U_b`, `Σ_b χ_b = 1` on an open `O ⊇ closure S`. Put
`K = closure S ∩ ⋃_{a≠b} (tsupport χ_a ∩ tsupport χ_b)`. It is the intersection of a compact set and a finite union of closed sets, so compact, and `K ⊆ S`: a point of `K` is in `closure S ∩ U_a ∩ U_b`, and not in `frontier S` by `hfr`; `closure S \ frontier S = S` for `S` open.
*The constant.* `dbar χ_b` is smooth on `X` (M01 (11)), so M03 (13) gives `M_b ≥ 0` with `length S (dbar χ_b) ≤ M_b` on the compact `K`; this is the only use of `hH`. Let `B₀ = Σ_b M_b`, `C_K` the constant of `HasCompactDbar S` for `K`, and `C = 1 + C_K B₀`. It depends only on `S, U, χ`.
*Given `c`*, put `c⁰_ab = c_ab` on `U_a ∩ U_b ∩ S`, `0` elsewhere. `c⁰_aa = 0` (cocycle with `a=b=d`), and on `S ∩ U_a ∩ U_b`, `c⁰_ab = -c⁰_ba`. Define `s_a = Σ_b χ_b c⁰_ab` and the form
`ω = Σ_a Σ_b mulFun (χ_a c⁰_ab) (dbar χ_b)`.
1. *`ω` is smooth on `S`, and zero on `S \ K`.* Term `(a,b)`, `a ≠ b` (`a = b` gives `0`), and `x ∈ S`. If `x ∈ tsupport χ_a ∩ tsupport χ_b`: near `x` we are in the open set `U_a ∩ U_b ∩ S`, where `χ_a c_ab` is smooth (M01 (9)). If not, one of the factors `χ_a`, `dbar χ_b` is `0` near `x`. So `isSmoothOn_mulFun_of_locally` applies, then `IsSmoothOn.sum`.
   In the second case the term is zero at `x`; so if `x ∈ S \ K`, all terms are zero at `x`. Nothing is asked of `ω` off `S`: `HasCompactDbar` looks only at `S`.
2. *`dbar s_a = ω` on `U_a ∩ S`.* Each `χ_b c⁰_ab` is smooth on `U_a ∩ S`: near a point of `tsupport χ_b ⊆ U_b` the factor `c_ab` is holomorphic; elsewhere it is `0`. So `dbar s_a = Σ_b c⁰_ab dbar χ_b` there. On the other side, let `x ∈ U_a ∩ S`. In `Σ_{a'} χ_{a'} Σ_b c⁰_{a'b} dbar χ_b` only
   `a'` with `χ_{a'}(x) ≠ 0` (so `x ∈ U_{a'}`) and `b` with `x ∈ tsupport χ_b ⊆ U_b` count, and then `c_{a'b} = c_{a'a} + c_{ab}`. So the inner sum is `c_{a'a}(x) dbar(Σ_b χ_b)(x) + Σ_b c_ab dbar χ_b(x)`; `Σ_b χ_b = 1` on the open set `O ⊇ S`, so its `dbar` is `0` at `x`. As `Σ_{a'} χ_{a'}(x) = 1`, the claim follows.
3. *Definition and bounds.* On `K`, by M01 Lemma 4, `length S ω ≤ Σ_a Σ_b χ_a |c⁰_ab| length S (dbar χ_b) ≤ Σ_b M_b = B₀`, because `Σ_a χ_a ≤ 1` and `|c⁰_ab| ≤ 1`; on `S \ K` the length is `0`. `HasCompactDbar` gives `u` with `IsDbarSol S u ω` and `‖u‖ ≤ C_K B₀` on `S`. Put `G_a = s_a - u` on `U_a ∩ S`.
   There `IsDbarSol` holds for `G_a` and the datum `0` (step 2 and `IsDbarSol.sub`), so `G_a` is holomorphic (`isDbarSol_zero_iff`). `‖s_a‖ ≤ Σ_b χ_b ≤ 1`. So `‖G_a‖ ≤ C`.
4. *Differences.* For `x ∈ U_a ∩ U_{a'} ∩ S`: `G_a - G_{a'} = Σ_b χ_b (c⁰_ab - c⁰_{a'b})`; where `χ_b(x) ≠ 0`, `x ∈ U_b` and `c_{a'b} = c_{a'a} + c_{ab}`, so each bracket is `-c_{a'a} = c_{aa'}`; the sum is `c_{aa'}(x)` (`Σ_b χ_b(x) = 1`). ∎ (170 lines)

**F. `hasCompactDbar`.** Let `K ⊆ S` be compact, `η` smooth on `S` with coefficients zero on `S \ K`, `length S η ≤ B` on `S`. Let `η' = mulFun (S.indicator 1) η`. It is smooth on `X`: on the open `S` it is `η`; if `x ∉ S`, then `x ∉ K`, and on the open set `Kᶜ`, `η' = 0`
(on `S \ K` by hypothesis, off `S` by definition). So `η'` is admissible, `u = T η'` solves the equation on `S`, is smooth there, and `|u| ≤ 12 m B`. `C = 12 m`. ∎ (25 lines)

## Attack
- In E the constant is independent of `c`, because `B₀` bounds only the forms `dbar χ_b`, which are fixed before `c`. The metric enters through one fact: on a compact subset of `S` the density has a positive lower bound (M03 (13)).
- `S` connected is not used. `S = ∅`: `K = ∅`, all is trivial. `ι` empty: `closure S = ∅`.
- `hfr` is necessary: with sets that meet on the frontier, bounded data need not have bounded solutions (`log`-type growth).
- Partition of unity near `closure S`, not on `X`: elsewhere the sum may be less than 1; not used there.

## Size and risks
320 (compiled, to be moved) + 60 + 40 + 165 + 170 + 25 = **780 lines**, 460 new. Risk: medium-low, only length. No unproved step.
Comparator: `exists_simple_pole` has no constant with `windingNumber` (checked in lemma3_route.md); repeat the check for the final theorem.
