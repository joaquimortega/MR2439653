# M02 Lemma 3: bounded solution of dbar u = omega for compact data; Cousin problem with bounds

File `FiniteRiemannSurfaces/Lemma3.lean` (split in `Lemma3/Pole.lean`, `Local.lean`, `Operator.lean`, `Cousin.lean`). Paper: Lemma 3, p. 877. Statements type-checked in `scratch/bpA_Interface.lean` [T].
Steps 0-6 and 7a-7c are compiled in `scratch/L3*.lean` [C]. Here: the assembly (Step 7), the extension to measurable data, and the Cousin problem with bounds, with complete paper proofs.

## Notes on the statement of the paper
- The first sentence of Lemma 3 (a solution for *every* smooth ω, no bound) is **not** proved: the paper applies the lemma only to forms with compact support (Lemma 5, Theorem 6, Section 4). It would need Runge's theorem.
- The constant depends on `K`. A constant uniform in `K` is not claimed (the paper writes `C_K`).
- Hypothesis `closure S ≠ univ` instead of a `FiniteSurface`; it holds by `FiniteSurface.exists_notMem_closure` [C, L3Closure].
- **Addition to the overview:** `exists_bounded_cousin`, used by M06 (periods, function vanishing at one point) and by M09 (Cousin II of Lemma 5).

## Imports
M01; `TauCeti.Analysis.Complex.RiemannSurface.{Divisor.Cohomology.Vanishing, Divisor.RiemannRoch, FunctionField.Divisor, LocalNormalForm, IdentityTheorem}`; `AnalysisToolkit.Complex.CauchyTransform`;
`Mathlib.Geometry.Manifold.PartitionOfUnity`.

## Interface  [T]   (`X` compact connected Hausdorff, `IsManifold 𝓘(ℂ) 1 X`)
```lean
def HasFunction (A : Set X) : Prop := ∃ (H : X → ℂ) (W : Set X) (M : ℝ), IsOpen W ∧ A ⊆ W ∧
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H W ∧ (∀ x ∈ A, ‖H x‖ ≤ M) ∧ ∀ x ∈ W, ∀ c : ℂ, ∀ᶠ y in 𝓝[≠] x, H y ≠ c
theorem hasFunction_of_closure_ne_univ {S : Set X} (h : closure S ≠ univ) : HasFunction (closure S)
theorem exists_dbar_operator {S K K' : Set X} (hS : IsOpen S) (hne : closure S ≠ univ) (hK : IsCompact K) (hK' : IsCompact K') (hKK' : K ⊆ interior K') (hKS : K' ⊆ S) :
  ∃ (m : ℕ) (τ : Fin m → OpenPartialHomeomorph X ℂ) (r : Fin m → ℝ) (T : Form01 X → X → ℂ),
    (∀ j, τ j ∈ charts X ∧ (τ j).source ⊆ S ∧ 0 < r j ∧ closedBall 0 (2 * r j) ⊆ (τ j).target) ∧
    (∀ ω η, ω.IsAdm K → η.IsAdm K → T (ω + η) = T ω + T η) ∧
    (∀ (c : ℂ) ω, ω.IsAdm K → T (ω.mulFun fun _ ↦ c) = c • T ω) ∧
    ∀ ω, ω.IsAdm K → ContinuousOn (T ω) S ∧ IsWeakSol S (T ω) ω ∧
      (ω.IsSmoothOn univ → IsDbarSol S (T ω) ω ∧
        ∀ e ∈ charts X, ContDiffOn ℝ (⊤ : ℕ∞) (T ω ∘ e.symm) (e.target ∩ e.symm ⁻¹' S)) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ j, ∀ x ∈ (τ j).source, ‖τ j x‖ ≤ r j → ‖ω.coeff (τ j) x‖ ≤ M) →
        ∀ x, ‖T ω x‖ ≤ 6 * (∑ j, r j) * M) ∧
      ∀ x, ENNReal.ofReal ‖T ω x‖ ≤ 12 * m * ⨆ y ∈ K, ω.length S y
-- the same T, for M16 N5; `A` with `IsHypArea S A`, `LEN = (ω.length S ·).toReal`, `1 ≤ p < ∞`; to be proved inside the same theorem (one existential for T):
      eLpNorm (T ω) p (A.restrict K') ≤ C_p * eLpNorm LEN p (A.restrict K)  ∧  ∀ x ∈ S \ K', ENNReal.ofReal ‖T ω x‖ ≤ C₁ * eLpNorm LEN 1 (A.restrict K)
theorem exists_bounded_cousin {S : Set X} (hS : IsOpen S) (hne : closure S ≠ univ) {ι : Type} [Finite ι] {U : ι → Set X}
  (hU : ∀ a, IsOpen (U a)) (hcov : closure S ⊆ ⋃ a, U a) (hfr : ∀ a b, a ≠ b → U a ∩ U b ∩ frontier S = ∅) :
  ∃ C : ℝ, ∀ c : ι → ι → X → ℂ, (∀ a b, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (c a b) (U a ∩ U b ∩ S)) →
    (∀ a b, ∀ x ∈ U a ∩ U b ∩ S, ‖c a b x‖ ≤ 1) → (∀ a b d, ∀ x ∈ U a ∩ U b ∩ U d ∩ S, c a b x + c b d x = c a d x) →
    ∃ G : ι → X → ℂ, (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G a) (U a ∩ S)) ∧ (∀ a, ∀ x ∈ U a ∩ S, ‖G a x‖ ≤ C) ∧
      ∀ a b, ∀ x ∈ U a ∩ U b ∩ S, G a x - G b x = c a b x
```

and, in the form that M09 and M10 ask for (`scratch/bpB_Skeleton.lean`), `theorem hasCompactDbar (hS : IsOpen S) (hne : closure S ≠ univ) : HasCompactDbar S`.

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
These properties remain true for a smaller `r_w`, so we may also assume `V_w := τ_w.source ∩ τ_w ⁻¹' ball 0 r_w ⊆ interior K'` (open, contains `w`). `IsCompact.elim_nhds_subcover` gives `w_1..w_m`; index by `Fin m`. Let `χ_j` be a smooth partition of unity on the closed set `K` subordinate to `V_j`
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
5. *First bound.* If `‖ω.coeff τ_j x‖ ≤ M` when `x ∈ τ_j.source`, `‖τ_j x‖ ≤ r_j`, then `‖f_j‖ ≤ M` everywhere, so `‖localSol h_j f_j‖ ≤ 6 r_j M` on `X`. Add.
6. *Second bound.* If `f_j(ζ) ≠ 0`, `x = τ_j.symm ζ ∈ K` and `‖ζ‖ < r_j`, so `ball ζ r_j ⊆ closedBall 0 (2r_j) ⊆ τ_j.target`; M01 Lemma 5 with `ρ = r_j`: `‖f_j ζ‖ ≤ (2/r_j) sup_K length`. If the supremum is `∞`: for `m ≥ 1` the bound is trivial, for `m = 0`
   `T = 0`. If it is finite, `‖localSol h_j f_j‖ ≤ 6 r_j (2/r_j) sup = 12 sup`. Add `m` terms. ∎ (170 lines)

**E. `exists_bounded_cousin`.** Let `χ_b` (`b ∈ ι`) be a smooth partition of unity on the closed set `closure S`, `tsupport χ_b ⊆ U_b`. Put
`K = closure S ∩ ⋃_{a≠b} (tsupport χ_a ∩ tsupport χ_b)`. It is a finite union of closed sets, so compact, and `K ⊆ S`: a point of `K` is in `closure S ∩ U_a ∩ U_b`, and not in `frontier S` by `hfr`; `closure S \ frontier S = S` for `S` open. Take `T, τ_j, r_j` from D for `S, K` and a compact `K'` with `K ⊆ interior K' ⊆ K' ⊆ S` (`exists_compact_between`).
*The constant.* For each `j, b`, the function `x ↦ ‖(Form01.dbar χ_b).coeff τ_j x‖` is continuous on the compact `τ_j.symm '' closedBall 0 r_j`, so bounded, say by `M_{jb}`; let `M₀ = max_j Σ_b M_{jb}`, `n = card ι`, and
`C = 1 + 6 (Σ_j r_j) n M₀`. It depends only on `S, U, χ, T`.
*Given `c`*, put `c⁰_ab = c_ab` on `U_a ∩ U_b ∩ S`, `0` elsewhere. `c⁰_aa = 0` (cocycle with `a=b=d`), and on `S ∩ U_a ∩ U_b`, `c⁰_ab = -c⁰_ba`. Define `s_a = Σ_b χ_b c⁰_ab` and the form
`ω = Σ_a Σ_b mulFun (χ_a c⁰_ab) (dbar χ_b)`.
1. *`ω` is smooth on `X` and zero off `K`.* Term `(a,b)`, `a ≠ b` (`a = b` gives `0`). If `x ∈ S ∩ tsupport χ_a ∩ tsupport χ_b`: near `x` we are in the open set `U_a ∩ U_b ∩ S`, all factors are smooth. If `x ∉ tsupport χ_a` or `x ∉ tsupport χ_b`: the term is `0` near `x`.
   Remaining: `x ∈ tsupport χ_a ∩ tsupport χ_b`, `x ∉ S`. By the definition of `K` and `K ⊆ S`, `x ∉ closure S`; so `c⁰_ab = 0` near `x`. And the term at `x` is zero unless `x ∈ S ∩ tsupport χ_a ∩ tsupport χ_b ⊆ K`. So `ω` is `IsSmoothOn univ` and `IsAdm K` (M01 Lemma 3).
2. *`dbar s_a = ω` on `U_a ∩ S`.* Each `χ_b c⁰_ab` is smooth on `U_a ∩ S`: near a point of `tsupport χ_b ⊆ U_b` the factor `c_ab` is holomorphic; elsewhere it is `0`. So `dbar s_a = Σ_b c⁰_ab dbar χ_b` there. On the other side, let `x ∈ U_a ∩ S`. In `Σ_{a'} χ_{a'} Σ_b c⁰_{a'b} dbar χ_b` only
   `a'` with `χ_{a'}(x) ≠ 0` (so `x ∈ U_{a'}`) and `b` with `x ∈ tsupport χ_b ⊆ U_b` count, and then `c_{a'b} = c_{a'a} + c_{ab}`. So the inner sum is `c_{a'a}(x) dbar(Σ_b χ_b)(x) + Σ_b c_ab dbar χ_b(x)`; `Σ_b χ_b = 1` on the open set `S`, so its `dbar` is `0` at `x`. As `Σ_{a'} χ_{a'}(x) = 1`, the claim follows.
3. *Definition and bounds.* `G_a = s_a - T ω` on `U_a ∩ S`. It is smooth with `dbar G_a = 0`, so holomorphic (`differentiableAt_iff_dbar_eq_zero`). `‖s_a‖ ≤ Σ_b χ_b ≤ 1`. For `‖τ_j x‖ ≤ r_j`: `‖ω.coeff τ_j x‖ ≤ Σ_a Σ_b χ_a M_{jb} ≤ n M₀`. By the first bound of D, `‖T ω‖ ≤ 6 (Σ r_j) n M₀`. So `‖G_a‖ ≤ C`.
4. *Differences.* For `x ∈ U_a ∩ U_{a'} ∩ S`: `G_a - G_{a'} = Σ_b χ_b (c⁰_ab - c⁰_{a'b})`; where `χ_b(x) ≠ 0`, `x ∈ U_b` and `c_{a'b} = c_{a'a} + c_{ab}`, so each bracket is `-c_{a'a} = c_{aa'}`; the sum is `c_{aa'}(x)`. ∎ (190 lines)

**F. `hasCompactDbar`.** Let `K ⊆ S` be compact, `η` smooth on `S` with coefficients zero on `S \ K`, `len η ≤ B` on `S`. Let `η' = mulFun (S.indicator 1) η`. It is smooth on `X`: on the open `S` it is `η`; if `x ∉ S`, then `x ∉ K`, and on the open set `Kᶜ`, `η' = 0`
(on `S \ K` by hypothesis, off `S` by definition). So `η'` is admissible, `u = T η'` solves the equation on `S`, is smooth there, and `|u| ≤ 12 m B`. `C = 12 m`. ∎ (25 lines)

**G. `L^p` bounds (M16, N5; only for Theorems 16-17).** The two bounds above, for the same `T` and every `ω` with `IsAdm K`, `1 ≤ p < ∞`, constants depending on `K, K', S, p, T` only.
*Proof.* One `j`; add over `j`. On `closedBall 0 r_j` (compact in `τ_j.target`) the density of `A` in `τ_j` and `κ = hypDensity S τ_j` lie between two positive constants (M03 (8)), so `A ≃ dm` and `‖f_j‖ ≤ C LEN∘τ_j.symm`; hence `‖f_j‖_{L^p(dm)} ≤ C‖LEN‖_{L^p(K)}`, and for `p = 1`.
`L_j = τ_j '' tsupport χ_j` is compact in `ball 0 r_j`; `δ_j = dist(L_j, {‖ζ‖ ≥ r_j}) > 0`.
(a) *`x ∈ S`, `x ∉ V_j`.* Then `h_j x ∉ ball 0 r_j` (if `h_j x = ζ` with `‖ζ‖ < r_j`, (*) gives `x ∈ τ_j.source`, `τ_j x = ζ`, so `x ∈ V_j`). If `h_j x = ∞` the value is `0`; if not, `‖C f_j(h_j x)‖ ≤ π⁻¹∫‖f_j‖/‖h_j x - ζ‖ ≤ ‖f_j‖₁/(πδ_j)`. As `V_j ⊆ K'` for all `j`, this is the second bound; and on `K' \ V_j` it gives the first one, since `A(K') < ∞` and `‖·‖_{L¹(K)} ≤ C‖·‖_{L^p(K)}` (Hölder).
(b) *`x ∈ V_j`.* The value is `C f_j(τ_j x)`, `‖τ_j x‖ < r_j`. There `|C f_j| ≤ k ⋆ |f_j|`, `k(ζ) = 1/(π|ζ|)` on `ball 0 (2r_j)`, `0` elsewhere, `‖k‖₁ = 4r_j`. Young: `‖k ⋆ |f_j|‖_p ≤ ‖k‖₁‖f_j‖_p` (`eLpNorm_convolution_le` in `TauCeti/Analysis/Convolution/Young.lean`, compiled in the store). Go back with `A ≃ dm`. ∎ (130 lines) **[P]**
*Not provided:* data that are only in `L^p`, not locally bounded. The formula for `T` and the bounds extend to them (`f_j ∈ L¹`), but `T` is then additive only a.e., `Tω` is not continuous, and the weak equation needs M01 Lemma 7 for `L¹_loc` functions (same change of variables with `integrableOn_image_iff_integrableOn_abs_det_fderiv_smul`; about 80 more lines).
It is not needed if Theorem 17 is stated for smooth forms, as M16 itself proposes. **Recommendation: do that.**

## Attack
- In E the first bound of D (coefficients in the charts of `T`), not the Poincaré length, makes the constant independent of `c` without any estimate of the metric.
- `S` connected is not used. `S = ∅`: `K = ∅`, all is trivial. `ι` empty: `closure S = ∅`.
- `hfr` is necessary: with sets that meet on the frontier, bounded data need not have bounded solutions (`log`-type growth).
- Partition of unity on `closure S`, not on `X`: outside `closure S` the sum may be less than 1; not used there.

## Size and risks
320 (compiled, to be moved) + 60 + 40 + 170 + 190 + 25 = **805 lines**, 485 new (and 130 for G, only for §4 of the paper; then M02 imports M03 for `hypDensity` bounds, or G goes in a separate file). Risk: medium-low, only length. No unproved step.
Comparator: `exists_simple_pole` has no constant with `windingNumber` (checked in lemma3_route.md); repeat the check for the final theorem.
