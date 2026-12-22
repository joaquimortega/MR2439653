# M08 Extension: the disc weights of (2.1) and Definition 8

Agent B, 2026-12-22. Nothing is proved in Lean. [S] = the statement elaborates in `scratch/bpB_Skeleton.lean`.

## Purpose
For each end `i` of `S` and each weight `(φ, μ)` build a weight `(φ_i, μ_i)` on the disc with two-sided bounded Laplacian, `|φ_i - φ|` bounded in the funnel, and `Δφ_i = Δφ` near the circle.
The paper says "we assume φ smooth, otherwise approximate". Here φ is **only continuous** and `Δφ = μ` a measure. No approximation is needed: φ is locally Lipschitz because `μ ≤ C dA`, and the cut-off is handled by a
weak product rule.

## Imports
Defs; `AnalysisToolkit` (`Weights/Subharmonic`, `Weights/LocalApprox`, `AveragingKernel`, `RadialKernel`); `TauCeti.Analysis.Complex.Conformal.Laplacian`; Mathlib `Analysis/Calculus/Rademacher`, `MeasureTheory/Function/Jacobian`. From M03/M04: N1, N3 below.

## Definitions
```lean
-- `S.funnel i t = {x ∈ (S.collar i).source | t < ‖S.collar i x‖ ∧ ‖S.collar i x‖ < 1}`: M04
structure IsDiscWeight (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop where
  weight : IsSubharmonicWeight (ball 0 1) φ μ
  bounds : ∃ a b : ℝ, 0 < a ∧ ENNReal.ofReal a • hyperbolicArea ≤ μ ∧ μ ≤ ENNReal.ofReal b • hyperbolicArea

/-- Definition 8. -/
structure IsAssociatedWeight (S : FiniteSurface X) (i : Fin S.numEnds) (φ : X → ℝ) (μ : Measure X)
    (φ' : ℂ → ℝ) (μ' : Measure ℂ) : Prop extends IsDiscWeight φ' μ' where
  abs_sub_le : ∀ t ∈ Ioo (S.inner i) 1, ∃ C : ℝ, ∀ x ∈ S.funnel i t, |φ' (S.collar i x) - φ x| ≤ C
  measure_eq : ∃ s ∈ Ioo (S.inner i) 1,
    μ'.restrict {ζ | s < ‖ζ‖} = (μ.restrict (S.funnel i s)).map (S.collar i)
```
All [S]. The funnel is `{t < |ψ_i| < 1}` for *any* `t ∈ (inner_i, 1)`, not the one bounded by the closed geodesic: the disc has no closed geodesic (paper, §2.1), and no statement depends on the choice.
"Any function with these properties" is the paper's Def. 8, so every theorem of M11, M12 is for *all* associated weights. The bound of `|φ' - φ|` is asked on `funnel i t` for each `t > inner_i` and not up to `inner_i`, because
the collar gives no control of φ at `|ζ| = inner_i` (that circle is not in the collar's source).

## Lemmas

**E1. Conformal invariance.** `U, V ⊆ ℂ` open, `h : U → V` a holomorphic bijection (`InjOn`, `h '' U = V`), `IsSubharmonicWeight V φ ν`. Then `IsSubharmonicWeight U (φ ∘ h) ν'` with `ν' = (ν.restrict V).map k`, `k = h⁻¹` on `V`.
*Proof.* Continuity and local finiteness: compositions; `ν'(K) = ν(h '' K)`. Let `χ` be a test function on `U` and `η = χ ∘ k` on `V`, `0` elsewhere: smooth, support `h '' tsupport χ` compact in `V`. By
`TauCeti.laplacian_comp_eq_norm_deriv_sq_smul`, `Δχ(z) = |h'(z)|² (Δη)(h z)` on `U` (as `χ = η ∘ h`). The real Jacobian of `h` is `|h'|²` (`ContinuousLinearMap.det_restrictScalars_smulRight_one`), so by
`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`: `∫_U φ(h)Δχ = ∫_U φ(h) (Δη)(h) |h'|² = ∫_V φ Δη = ∫ η dν = ∫ χ dν'`. ∎ 90 lines.

**E2. Localization.** `Ω` open; if every `z ∈ Ω` has an open `U_z ∋ z`, `U_z ⊆ Ω`, with `IsSubharmonicWeight U_z φ (ν.restrict U_z)`, and `ν Ωᶜ = 0`, then `IsSubharmonicWeight Ω φ ν`.
*Proof.* Compact `K ⊆ Ω`: finitely many smaller closed balls. For a test `χ`: `SmoothPartitionOfUnity.exists_isSubordinate` on `tsupport χ` gives `χ = Σ θ_j χ` (finite on the support); use each `U_j` and add. ∎ 50 lines.

**E3 [S]. All charts.** `theorem IsWeight.of_mem_maximalAtlas (hS : IsOpen S) (h : IsWeight S φ μ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) : IsSubharmonicWeight (e.target ∩ e.symm ⁻¹' S) (φ ∘ e.symm) ((μ.restrict e.source).map e)`.
*Proof.* Near `ζ = e x` take the atlas chart `e₀ = chartAt ℂ x`; `h = e₀ ∘ e.symm` is holomorphic and injective on `U = e.symm.trans e₀`-source `∩ e.symm ⁻¹' S`, `φ ∘ e.symm = (φ ∘ e₀.symm) ∘ h` on `U`, and the measures correspond
(`Measure.map_map` on `e.source ∩ e₀.source`). E1, then E2. ∎ 60 lines.

**E3'. The same for the bounds.** If `HasBoundedLaplacian S μ` with constants `c, C`, then for every `e` in the maximal atlas `c•A_e ≤ (μ.restrict e.source).map e ≤ C•A_e`, `A_e = hypDensity S e (e.symm ζ)² dm` on `e.target ∩ e.symm ⁻¹' S`.
*Proof.* Two measures with `ν₁ ≤ ν₂` near every point of a second countable space satisfy `ν₁ ≤ ν₂` (countable cover, disjoint pieces). On an overlap, `A_{e₀}` is carried to `A_e` by the change of variables, as
`hypDensity S e p = hypDensity S e₀ p · |(e₀ ∘ e.symm)'(e p)|` (M03, N3) (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`). ∎ 80 lines. *E3 and E3' belong naturally to M01/M03; if agent A has them, delete them here.*

**E4. Local Lipschitz.** `IsSubharmonicWeight Ω φ ν`, `Ω` open, and `ν ≤ M•volume` on a ball `B(a,R) ⊆ Ω`. Then φ is Lipschitz on `B̄(a, R/4)`. So if this holds near each point, φ is `LocallyLipschitzOn Ω`.
*Proof.* `IsSubharmonicWeight.exists_differentiableOn_re_approx_of_le_smul` (`Weights/LocalApprox`; its hypothesis is `μ.restrict (ball a R) ≤ M • volume`, `M : ℝ≥0`) gives `g` holomorphic on `B(a,R)` with `φ - Re g` Lipschitz with constant `4MR` near `a`; `g` is `C¹`, so Lipschitz on compact balls. ∎ 25 lines.

**E5. Weak product rule.** `Ω = {r < |ζ| < 1}`, φ `LocallyLipschitzOn Ω`, `IsSubharmonicWeight Ω φ ν`. Let `χ : ℂ → ℝ` be smooth, `χ = 0` for `|ζ| ≤ r₁`, `χ = 1` for `|ζ| ≥ r₂`, `r < r₁ < r₂ < 1`. There is a bounded measurable
`q : ℂ → ℝ`, zero off `{r₁ ≤ |ζ| ≤ r₂}`, with: for each test function `η` on `D`, `∫ φχ Δη = ∫ χη dν + ∫ q η dm`.
*Proof.* Let `κ` be smooth with compact support in `Ω`, `κ = 1` near `{r₁ ≤ |ζ| ≤ r₂}`. `φ̂ = κφ` (zero off `Ω`) is locally Lipschitz with compact support, so `LipschitzWith` some constant
(`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` and extension by zero). Write `∂₁ = lineDeriv · 1`, `∂₂ = lineDeriv · I`. Put `q = φ̂ Δχ + 2(∂₁φ̂ ∂₁χ + ∂₂φ̂ ∂₂χ)`: measurable (`measurable_lineDeriv`), bounded
(`norm_lineDeriv_le_of_lipschitz`), supported where `∇χ` or `Δχ` is not zero.
Since `χη` is a test function on `Ω`: `∫ φ Δ(χη) = ∫ χη dν`, and `Δ(χη) = χΔη + 2∇χ·∇η + ηΔχ`. So `∫ φχΔη = ∫ χη dν - 2∫ φ∇χ·∇η - ∫ φηΔχ`. In the last two integrals φ may be replaced by `φ̂`. For `j = 1,2` the function `η ∂_jχ` is smooth
with compact support, and `LipschitzWith.integral_lineDeriv_mul_eq` gives `∫ φ̂ ∂_j(η∂_jχ) = -∫ ∂_jφ̂ · η∂_jχ`. As `∂_j(η∂_jχ) = ∂_jη∂_jχ + η∂_j²χ`: `∫ φ̂∇χ·∇η = -∫ η∇φ̂·∇χ - ∫ φ̂ηΔχ`. Insert:
`∫ φχΔη = ∫ χη dν + 2∫ η∇φ̂·∇χ + 2∫φ̂ηΔχ - ∫φ̂ηΔχ = ∫ χη dν + ∫ qη`. ∎ 120 lines.

**E6₀ (a weight given only near the end; M16-N3) [S].**
```lean
theorem exists_discWeight_of_annulus {r₀ r₃ a b : ℝ} (h₀ : 0 < r₀) (h₃ : r₀ < r₃) (h₁ : r₃ < 1) (ha : 0 < a) {f : ℂ → ℝ} {ν : Measure ℂ}
    (hf : IsSubharmonicWeight {ζ | r₀ < ‖ζ‖ ∧ ‖ζ‖ < 1} f ν)
    (hl : ENNReal.ofReal a • hyperbolicArea.restrict {ζ | r₀ < ‖ζ‖} ≤ ν) (hu : ν ≤ ENNReal.ofReal b • hyperbolicArea) :
    ∃ φ' μ', IsDiscWeight φ' μ' ∧ μ'.restrict {ζ | r₃ < ‖ζ‖} = ν.restrict {ζ | r₃ < ‖ζ‖} ∧
      ∀ t, r₀ < t → ∃ C : ℝ, ∀ ζ : ℂ, t < ‖ζ‖ → ‖ζ‖ < 1 → |φ' ζ - f ζ| ≤ C
```
Nothing is assumed for `|ζ| ≤ r₀`. Its proof is the proof of E6 below, from *Cut-off* on; E6 is the case `f = φ ∘ ψ_i.symm`, `ν = push μ`. Prove E6₀ first.

**E6 (Theorem) [S] `exists_isAssociatedWeight`.**
```lean
theorem exists_isAssociatedWeight [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] (S : FiniteSurface X)
    (hc : IsCompact (closure S.carrier)) (hf : HasFunction (closure S.carrier)) {φ : X → ℝ} {μ : Measure X} (h : IsWeight S.carrier φ μ)
    (hb : HasBoundedLaplacian S.carrier μ) (i : Fin S.numEnds) : ∃ φ' μ', IsAssociatedWeight S i φ μ φ' μ'
```
*Proof.* Let `r = inner i`, choose `r < r₀ < r₁ < r₂ < r₃ < 1`, `Ω = {r₀ < |ζ| < 1}`, `f = φ ∘ ψ_i.symm`, `ν = (μ.restrict (funnel i r₀)).map ψ_i`. E3 and `IsSubharmonicWeight.mono`: `(f, ν)` is a weight on `Ω`. E3' and N1 (`t = r₀`): with
`A = hyperbolicArea = dm/(1-|ζ|²)²` and `hypDensity ∈ [k⁻¹, k]·2/(1-|ζ|²)`, `a•A ≤ ν ≤ b•A` on `Ω`, where `a = 4c/k²`, `b = 4Ck²`. On compact parts of `Ω` `A` is a bounded multiple of `dm`; E4 applies.
*Cut-off.* `χ(ζ) = 1 - smoothCutoff (r₁²) (r₂²) (|ζ|²)` (`contDiff_smoothCutoff`, `smoothCutoff_of_le`, `_of_ge`, `_mem_Icc`); `q` from E5, `|q| ≤ Q`.
*Convexifier.* `p = averagingProfile (r₂²) (r₃²)`, `ψ(ζ) = -(4π)⁻¹ regularizedNegLog p (r₃²) (|ζ|²)`: smooth on `ℂ`; `Δψ = averagingKernel (r₂²) (r₃²) =: k₀` (`laplacian_regularizedNegLog_norm_sub_sq` with centre 0: `Δ = -4π radialKernel`). So
`k₀ ≥ (πr₃²)⁻¹` for `|ζ| < r₂` (`indicator_le_averagingKernel`), and on `|ζ| = r₂` by continuity; `0 ≤ k₀ ≤ (πr₂²)⁻¹` (`averagingKernel_le`); `k₀ = 0` for `|ζ| ≥ r₃`; `ψ` is bounded on `D` (continuous on `closedBall 0 1`).
*Weight.* `M = πr₃²(Q+1)`, `φ' = χf + Mψ`, `μ' = ν_χ + (q + Mk₀)⁺ dm|_D`, `ν_χ = ν.withDensity (ofReal χ)`. For `|ζ| ≤ r₂`: `q + Mk₀ ≥ -Q + Q + 1 = 1`; for `|ζ| > r₂`: `q = 0`, so `q + Mk₀ ≥ 0`: the positive part changes nothing.
*It is a weight:* `φ'` is continuous on `D` (`χf = 0` for `|ζ| ≤ r₁`); `∫φ'Δη = ∫χη dν + ∫qη + M∫ψΔη`, and `∫ψΔη = ∫ηk₀` (`IsSubharmonicWeight.integral_mul_laplacian` of `isSubharmonicWeight_of_contDiffOn`). Finite on compacts, carried by `D`: clear.
*Bounds.* `|ζ| ≤ r₂`: `μ' ≥ dm ≥ (1-r₂²)² A`. `|ζ| > r₂`: `χ = 1`, `μ' ≥ ν ≥ a•A`. So `a' = min(a, (1-r₂²)²)`. Above: `ν_χ ≤ b•A`, `(q+Mk₀)dm ≤ (Q + M/(πr₂²))•A` as `A ≥ dm`; `b' = b + Q + M/(πr₂²)`.
*Associated.* For `|ζ| > r₃`: `χ = 1, q = k₀ = 0`, so `measure_eq` holds with `s = r₃`. On `funnel i t`: `φ' - f = (χ-1)f + Mψ`; the first term is bounded, being continuous with support in the compact `{t ≤ |ζ| ≤ r₂}` when `t > r`
(if `t ≤ r₀`, `f` is still continuous on `{r < |ζ| < 1}`). ∎ 140 lines.

**E9 (subtraction of area; for M16-N3 and M09 G5) [S].** `IsSubharmonicWeight_sub_area`: `Ω ⊆ D` open, `IsSubharmonicWeight Ω f ν`, `0 < a`, `0 ≤ s`, `(a+s)•A|_Ω ≤ ν ≤ b•A`, `A = hyperbolicArea`. There is `ν'` with `IsSubharmonicWeight Ω (f + (s/4) log(1-|ζ|²)) ν'`,
`ν' + s•A|_Ω = ν`, `a•A|_Ω ≤ ν' ≤ b•A`. *Proof.* `log(1-|ζ|²)` is smooth on `D` (`TauCeti.contDiffAt_neg_log_one_sub_norm_sq`) with Laplacian `-4/(1-|ζ|²)²` (direct computation; I found no such lemma in the libraries). `ν ≪ A` and both are σ-finite: `ν = A|_Ω.withDensity d`, `a+s ≤ d ≤ b` a.e.; `ν' = A|_Ω.withDensity (d - s)`.
(`Measure.sub_add_cancel_of_le` needs a finite measure, so use densities.) For a test `χ` on `Ω`: `∫(f + (s/4)log(1-|ζ|²))Δχ = ∫χ dν - s∫χ dA = ∫χ dν'`; the integrals are finite, `χ` having compact support. ∎ 45 lines.

**E10 (M16-N3, `exists_disc_weight_Lp`; the statement of M16 is met as it stands).** Hypotheses of M16: `IsWeight S φ (A_S+ν)`, `ε•A_S ≤ ν ≤ M•A_S`, `1 ≤ p`, `inner_i < s₀ < 1`. Also `HasFunction (closure S.carrier)` (automatic in M16). *Proof.* `A_D = 4A`. Take `θ ∈ (0,1)` with `(1+ε)(1-θ) ≥ 1+ε/2` and, from `area_collar_ratio` (M04), `r₀ ∈ (s₀,1)`
with `(1-θ)A_D ≤ push A_S ≤ (1+θ)A_D` on `{r₀ < |ζ| < 1}`. There `n = push(A_S+ν)` satisfies `(1+ε/2)A_D ≤ n ≤ (1+M)(1+θ)A_D`, that is `(4+2ε)A ≤ n ≤ 4(1+M)(1+θ)A`; `(φ∘ψ_i⁻¹, n)` is a weight (E3).
E9 with `s = 4`, `a = 2ε`: `φ∘ψ_i⁻¹ + log(1-|ζ|²)` is a weight with measure `n - A_D`. Multiply by `1/p` (`IsSubharmonicWeight` is linear in the pair; 10 lines). E6₀ with any `r₃ ∈ (r₀,1)` gives `Φ, m`, with `s₁ = r₃` and `p•m + A_D = push(A_S+ν)` on `{|ζ| > s₁}`.
The bound of `|Φ - (φ∘ψ_i⁻¹ + log(1-|ζ|²))/p|` holds for `|ζ| > t`, `t > r₀`; on `{s₀ ≤ |ζ| ≤ t}`, compact in `{inner_i < |ζ| < 1}`, both functions are continuous. ∎ 50 lines. The hypothesis `1+ε ≤ Δφ` with a *strict* gap is what E9 needs; it is used only near the end.

**E7. The disc is a finite surface [S].** `def unitDisc (ρ : ℝ) (hρ : ρ ∈ Ioo 0 1) : FiniteSurface ℂ`: carrier `ball 0 1`, one end, `inner = ρ`, collar the identity on `{ρ < |ζ| < ρ⁻¹}` (`OpenPartialHomeomorph.ofSet`). The parameter ρ is
needed because the inner radii of `S` can be smaller than 1/2. Facts: `closure = closedBall 0 1` compact; `atlas ℂ ℂ = {refl}` (`chartedSpaceSelf_atlas`), so `IsWeight (ball 0 1) φ μ ↔ IsSubharmonicWeight (ball 0 1) φ μ`;
`HasBoundedLaplacian (ball 0 1) μ ↔` two-sided bound by `hyperbolicArea` (N8: `hypDensity = 2/(1-|ζ|²)`, factor 4). If `IsDiscWeight φ μ` then `IsAssociatedWeight (unitDisc ρ hρ) 0 φ μ φ μ` (take `C = 0`, any `s`). 90 lines.

**E8. Independence of the choice.** Two weights associated to the same `(φ, i)`: `|φ₁ - φ₂|` is bounded on `D` (near the circle by `abs_sub_le` for `t = (1+inner)/2`, and on `closedBall 0 t` by continuity). So `MemA`, `IsSampling`, `IsInterpolating`
and uniqueness on `D` do not depend on the choice. 25 lines. Same proof: if `|φ₁ - φ₂| ≤ C` on `V`, `supNorm V φ₁ f ≤ e^C supNorm V φ₂ f` (put this in M01 or here: `supNorm_le_of_abs_sub_le`).

## Interface
`IsDiscWeight`, `IsAssociatedWeight`, `exists_discWeight_of_annulus` (E6₀), E9, E10, `exists_isAssociatedWeight`, `IsWeight.of_mem_maximalAtlas`, E3', `unitDisc` and its dictionary, `supNorm_le_of_abs_sub_le`.
`S.collar i '' (Λ ∩ S.funnel i t)` is the set that M14-M16 call `S.pts i t Λ`. Also for M14: `measure_eq` gives equality of the measures near the circle, so densities near the boundary computed with `μ` or `μ_i` coincide.

**Check against the density modules.** M13-N2 is E1 (same form). M14-N5 for `μ`: E3'. M14 design remark: `unitDisc ρ hρ` (E7), any `ρ < s₀`. M15-N1: `exists_isAssociatedWeight` gives `IsDiscWeight`, and E7 turns it into `IsWeight (ball 0 1) φ_i μ_i ∧ HasBoundedLaplacian (ball 0 1) μ_i`;
`abs_sub_le` with `t = s₀`; `measure_eq` gives some `s`, and `s₁ = max s s₀`. M16-N3: E10. All fit.

## Needs
**N5 (M04)** `area_collar_ratio`, for E10 only; it also asks `HasFunction (closure S.carrier)`. So E10 needs `hf` too (against rv4 F1, which says that it does not); E6₀ and E9 do not. In M16 `X` is compact and connected, so `hf` comes from `hasFunction_of_closure_ne_univ` and its statement is unchanged.
In the posted M03, M04 these are `hypDensity_collar_global`, `hypDensity_change` and `measurable_hypDensity`, `hypDensity_ball_zero_one` and `hypEDist_ball_zero_one`; the funnel is `S.funnel i t` there (same definition; keep that one).
- **N1 (M04, `hypDensity_collar_global`).** `X` with `IsCompact (closure S.carrier)` **and `HasFunction (closure S.carrier)`** (M01): `∀ i, ∀ t ∈ Ioo (S.inner i) 1, ∃ k ≥ 1, ∀ x ∈ S.funnel i t, ofReal (k⁻¹ * (2/(1-‖ψ_i x‖²))) ≤ hypDensity S.carrier ψ_i x ≤ ofReal (k * (2/(1-‖ψ_i x‖²)))`.
- **N3 (M03, `hypDensity_change`).** Change of chart for `hypDensity`; measurability of `ζ ↦ hypDensity S e (e.symm ζ)`.
- **N8 (M03).** `hypDensity (ball 0 1) (refl) ζ = ofReal (2/(1-‖ζ‖²))`, `hypEDist (ball 0 1) z w = ofReal (2 * TauCeti.hyperbolicDist z w)`.

## Size and risks
E1-E3': 280; E4-E5: 145; E6₀, E6: 150; E7-E8: 120; E9-E10: 95 (E10 only for M16). Total about **790 lines**. Risks: E1/E3 (pushforwards of measures by partial homeomorphisms, tedious); E5 (integrals of products, integrability side goals). No mathematical risk.

## Attack
- `|ζ| = r₂` exactly has measure zero but the lower bound was checked there too. `Q` depends on φ: allowed, `a', b'` are not claimed to be uniform.
- Is `ψ` bounded *above and below* on `D`? Yes. It does not vanish near the circle: `ψ = (2π)⁻¹ log|ζ|` for `|ζ| ≥ r₃`; so `φ' ≠ φ` there, but `Δφ' = Δφ`. This agrees with the paper's own choice `ψ_i = ∫ log|z-w|/2π`.
- (2.1) with `M_i|z|²` would change `Δφ` near the circle; the construction here is the second one, of Def. 8. One construction serves both purposes.
- Proved on paper: everything. Not checked in Lean: everything except the statements.
