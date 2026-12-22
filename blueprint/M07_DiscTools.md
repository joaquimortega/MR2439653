# M07 DiscTools: multipliers and dbar in the disc, ported from MR1949832

Agent B, 2026-12-22. **Nothing here is proved in Lean.** The statements marked [S] elaborate (`scratch/bpB_Skeleton.lean`, proofs `sorry`). "Proved" below means proved on paper.

## Purpose
Paper: [13] (multiplier with separated zeros, used in Lemma 5) and [8, Theorem 2] (sup estimate for dbar, used in Theorem 6).
Three facts, with constants that depend only on the bounds `a, b` of the Laplacian:
1. a holomorphic `h` with `|h| ~ e^ψ` off a **uniformly separated** zero set (not stated in MR1949832: proved here);
2. finitely many `h_j` with `max |h_j| ~ e^ψ` everywhere (OC `prop2_disc_unif`);
3. smooth solutions of `dbar u = g` with a sup estimate (from OC `theorem2_uniform`).

## Imports
`OrtegaCerdaMultipliers.Theorem2` (vendored; it imports `SeveralMultipliers`), `AnalysisToolkit`, `TauCeti.Analysis.Complex.Wirtinger.DolbeaultLemma`. No dependence on M01-M06.

## Part A. The port, v4.36.0 -> v4.37.0-rc2
Source: `/data/lean/papers-lean/MR1949832/OrtegaCerdaMultipliers/` (read only: copy). The closure of `theorem2_uniform` is 44 files, 25343 lines, importing only Mathlib and each other.
**Recommendation: copy the 44 files unchanged, namespace `OC`, as a second `lean_lib OrtegaCerdaMultipliers` of this project, and repair what breaks.** Do not rewrite them on the toolkit: the overlap is
real (table below) but the doubling, partition and multiplier files use the `OC` versions everywhere; replacing them would touch thousands of lines. Only the bridges of Part B speak both languages.

Order (each group builds after the previous ones; run one build per group):
| # | Files | Remarks |
|---|---|---|
| 1 | `Defs` | `module`; no proofs of weight. If the project is `module`, keep `public import` |
| 2 | `Foundations/Basic`, `Wirtinger`, `Polar`, `Separated`, `Pompeiu`, `DiscGeometry`, `Hyperbolic`, `HyperbolicExtra` | not modules |
| 3 | `Quadrature`, `LogModulus` | `LogModulus` is a `module` |
| 4 | `Potential/Radial`, `Fundamental`, `Weyl`, `Local`, then `LogModulusWeak` | |
| 5 | `Doubling/AbstractBase`, `Abstract`, `Uniform`, `Plane`, `Line`, `HypDisc`, `Export`, `Quant` | |
| 6 | `Partition/Rectangles`, `Cayley`, `LineCuts`, `Lemma4` | the longest files |
| 7 | `ModelKernelsBase`, `ModelKernels` | |
| 8 | `Multiplier/Defs`, `Basic`, `Cells`, `Kernel`, `NearField`, `Nodes`, `CellBounds`, `Estimates`, `Assembly`, `Potential`, `Theorem4` | |
| 9 | `Regularization`, `SeveralMultipliers`, `Theorem2` | goal |

Expected breakage: renamed or deprecated lemmas (`add_apply`, `smul_apply`), `simp` normal forms, instance names. A non-module file may import a module, not conversely: the project files that import `OC` must
not be `module`s, or all 44 files get `module` and `public` headers. *Decide this first*: `Defs.lean` of this project is a `module`; M07 and later files need not be.
Cost, a guess (no file was compiled with v4.37): 150-600 changed lines.

What the library (v0.2.0) already has, **not** to be used as a replacement but useful if a file does not port: Wirtinger calculus, Pompeiu, Weyl (`Complex/WeakDbar`), `Complex/LogModulus`, radial and local potentials
(`Weights/RadialKernel`, `LocalPotential`), doubling measures and mass radius (`Measures/LocallyDoubling`, `MassRadius`), moment matching (`Measures/MomentMatching`). Not in the library: `Partition/*`, `Multiplier/*`,
`ModelKernels*`, `Regularization`, `SeveralMultipliers`, `Theorem2`, and the classes with explicit constants of `Doubling/Quant`.

## Part B. Bridges
Write `D = ball (0:ℂ) 1`, `β = TauCeti.hyperbolicDist` (artanh, so half of the distance of the paper), `A = hyperbolicArea`.

**B1.** `OC.hypDist z w = TauCeti.hyperbolicDist z w`. OC: artanh(|z-w|/|1-conj z * w|); TauCeti: artanh |(z-w)/(1-conj w * z)|. Equal: `norm_div`, and `1 - conj w * z = conj (1 - conj z * w)` has the same norm.
**B2.** `OC.hypArea = AnalysisToolkit.hyperbolicArea` (both are `dm/(1-|z|²)²` on `D`). Unfold; congruence of densities.
**B3.** `AnalysisToolkit.IsSubharmonicWeight D ψ μ → OC.IsSubharmonicWeight D ψ μ`: the four fields one by one (`measure_lt_top -> finite_of_compact`, `measure_compl -> carried`, `integral_mul_laplacian -> laplacian_eq`).
**B4.** `OC.dbar = AnalysisToolkit.dbar` and `OC.IsWeakDbarSol = AnalysisToolkit.IsWeakDbarSol`: same formula, `rfl` or `funext; simp`.
About 60 lines.

## Part C. Separated zeros

**C1 (nodes on a circle).** Let `ζ₁₂ = exp(2πi/12)`. For `b ∈ D`, `0 < τ ≤ 1/6` put `w_l = b + τ(1-|b|²) ζ₁₂^l`, `l < 12`. Then
(a) `Σ_l w_l^0 = 12`, `Σ_l w_l = 12 b`; (b) `w_l ∈ D` and `β(b, w_l) ≤ 6τ ≤ 1`; (c) `|w_l - w_k| ≥ (τ/3)(1-|b|²)` for `l ≠ k`.
*Proof.* (a) `Σ ζ₁₂^l = 0`: `IsPrimitiveRoot.geom_sum_eq_zero`. (b) `OC.mem_disc_and_hypDist_le`. (c) `|ζ₁₂^l - ζ₁₂^k| = 2 |sin(π(l-k)/12)|` (`Complex.norm_exp_I_mul_ofReal_sub_one`); with `j = |l-k| ∈ [1,11]`,
replaced by `12-j` if `j > 6`, the angle is in `[π/12, π/2]` and `sin x ≥ (2/π)x` (`Real.mul_le_sin`) gives `≥ 2·(2/π)·(π/12) = 1/3`. ∎

**C2 (Euclidean to hyperbolic).** `b, w, w' ∈ D`, `|w-b| ≤ (1/6)(1-|b|²)`, `|w-w'| ≥ κ(1-|b|²)`, `0 ≤ κ ≤ 1/6`. Then `β(w,w') ≥ (2/3)κ`.
*Proof.* Put `E = 1-|b|²`, `D₀ = |w-w'|`. `1-|w|² ≤ E + (|b|²-|w|²) ≤ E + 2|b-w| ≤ (4/3)E`. `|1 - conj w * w'| = |1-|w|² + conj w (w - w')| ≤ (4/3)E + D₀`. The map `x ↦ x/((4/3)E + x)` increases, so
`ρ(w,w') ≥ κ/(4/3+κ) ≥ κ/(3/2) = (2/3)κ`. Finally `β ≥ ρ` (`OC.le_artanh_self`). ∎

**C3 (bounds of the mass radius).** `0<a`, `a•A ≤ μ ≤ b•A`, `ν = OC.lapNorm μ = μ/(2π)`. Then `b ≥ a > 0`, and with `ρ₋ = arsinh √(2/b)` one has `ρ₋ ≤ massRadiusDisc ν z ≤ ρ₊` for `z ∈ D`, `ρ₊` depending on `a, b` only.
*Proof.* `ν(hypBall z r) ≤ (b/2π) π sinh² r = (b/2) sinh² r` (`OC.hypArea_hypBall`). If this is `≥ 1` then `sinh r ≥ √(2/b)`; so `ρ₋` is a lower bound of the set in the `sInf`, which is nonempty by the mass condition
(`le_csInf`). Upper bound: `OC.measClassDisc_of_le_hypArea` for `μ`, `OC.MeasClassDisc.lapNorm` for `ν` with some radius `ρ₊`, and `OC.massRadiusDisc_le`. `a ≤ b`: evaluate on `hypBall 0 1`, of area `π sinh² 1 ∈ (0,∞)`. ∎

**C4 (greedy choice).** Data: cells `R, c` of `ν` with `N = 12` and constants `η₀, A₀` (`OC.lemma4_disc_quant`, `OC.IsMassPartition.exists_cells`: `β(c_i, w) ≤ A₀ ρ(c_i)` on `R_i`); `b_i = (1/12)∫_{R_i} ζ dν`, `b_i ∈ D`,
`β(c_i, b_i) ≤ A₀ρ₊` (`OC.barycentre_mem`). Put `M = 2A₀ρ₊ + 3`, `L = M/ρ₋`, `n` = number of colours of `OC.exists_separated_coloring_disc` for `L`, `P = 12n+1`, `s = 1/(12P)`, `T_k = 1/12 + k s` for `k < P`; so
`1/12 ≤ T_k < 1/6` and the values are `s` apart. Call `i ≠ j` *near* if `β(c_i, c_j) < M`.
*(a) at most `n` indices are near `i`.* Two near indices `j ≠ j'` with the same colour would have `β(c_j,c_j') ≥ L(ρ(c_j)+ρ(c_j')) ≥ 2M`, but `β(c_j,c_j') < 2M` by the triangle inequality.
*(b) choice.* By strong recursion on `i ∈ ℕ` (`Nat.strongRecOn`) choose `k_i` such that `||w - b_i|/(1-|b_i|²) - T_{k_i}| ≥ s/2` for every node `w` of a near cell `j < i`. Each `w` excludes at most one `k` (the values are
`s` apart), and there are at most `12 n < P` nodes. ∎
In Lean: a function `good (prev : ℕ → ℂ-finset)`; the clean way is the statement "for every finite set `W` with `|W| ≤ 12n` and every `b` there is `k < P` ...", then `choose`, then recursion. 60 lines.

**C5 (the nodes are separated).** With `τ_i = T_{k_i}` and the 12 nodes of C1 in each cell: two different pairs `(i,l) ≠ (j,l')` give points with `β ≥ δ := s/3`.
*Proof.* Same cell: C1(c) and C2 with `κ = 1/36`: `β ≥ 1/54 ≥ s/3`. Near cells, `j < i`: `|w-w'| ≥ ||w'-b_i| - |w-b_i|| ≥ (s/2)(1-|b_i|²)`; C2 with `κ = s/2`: `β ≥ s/3`. Otherwise
`β(w,w') ≥ M - 2(A₀ρ₊+1) = 1`. As `s ≤ 1/156`, all are `≥ s/3`. ∎ In particular all nodes are different and `OC.nodeCount Λ w = 1` on `OC.nodeSet Λ`.

**C6 (Theorem) [S] `exists_multiplier_disc`.**
```lean
theorem exists_multiplier_disc {a b : ℝ} (ha : 0 < a) :
  ∃ (δ C : ℝ) (c : ℝ → ℝ), 0 < δ ∧ 0 < C ∧ (∀ ε > 0, 0 < c ε) ∧
    ∀ (ψ : ℂ → ℝ) (μ : Measure ℂ), IsSubharmonicWeight (ball 0 1) ψ μ →
      ENNReal.ofReal a • hyperbolicArea ≤ μ → μ ≤ ENNReal.ofReal b • hyperbolicArea →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ C * Real.exp (ψ z)) ∧
        (∀ ε > 0, ∀ z ∈ ball (0 : ℂ) 1, (∀ w ∈ ball (0 : ℂ) 1, h w = 0 → ε ≤ TauCeti.hyperbolicDist z w) →
            c ε * Real.exp (ψ z) ≤ ‖h z‖) ∧
        (∀ w ∈ ball (0 : ℂ) 1, h w = 0 → analyticOrderAt h w = 1) ∧
        ∀ w ∈ ball (0 : ℂ) 1, ∀ w' ∈ ball (0 : ℂ) 1, h w = 0 → h w' = 0 → w ≠ w' → δ ≤ TauCeti.hyperbolicDist w w'
```
*Proof.* If no measure satisfies the hypotheses there is nothing to show; otherwise `b ≥ a` (C3; in Lean, `by_cases a ≤ b`, constants 1 in the other case). Apply `OC.multiplier_of_nodes_disc` with `N = 12`, `η = η₀`, `A = A₀`, `B = A₀ + 1/ρ₋`,
`ρ₀ = ρ₋/2`, `m_i = 2`, `Λ_i` the multiset of the 12 nodes. `IsNodes`: `card` clear; `mem` C1(b); `near`: `β(c_i,w) ≤ A₀ρ(c_i) + 1 ≤ B ρ(c_i)`; `moments` for `j = 0`: `ν(R_i) = 12`, `j = 1`: `12 b_i`, C1(a).
`2 ≤ m i` holds; the condition `massRadius ≤ ρ₀ → 3 ≤ m i` is empty as `ρ₀ < ρ₋`. Let `Z = nodeSet`, `d = hypDistSet z Z`, `ρ = massRadiusDisc μ z ∈ (0, ρ₊']`. `Thm4BoundsDisc` gives
`C₀⁻¹ (d/ρ)^M ≤ |h|e^{-ψ} ≤ C₀ d/ρ ≤ C₀²` (`OC.upper_of_bounds`), and `d ≥ ε` gives `|h| ≥ C₀⁻¹ (ε/ρ₊')^M e^ψ` (`OC.lower_of_bounds`). Orders: `nodeCount = 1`. Separation: C5. ∎
The constants `Cd, R₀` come from `measClassDisc_of_le_hypArea` and depend only on `a, b`; `C₀, M` depend on `Cd, R₀, η₀, A₀, B, ρ₀`; `M` here is the exponent, not that of C4.

## Part D. The other two facts

**D1 [S] `exists_multipliers_disc`.** `∃ n C, 0<C ∧ ∀ ψ μ` as above `∃ h : Fin n → ℂ → ℂ`, holomorphic on `D`, `‖h j z‖ ≤ C e^{ψ z}`, and `∀ z ∈ D, ∃ j, C⁻¹ e^{ψ z} ≤ ‖h j z‖`.
*Proof.* `OC.prop2_disc_unif`: its second conclusion gives for `z` an index `j` such that `z` is good for `j`, and the fourth gives the lower bound. ∎ 15 lines.

**D2 [S] `dbar_sup_disc`.** `∃ C > 0`, `∀ ψ μ` as above, `∀ g` smooth on `D`, `∀ B ≥ 0`, if `‖g z‖(1-‖z‖²) ≤ B e^{ψ z}` on `D`, then there is `u` smooth on `D` with `dbar u = g` and `‖u z‖ ≤ C B e^{ψ z}` **for all** `z ∈ D`.
*Proof.* 1. `measClassDisc_of_le_hypArea` gives the hypotheses of `OC.theorem2_uniform` (`doubling`, `mass`), so a constant `C`. The datum is continuous on `D`, so a.e. strongly measurable for `volume.restrict D`; its norm with `p = ∞` is `≤ B`
(`eLpNorm_exponent_top`, `eLpNormEssSup_le_of_ae_bound`; `‖g·((1-|z|²)e^{-ψ})‖ ≤ B`). So there is `u₀` with `IsWeakDbarSol D u₀ g` and `|u₀|e^{-ψ} ≤ C B` a.e. for `discMeasure`, hence a.e. for `volume.restrict D`
(the density `1/(1-|z|²)` is positive: `MeasureTheory.withDensity_absolutelyContinuous'`).
2. `IsOpen.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq` with `n = ⊤` gives `v` smooth on `D` with `dbar v = g` (bridge `conjWirtingerDeriv v z 1 = dbar v z`; it exists in the toolkit, `Complex/Wirtinger`).
3. `u₀ - v` is a weak solution with datum 0 (`IsWeakDbarSol.sub`, `isWeakDbarSol_of_contDiffOn`), so `= H` a.e. with `H` holomorphic (`IsWeakDbarSol.exists_differentiableOn_ae_eq`). Put `u = v + H`: smooth, `dbar u = g`, `u = u₀` a.e.
4. The set `{z ∈ D : ‖u z‖e^{-ψ z} > C B}` is open and null, so empty (`IsOpen.measure_pos`). ∎ 60-80 lines.
**D2' [S] `dbar_smooth_disc` (all exponents, smooth data; used by M10).** For `0 < a`, `b` there is `C : ℝ≥0` such that, for `ψ, μ` as above and `g` smooth on `D` with `‖g(1-|z|²)e^{-ψ}‖_{L^p(m₁)} < ∞` for **some** `p ≥ 1`, there is `u` smooth on `D`, `dbar u = g`, with
`eLpNorm (u e^{-ψ}) p m₁ ≤ C · eLpNorm (g(1-|z|²)e^{-ψ}) p m₁` for **every** `p ≥ 1`, `m₁ = dm/(1-|z|²)` on `D`. *Proof.* Steps 1-3 above, with `p` in place of `∞` in step 1 (the hypothesis of `OC.theorem2_uniform` is exactly "finite for some `p`"); `u = u₀` a.e.
No pointwise bound of `g` is assumed; this matters, as the data of Theorem 17 have none. Prove D2' first; D2 is the case `p = ∞` plus step 4. ∎ 10 lines more than D2.

**D3 (for M13, M16: `DbarEstimate`, their N1).** For `0 < a` there is `C` such that for `ψ, μ` as above and `f` measurable on `D` with finite right side for some `p ≥ 1` there is `u`, `IsWeakDbarSol D u f`, with
`eLpNorm (u e^{-ψ}) p m₁ ≤ C · eLpNorm (f(1-|z|²)e^{-ψ}) p m₁` for all `p ≥ 1`, `m₁ = OC.discMeasure`. *Proof.* `OC.measClassDisc_of_le_hypArea`, `OC.theorem2_uniform`, B1-B4. ∎ 20 lines.

## Interface
`exists_multiplier_disc`, `exists_multipliers_disc`, `dbar_sup_disc`, `dbar_smooth_disc` (D2'), D3 (used by M13 and M16), and the bridges B1-B4.

## Dependencies, size, risks
- Size: 25343 vendored lines (repairs unknown), plus about B 60, C 260, D 100 = 420 new lines.
- Risk 1 (main): the port. Mitigation: groups 1-9 above, one build each; do it before anything else of M08-M12 is written, since those files need only the three statements of the interface.
- Risk 2: 7 GB memory cap with `Partition/Lemma4` and `Multiplier/Potential` (not measured with v4.37).
- Risk 3: the recursion C4 is awkward; the finite statement inside it is easy.

## Attack
- `n = 0`: then no index exists, but the cells are indexed by `ℕ`; so `n ≥ 1`. The argument does not use it (`P ≥ 1`; with `n ≥ 1`, `P ≥ 13` as used in C5; prove `n ≥ 1` from `col 0 : Fin n`).
- Two nodes of far cells might coincide with a node of the same cell: excluded by C5, which treats all pairs.
- Is `ρ(c_i) > 0`? Yes, `≥ ρ₋`.
- The theorem does not say that the zeros avoid a compact set: not needed, see M09 (the zeros inside a disc are discarded there).
- Proved on paper: B, C, D. Only expected: that the 44 files port with small changes.
