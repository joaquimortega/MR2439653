# M14 Densities: (1.1) on `S` against the densities of the discs `D_i`

Status words as in M13: **[P]** proved here, **[P/std]** standard, **[N]** needed, **[E]** expected. (sk) = typechecks in `scratch/bpC_M14.lean`. (num) = checked numerically.
Revised after `reviews/rv3_densities.md` (F1, F2, F3, F7, F9).

## Purpose
p. 885 says that the densities (1.1) of `S` "can be transported" from the discs `D_i`, because only the behaviour near the boundary counts and the inequalities are strict. The formula (1.1) however takes the sup and inf over **all** `z ∈ S` and lets `r → ∞`, so the discs `D(z,r)` always meet the core in the end, and are not simply connected. This is gap N-02. The module closes it:

**`D⁺_φ(Λ) < 1` on `S` ⟺ a local condition near each end, for discs of a fixed radius ⟺ `D⁺ < 1` in every `D_i`**, and the same for `D⁻ > 1`.

The first equivalence is proved once, for a general `S`. The discs `D_i` are the special case `S = ball 0 1`, `X = ℂ` (see the design remark), so the second one costs nothing.

### The two steps
- **(a) From the density to the local condition.** Fixed radius `R`, `z` near the boundary: metrics, discs and Green functions of `S` and `D_i` are close. This is the argument of the paper.
- **(b) From the local condition to the density, for all `z ∈ S` and all large `r`.** Average `P = green (D_S(z,r)) z` with the kernel of the *fixed* radius `R` in the coordinate of each end. `P` is harmonic there, so averaging does not change it, except at three places: the core, near `z`, and the shell `r - a ≤ d(z,·) < r`. The three errors are `≤ ηr + C`, while `∫P dμ ≥ c r - C`.

### Design remark (for M03, M04, M05, M08)
**State the lemmas on `FiniteSurface X` with `[PreconnectedSpace X]`, `hS : IsCompact (closure S.carrier)` and `hH : HasFunction (closure S.carrier)` (M01) instead of `[CompactSpace X]`.** Then `D_i` is literally `Disc.unitDisc : FiniteSurface ℂ` (carrier `ball 0 1`, one collar, the identity on `{1/2 < |ζ| < 2}`). (sk): the structure accepts it; only `collar_mem` is left as `sorry` there. The counterexample of rv1 with `X = ℂ` is an unbounded `S`, excluded by this hypothesis.
`hH` holds in both cases: `hasFunction_of_closure_ne_univ` (M02) if `X` is compact and connected, `hasFunction_closedBall` (M01) for `X = ℂ`. M04, M05 and M10 use the same hypotheses. M08 (E7) has `unitDisc ρ hρ : FiniteSurface ℂ` with inner radius `ρ`: use that one here, with `ρ < s₀`, in place of `Disc.unitDisc` of the skeleton; `funnel S i t` is the set of M04.

## Imports
`Defs`, M01 (`HasFunction`), M03, M04, M05, M08 (E3', `unitDisc`), M13 (Part A only: `dd`, `gR`, `areaDisc`, `kap`, `discSum`, `discMass`, areas, packing), `AnalysisToolkit.Sequences.Density`, `AnalysisToolkit.Complex.Polar`.

## Definitions (sk)
`FiniteSurface.funnel`, `FiniteSurface.core`, `IsHypArea` and `areaDisc` are those of M04. New here:
```lean
noncomputable def FiniteSurface.pts (S) (i) (s) (Λ : Set X) : Set ℂ := S.collar i '' (Λ ∩ S.funnel i s)
noncomputable def FiniteSurface.push (S) (i) (s) (μ : Measure X) : Measure ℂ := (μ.restrict (S.funnel i s)).map (S.collar i)
def LCp (R ε s : ℝ) (Λ : Set ℂ) (μ : Measure ℂ) : Prop :=
  ∀ ζ, s < ‖ζ‖ → ‖ζ‖ < 1 → discSum R Λ ζ ≤ ENNReal.ofReal (1 - ε) * discMass R μ ζ
def LCm (R ε s) (Λ) (μ) : Prop :=
  ∀ ζ, s < ‖ζ‖ → ‖ζ‖ < 1 → ENNReal.ofReal (1 + ε) * discMass R μ ζ ≤ discSum R Λ ζ
```
On paper: `ψ_i = S.collar i`, `E_i(s) = funnel i s`, `d` = `hypEDist S` (finite on `S`), `V = D_S(z,r) = hypDisc S z r`, `P = P_{z,r} = green V z` (0 outside `V`), `P_i = P∘ψ_i⁻¹` on `Ω_i = {inner i < |ζ| < 1}`, `d_D = dd`, `A` the hyperbolic area of `S`, `A_D = areaDisc`, `ν = μ/2π`.

## Interface
All with `[PreconnectedSpace X]`, `(hS : IsCompact (closure S.carrier))`, `(hH : HasFunction (closure S.carrier))`.
```lean
theorem upperDensity_lt_one_iff (hS) (hH) (hΛ : Λ ⊆ S.carrier) (hb : HasBoundedLaplacian S.carrier μ)
  (hs : IsUniformlySeparated S.carrier Λ) (s₀) (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) :
  upperDensity S.carrier μ Λ < 1 ↔ ∃ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ s < 1, ∀ i, LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)     -- (sk)
theorem one_lt_lowerDensity_iff (the same) : 1 < lowerDensity S.carrier μ Λ ↔ (the same with LCm)                         -- (sk)
theorem upperDensity_lt_one_of_LCp : (∃ ε > 0, ∃ R ≥ 1, ∃ s < 1, ∀ i, LCp R ε s …) → upperDensity S.carrier μ Λ < 1        -- one radius is enough
theorem one_lt_lowerDensity_of_LCm : (∃ ε > 0, ∃ R ≥ 1, ∃ s < 1, ∀ i, LCm R ε s …) → 1 < lowerDensity S.carrier μ Λ
theorem density_iff_disc (s₁ < 1) (hb' : ∀ i, HasBoundedLaplacian 𝔻 (μ' i))      -- `μ' i = push i s₀ μ` on `{s₁ < |ζ|}`
  (he : ∀ i, (μ' i).restrict {ζ | s₁ < ‖ζ‖} = (S.push i s₀ μ).restrict {ζ | s₁ < ‖ζ‖}) :
  (upperDensity S.carrier μ Λ < 1 ↔ ∀ i, upperDensity 𝔻 (μ' i) (S.pts i s₀ Λ) < 1) ∧
  (1 < lowerDensity S.carrier μ Λ ↔ ∀ i, 1 < lowerDensity 𝔻 (μ' i) (S.pts i s₀ Λ))
theorem LCp_of_measure_close                                                                                            -- for M16
```
**There is no weight function in this module**: `μ` is used only through `c₁A ≤ μ ≤ C₁A`, which is `HasBoundedLaplacian S μ` for an `A` with `IsHypArea S A` (`exists_isHypArea`, M04). So M16 can use it for `ν/p`, which is the measure of no given `φ`. In the collars the bounds become `c₁'A_D ≤ push i s₀ μ ≤ C₁'A_D` (`N5_mu`: M08 E3' and `area_collar`), so `push i s₀ μ` is σ-finite and Fubini can be used in C3, C4.

## Needs
All for `S : FiniteSurface X` with `hS`, `hH`. The section `Needs` of the skeleton has the exact forms; the final names are given here. Uniform statements are written with their quantifiers, because the uniformity in `z` is the whole point.

**From M03 and M04 (metric).**
- **N1** `hypEDist S` is finite, symmetric, continuous and satisfies the triangle inequality on `S`. (Triangle and symmetry are immediate from chains.)
- **N2 (almost geodesic paths; `exists_almost_geodesic_Icc`, M03)** for `p, q ∈ S`, `ε > 0` there is `γ : ℝ → X`, continuous on `[0,1]`, with values in `S`, `γ 0 = p`, `γ 1 = q`, such that for every partition `0 = t₀ ≤ … ≤ t_n = 1`, `Σ d(γ t_k, γ t_{k+1}) ≤ d(p,q) + ε`. (Join the hyperbolic segments of the discs of a chain; in `𝔻` distance is additive on segments.)
- **N3** (`isCompact_closedBall`, `exists_isCompact_iUnion_hypDisc`, M04) `closure (hypDisc S z r) ⊆ S` compact; for `K ⊆ S` compact, `r > 0`: `⋃_{z∈K} hypDisc S z r` lies in a compact subset of `S`. Discs are open.

**From M04 (ends).**
- **N4 (ratio → 1, local form; `exists_dist_ratio`)** `∀ η > 0, ∃ s < 1, ∀ i, ∀ p q ∈ E_i(s), (d(p,q) ≤ 1 ∨ d_D(ψ_i p, ψ_i q) ≤ 1) → d_D ≤ (1+η) d ∧ d ≤ (1+η) d_D`.
- **N5 (areas; `area_collar`, `area_collar_ratio`)** for `inner i < s₀ < 1` there is `B ≥ 1` with `B⁻¹ A_D ≤ push i s₀ A ≤ B A_D` on `{s₀ < |ζ| < 1}`; for `η > 0` one can take `B = 1+η` if `s₀` is near 1 (the last part only for M16). With `HasBoundedLaplacian`: there are `0 < c₁ ≤ C₁` with `c₁A ≤ μ ≤ C₁A` and `c₁A_D ≤ push i s₀ μ ≤ C₁A_D` on `{s₀ < |ζ| < 1}` (the change of charts from the atlas to `ψ_i`: M08, E3 and E3').
- **N6 (`area_hypDisc`)** for every `a > 0`: `sup_{z∈S} A(D_S(z,a)) < ∞` and `inf_{z∈S} A(D_S(z,a)) > 0`.

**From M05 (Green functions).** `V ⊆ S` open with `closure V ⊆ S` compact, `z ∈ V`, `P = green V z`.
- **G1** (`green_nonneg`, `green_eq_zero`, `green_mono`, `exists_green_le`) `P ≥ 0`; `P = 0` off `V`; `V ⊆ V'` implies `green V z ≤ green V' z`; the same with `V' = S`. For `ε > 0`: `∃ C, ∀ z w ∈ S, d(z,w) ≥ ε → green S z w ≤ C`.
- **G2** (`isHarmonicOn_green`, `green_le_circleAverage`, `measurable_green`) `P_i` is harmonic on `ψ_i(V∖{z})`, and on `Ω_i∖{ψ_i z}` it satisfies the sub-mean value inequality `P_i(a) ≤ circleAverage P_i a ρ` for every closed disc in `Ω_i∖{ψ_i z}`. (Perron: each `v` of the family has it by the maximum principle; take the sup.) `P_i` is locally integrable and measurable.
- **G3 (weak equation with sign; `green_weak`, `green_weak_eq`)** for `E ∈ C_c^∞(Ω_i)`, `E ≥ 0`: `-∫ P_i ΔE dm ≤ 2π E(ψ_i z)`, the right side being 0 if `z ∉ source`. If moreover `tsupport E ⊆ ψ_i(V)`: equality, for every sign of `E`.
- **G4** (`exists_integral_green_le`) for `K ⊆ S` compact: `sup_{z∈S} ∫_K green S z dA < ∞`. For `a > 0`: `sup_{z∈S} ∫_{D_S(z,a)} green S z dA < ∞`. (Both follow from `green S z w ≤ log⁺(1/d(z,w)) + C` and N6.)
- **G5** (`exists_le_green`) for `K ⊆ S` compact there are `r₁, κ > 0` with `green (D_S(z,r)) z w ≥ κ` for `z, w ∈ K`, `z ≠ w`, `r ≥ r₁`.
- **G6** (`green_chart_disc`) conformal invariance and the disc: if `ψ_i⁻¹({d_D(ζ,·) < R}) = V ⊆ S` then `green V (ψ_i⁻¹ζ) (ψ_i⁻¹w) = gR R (d_D ζ w)`, `w ≠ ζ`.

At the pole `green V z z = 0` (`green_self`), so G1 holds for all `w`; it is used only for `w ≠ z` (the integrals do not see the point `z`, the sums have `d > 1/2`), and the skeleton asks only that. For `S = unitDisc ρ`, `X = ℂ`, M03-M05 apply as they stand.

---
# Part A. Distances in the ends (about 450 lines)
Fix `s₀` with `inner i < s₀ < 1` for all `i`. `Γ_i(s) = {|ψ_i| = s}`, a compact circle in `S`.

**A1 [P] (crossing).** `p ∈ E_i(s)`, `x ∈ S∖E_i(s)`, `ε > 0`: there is `u ∈ Γ_i(s)` with `d(p,u) + d(u,x) ≤ d(p,x) + ε`.
*Proof.* `γ` of N2. `E_i(s)` is open in `S` and its boundary in `S` is `Γ_i(s)` (`collar` is a homeomorphism onto the annulus; the part of `closure (E_i(s))` with `|ψ_i| = 1` is in `frontier S`, by `frontier_eq`). So `γ` meets `Γ_i(s)`; use the partition `0, t, 1`. ∎

**A2 [P] (both points in an end).** For `η ∈ (0,1/4]` there is `C_η` such that for all `i` and `p, q ∈ E_i(s₀)`: `(1-η) d_D(p,q) - C_η ≤ d(p,q) ≤ (1+η) d_D(p,q) + C_η`.
*Proof.* Let `s = s_η` be that of N4; enlarge it so that N4 holds on a neighbourhood of `closure E_i(s) ∩ S`, `s > s₀`.
*Reduction.* The set `{s₀ ≤ |ψ_i| ≤ s}` is compact in `S`, with finite diameter for `d` and for `d_D`. Replacing a point with `|p| < s` by the point of `Γ_i(s)` on the same ray changes `d` and `d_D` by at most a constant. So let `p, q ∈ closure E_i(s) ∩ S`.
*Upper bound.* Let `σ` be the `d_D`-segment. If `σ` stays in `{|ζ| ≥ s}`, divide it into `⌈d_D⌉` pieces of length `≤ 1`; N4 gives `d ≤ (1+η)d_D`. If not, let `u, u'` be its first and last points on `|ζ| = s`: `d(p,q) ≤ (1+η)d_D(p,u) + diam_d Γ_i(s) + (1+η)d_D(u',q) ≤ (1+η)d_D(p,q) + C`.
*Lower bound.* `γ` of N2 with `ε = 1`. If `γ` stays in `{|ψ_i| ≥ s}`: a partition with steps `d ≤ 1` (uniform continuity) and N4 give `d_D(p,q) ≤ (1+η)(d(p,q)+1)`. If not, let `u, u'` be its first and last points on `Γ_i(s)`. On the two extreme pieces the same argument gives `d_D(p,u) + d_D(u',q) ≤ (1+η)(d(p,q)+1)`, and `d_D(p,q) ≤ d_D(p,u) + diam_D Γ_i(s) + d_D(u',q)`. Finally `1/(1+η) ≥ 1-η`. ∎

**A3 [P] (one point in the end).** For `η ∈ (0,1/4]` there is `C_η`: for `i`, `z ∈ S∖E_i(s₀)`, `ζ ∈ E_i(s₀)`, with `b = d(z,Γ_i(s₀))` and `δ₀ = d_D(0,ψ_iζ)`: `b + (1-η)δ₀ - C_η ≤ d(z,ζ) ≤ b + (1+η)δ₀ + C_η`.
*Proof.* Upper: take `u ∈ Γ_i(s₀)` with `d(z,u) = b` (compact), `d(u,ζ)` by A2, and `|d_D(u,ζ) - δ₀| ≤ d_D(0,Γ)`. Lower: A1 and A2. (A2 is also true with `p ∈ Γ_i(s₀)`: start with a slightly smaller `s₀`.) ∎

**A4 [P] (discs of a fixed radius near the boundary).** For `R ≥ 1`, `η ∈ (0,1]` there is `s < 1` such that for all `i`, `|ζ| > s`, `p = ψ_i⁻¹(ζ)`: `ψ_i⁻¹{d_D(ζ,·) < R/(1+η)} ⊆ D_S(p,R) ⊆ ψ_i⁻¹{d_D(ζ,·) < (1+η)R}`, and `(1+η)⁻¹d_D ≤ d ≤ (1+η)d_D` between `p` and the points of these discs.
*Proof.* Take `s'` of N4 and `s > s'` so near 1 that `d_D(ζ,{|·| ≤ s'}) > 3R` and `d(p,Γ_i(s')) > 3R` for `|ζ| > s` (the second by A2). The segments and paths of length `< 3R` from `ζ` do not reach `|·| = s'`; divide them into steps `≤ 1` as in A2. ∎

**A5 [P] (packing on `S`).** (`A` from `exists_isHypArea`.) `Λ` uniformly separated: `P_S(a) := sup_{z∈S} #(Λ ∩ D_S(z,a)) < ∞`. `Λ` is finite in compact subsets of `S`. `pts i s₀ Λ` satisfies `Sep δ` for some `δ > 0`.
*Proof.* N6: disjoint discs `D_S(λ,ε)`, `ε ≤ 1`, inside `D_S(z,a+1)`. The last: N4 near the boundary, finitely many points elsewhere. ∎

---
# Part B. Two estimates for `P = green (D_S(z,r)) z` (about 700 lines)

**B1 [P] (num) `mass_lower`.** There are `c₀, C₀ > 0`: `∫_S P_{z,r} dA ≥ c₀ r - C₀` for all `z ∈ S`, `r > 0`.
*Proof.* It is enough to take `r ≥ r₀`. Let `θ : ℝ → ℝ` be smooth, convex, 0 on `(-∞,1]`, `0 ≤ θ' ≤ 1`, `θ(x) ≥ x - 2` (`θ(x) = ∫₀ˣ smoothTransition(y-1) dy`).
*Principle.* Let `W ⊆ ψ_i(V)` be open and `E₀` be smooth on `W` with `ΔE₀ dm = -A_D` and `{E₀ ≥ 1}` compact. Then `E = θ(E₀)`, extended by 0, is in `C_c^∞(ψ_i(V))` and `-ΔE = θ'(E₀)(-ΔE₀) - θ''(E₀)|∇E₀|² ≤ (-ΔE₀)`. By G3 (equality) `2πE(ψ_i z) = ∫P_i(-ΔE)dm ≤ ∫P_i dA_D`. So `∫P_i dA_D ≥ 2π(E₀(ψ_i z) - 2)`. (`y(ζ) = -log(1-|ζ|²)` has `Δy dm = A_D`.)

Choose `s₀ < s₃ < 1`, `s₄ = s₃^{1/8}`, and `η = 1/8` in A2.
- *Case 1: `z ∈ E_i(s₄)`, `d_D(ψ_i z, {|ζ| ≤ s₃}) ≥ r/8`.* `W = {d_D(ψ_i z,·) < r/8}`; it is in `ψ_i(V)`, since `d ≤ (9/8)(r/8) + C < r`. `E₀(ζ) = log((1-ρ(ψ_i z,ζ)²)/(1-tanh²(r/16)))`. `E₀(ψ_i z) = 2log cosh(r/16) ≥ r/8 - 2log 2`.
- *Case 2: `z ∈ E_i(s₄)`, `d_D(ψ_i z,{|ζ| ≤ s₃}) < r/8`.* Then `d_D(0,ψ_i z) ≤ r/8 + C`. `W = {s₃ < |ζ| < ϱ}`, `ϱ = tanh(r/4)`, that is `d_D(0,ζ) < r/2`. `W ⊆ ψ_i(V)`: `d ≤ (9/8)(r/8 + r/2 + C) + C ≤ 45r/64 + C' < r`; and `ψ_i z ∈ W`.
 `E₀(ζ) = log((1-|ζ|²)/(1-ϱ²)) - α log(ϱ/|ζ|)`, `α = log((1-s₃²)/(1-ϱ²))/log(ϱ/s₃)`. It is 0 on `∂W`, and `ΔE₀ dm = -A_D` (`log|ζ|` is harmonic).
 With `L = log 1/(1-ϱ²) ≥ r/2 - 2log 2`: `α ≤ 2L/log(1/s₃)` for `r` large, and `log(ϱ/|ψ_i z|) ≤ log(1/s₄) = ⅛log(1/s₃)`, so the last term is `≤ L/4`. `log(1-|ψ_i z|²) ≥ -d_D(0,ψ_i z) ≥ -r/8 - C`. Total: `E₀(ψ_i z) ≥ ¾L - r/8 - C ≥ r/4 - C'`. (num)
- *Case 3: `z ∈ core(s₄)`, compact.* G5 with `K = core(s₄) ∪ Γ_1(s₃)`: `P ≥ κ` on `Γ_1(s₃)`, off `z`. `W = {s₃ < |ζ| < ϱ} ⊆ ψ_1(V)` for `ϱ = tanh(r/4)` and `r` large (A2 or A3). `P_1 ≥ κ log(ϱ/|ζ|)/log(ϱ/s₃)` on `W`, by the minimum principle (`P_1` is harmonic, or superharmonic if `ψ_1 z ∈ W`, and `≥ 0`).
 `log(ϱ/x) ≥ ϱ - x` and `(1-x²)² ≤ 4(1-x)²`: `∫_W log(ϱ/|ζ|)dA_D ≥ 2πs₃∫_{s₃}^{ϱ}(ϱ-x)/(1-x)² dx ≥ 2πs₃[log((1-s₃)/(1-ϱ)) - 1] ≥ c r - C`.

N5: `A ≥ B⁻¹A_D` in the ends. ∎
*The point of case 2:* `z` in the end, `r` much larger than its depth. The disc `D_S(z,r)` contains the core, and the naive bound (a hyperbolic disc of `D_i` around `z`) gives only the depth of `z`, not `r`.

**B2 [P] `shell_estimate`.** For `a, η > 0` there is `C = C(a,η)`: for `z ∈ S`, `r > 0`, `∫_{r-a ≤ d(z,w) < r}P_{z,r}(w)dA(w) ≤ ηr + C`.
*Proof.* Fix `s₀ < s₀' < 1` and a smooth cut-off `X` on `𝔻`, 0 for `|ζ| ≤ s₀`, 1 for `|ζ| ≥ s₀'`. These do **not** depend on `η`. Let `η' ∈ (0,1/4]`.
1. In `core(s₀')` (compact): the integral is `≤ ∫green S z dA ≤ C` (G1, G4). It remains the part of the shell in `E_i(s₀')`, for each `i`.
2. *A radial function.* If `z ∈ E_i(s₀)`: `y(ζ) = -log(1-ρ(ψ_i z,ζ)²)`. If not: `y(ζ) = -log(1-|ζ|²)`. In both cases `Δy dm = A_D`, `|∇y| ≤ (density of the metric of D)`, and `y = 2log cosh(d_D/2) ∈ [d_D - 2log 2, d_D]`, `d_D` the distance to `ψ_i z`, or to 0.
3. *Position of the shell.* By A2 or A3 with `η'`, there are `Y₁ ≤ Y₂` with `Y₂ - Y₁ ≤ 4η'r + C`, `y ≤ Y₂` on `ψ_i(V∩E_i(s₀))` and `y ≥ Y₁` on the shell. Indeed `d_D ≤ (r-b+C)/(1-η')` on `V` and `d_D ≥ (r-a-b-C)/(1+η')` on the shell, `b ∈ [0,r+C]` (`b = 0` in the first case); if `b > r + C` then `V∩E_i(s₀) = ∅`.
4. *Barrier.* `L₀ = Y₂ - Y₁`, `Θ(x) = ∫₀ˣ smoothTransition(2u)(1 - smoothTransition(u-1-L₀))du` for `x ≥ 0`, 0 for `x ≤ 0`. `Θ` is smooth, `0 ≤ Θ ≤ L₀+2`, `0 ≤ Θ' ≤ 1`, `Θ' = 1` on `[1,1+L₀]`, `Θ'' ≤ 0` on `[1,∞)`, `|Θ''| ≤ C`.
 `E = X·Θ(Y₂+1-y)`: smooth, `≥ 0`, support compact in `Ω_i` (`y ≤ Y₂+1`).
5. *Its Laplacian on `ψ_i(V)`,* where `x = Y₂+1-y ≥ 1`. Where `X = 1`: `-ΔE dm = Θ'·A_D - Θ''|∇y|²dm ≥ Θ' A_D ≥ 0`, and `≥ A_D` on the shell. On `s₀ ≤ |ζ| ≤ s₀'`: `-ΔE ≥ -C_X(L₀+3)` times the density of `A_D`, `C_X` depending only on `X`.
6. G3: `∫_{shell∩E_i(s₀')}P_i dA_D ≤ 2πE(ψ_i z) + C_X(L₀+3)∫_{s₀≤|ζ|≤s₀'}P_i dA_D ≤ (L₀+3)(2π + C_X C_G)`, `C_G` from G4 and N5.
 The factor `C* = 2π + C_XC_G` does not depend on `η'`. With `L₀ ≤ 4η'r + C` and N5, choose `η' = η/(8BC*·numEnds)`. ∎
*Why a barrier in place of `P ≤ sup`:* the shell has area `~e^r`. The barrier bounds the integral directly, and does not ask that `X·Θ` be superharmonic in the core: what fails there costs only `(L₀+3)·O(1)`.

**B3 [P] (bad set).** For `a, η > 0`, `s < 1` there is `C`: for all `z, r`, `∫_{bad}P dA ≤ ηr + C`, `bad = core(s) ∪ D_S(z,a) ∪ {r-a ≤ d(z,·) < r}`. *Proof.* G1, G4, B2. ∎

**B4 [P] (bad points).** `Λ` uniformly separated, `a, η > 0`, `s < 1`: `Σ_{λ∈Λ∩bad, d(z,λ)>1/2}P(λ) ≤ ηr + C`.
*Proof.* Core: finitely many points (A5), each `P(λ) ≤ C` (G1, `ε = 1/2`). `D_S(z,a)`: `≤ P_S(a)` points, the same. Shell, `λ ∈ E_i(s)`, `d(z,λ) > a`: we may take `s` near 1 and `a ≥ 2`; `δ` is the separation of `pts i s Λ` (A5), `δ' = min(δ/2,1/4)`.
*Mean value on Euclidean discs* (`B4_mean`). Write `λ` for `ψ_i(λ)`; `t = tanh(δ'/2)`, `c = t/(1+t)`, `ϱ = c(1-|λ|²)`. If `|w-λ| < ϱ`, then `|1-λ̄w| ≥ (1-|λ|²) - |w-λ| ≥ (1-c)(1-|λ|²)`, so the pseudohyperbolic distance is `< c/(1-c) = t`: `ball λ ϱ ⊆ D(λ,δ')`. This disc lies in the annulus for `s` near 1 and does not contain `ψ_i z`, as `d(z,λ) > a`; the closed discs of radius `x < ϱ` have both properties too.
 G2 on the circles of radius `x < ϱ` and polar coordinates: `P_i(λ) ≤ (1/πϱ²)∫_{ball λ ϱ}P_i dm`. On the ball `1-|w|² ≤ (1-|λ|²) + 2ϱ = (1+2c)(1-|λ|²)` and `dm = ¼(1-|w|²)²dA_D`, so
 `P_i(λ) ≤ (1+2c)²/(4πc²) · ∫_{ball λ ϱ}P_i dA_D`, a constant `C_δ` that depends only on `δ`.
The discs `D(λ,δ')` are disjoint and lie in the shell of width `a+1` (`P = 0` outside `V`). B3 with `a+1`, `η/C_δ`, and N5. ∎
*Why Euclidean discs:* a Möbius map would need the sub-mean inequality to be invariant. `P_i` is only lower semicontinuous on `∂V` (M05), so it is not one of the continuous subharmonic functions for which M05 proves that; G2 holds across `∂V` for all Euclidean circles in the annulus, and nothing else is needed.

---
# Part C. Local condition ⟹ density on `S` (about 450 lines)

**C1 [P] (mean value).** (Here `P_i` is harmonic, so a Möbius map is allowed.) `P_i` harmonic near `{d_D(λ,·) ≤ R}`: `∫P_i(ζ)kap R ζ λ dA_D(ζ) = a_R P_i(λ)`, `a_R = ∫kap R 0 w dA_D(w) > 0` for `R ≥ 1`.
*Proof.* `λ = 0` by Möbius (`P_i∘φ_λ` is harmonic), polar coordinates, `HarmonicOnNhd.circleAverage_eq`. ∎

**C2 [P] Setting.** `R ≥ 1` and `s` from the local condition, with one `s` for all `i`, `s ≥ s₀`. By A4 choose `s* > s` such that for `|ζ| > s*` and `d_D(ζ,w) ≤ 2R`: `|w| > s` and `d ≤ 2d_D` between the two points. Let `a = 4R+2`. Call `λ` (or `w`) *good* if it is in some `E_i(s*)` and `2R+1 < d(z,·) < r-2R-1`; *bad* otherwise (in `V`).
If `w` is good then `{d_D(w,·) ≤ R} ⊆ ψ_i(V∖{z})`, so C1 applies, and `{d_D(w,·) < R} ⊆ {|ζ| > s}`.
If `w ∈ E_i(s₀)` is bad or outside `V`, and `|ζ| > s`, `d_D(ζ,w) < R`, `P_i(ζ) ≠ 0`, then `ζ` is in the bad set of B3 with parameters `a` and some `s** ∈ (s*,1)`: either `|w| ≤ s*`, and then `|ζ| ≤ s**`; or `d(ζ,w) ≤ 2R` and `d(z,ζ) ≤ 4R+1` or `d(z,ζ) ≥ r-4R-1`.
Put `N = discSum R (pts i s₀ Λ)`, `F = discMass R (push i s₀ μ)`; both are `≤ C_R` on `𝔻` (A5; `A5_upper` of M13 with `push i s₀ μ ≤ C₁'A_D`).

**C3 [P] Upper.** If `LCp R ε s` at every end, then for `η > 0` there is `C` with, for all `z ∈ S`, `r > 0`:
`Σ_{λ∈Λ, d(z,λ)>1/2}P(λ) ≤ (1-ε)∫P dν + ηr + C`.
*Proof.*
`Σ_λP ≤ Σ_{good}P + Σ_{bad}P`, the second by B4. By C1
`Σ_{good}P(λ) = a_R⁻¹Σ_iΣ_{good λ∈E_i}∫P_i kap R ζ λ dA_D(ζ) ≤ a_R⁻¹Σ_i∫_{|ζ|>s}P_i N dA_D ≤ (1-ε)a_R⁻¹Σ_i∫_{|ζ|>s}P_iF dA_D`.
By Fubini (`push i s₀ μ` is σ-finite) the last is `(1-ε)Σ_i∫[a_R⁻¹∫_{|ζ|>s}P_i(ζ)kap R ζ w dA_D(ζ)]dν_i(w)`. For good `w` the bracket is `P_i(w)`: total `≤ ∫P dν`. For the other `w`: `≤ a_R⁻¹C_R Σ_i∫_{bad set of C2}P_i dA_D ≤ ηr + C` by B3 and N5. ∎

**C4 [P] Lower.** If `LCm R ε s` at every end, then `(1+ε)∫P dν ≤ Σ_{λ∈Λ, d(z,λ)>1/2}P(λ) + ηr + C`.
*Proof.* `∫P dν ≤ ∫_{good}P dν + ηr + C` (B3, `μ ≤ C₁A`). `∫_{good}P dν = a_R⁻¹Σ_i∫_{good}∫P_i kap R ζ w dA_D dν_i ≤ a_R⁻¹Σ_i∫_{|ζ|>s}P_iF dA_D ≤ (1+ε)⁻¹a_R⁻¹Σ_i∫_{|ζ|>s}P_iN dA_D = (1+ε)⁻¹Σ_iΣ_λ a_R⁻¹∫_{|ζ|>s}P_i kap R ζ λ dA_D`. Good `λ`: the term is `P(λ)`, and `d(z,λ) > 1/2`. The other `λ`: together `≤ a_R⁻¹C_R∫_{bad}P_i dA_D ≤ ηr + C`. ∎

**C5 [P] Conclusion.** Replace `ε` by `min(ε,1/2)`: `LCp`, `LCm` remain true. By B1, `∫P dν ≥ (c₁/2π)(c₀r - C₀)`. `densityRatio S μ Λ r z` is the quotient of `Σ_{1/2<d<r}P(λ)` and `∫P dν` (`P = 0` off `V`). Choose `η = εc₁c₀/(8π)` in C3 or C4. Then for `r ≥ r₀`, all `z ∈ S`: ratio `≤ 1-ε+ε/2` and `≥ 1+ε-ε/2` respectively. Hence `D⁺ ≤ 1-ε/2 < 1`, `D⁻ ≥ 1+ε/2 > 1` (`AnalysisToolkit.upperDensity_lt_iff`, `lt_lowerDensity_iff`; the definitions agree by `rfl`). ∎
*Order of the choices:* `R, ε, s` given; then `C_R, a_R, a, s*, s**`; then `η`; then `C(η)`; then `r₀`. No circle.

---
# Part D. Density ⟹ local condition (about 250 lines)

**D1 [P] Upper.** `D⁺_S(Λ) < 1` ⟹ `∃ε>0, R₁, ∀R ≥ R₁, ∃s<1, ∀i, LCp R ε s`.
*Proof.* There are `ε ∈ (0,1/4)`, `r₁` with ratio `≤ 1-3ε` for `r ≥ r₁`, `z ∈ S`. Let `R ≥ max(r₁,1)`, `η = 1/(4R)`, `r = (1+η)R`. Take `s` from A4 for `2R` and `η`; `|ζ| > s`, `p = ψ_i⁻¹ζ`. Let `V = D_S(p,r)`, `P = green V p`.
1. `{d_D(ζ,·) < R} ⊆ ψ_i(V)`, so `gR R (d_D(ζ,w)) ≤ P_i(w)` (G6, G1).
2. `N(ζ) ≤ Σ_{d_D>1/2}P_i(λ) ≤ Σ_{d(p,λ)>1/2}P(λ) + C`: the points with `d_D > 1/2 ≥ d` have `d ≥ 1/4`, so `P ≤ C` (G1), and there are at most `P_S(1)` of them.
3. `Σ_{d>1/2}P ≤ (1-3ε)∫P dν`.
4. `V ⊆ ψ_i⁻¹{d_D(ζ,·) < R'}`, `R' = (1+η)²R ≤ R+1`. So `∫P dν ≤ ∫gR R' (d_D(ζ,w))dν_i(w) ≤ F(ζ) + C` by M13 `A5_upper`, `C` independent of `R`.
Total: `N(ζ) ≤ (1-3ε)F(ζ) + C'`, `C'` independent of `R` and `ζ`. By M13 `A5_lower` `F ≥ c₁R - C''` for `s` near 1 (the measure `push i s₀ μ` is `≥ c₁A_D` on `{|w| > s₀} ⊇ D_D(ζ,R)`), so `C' ≤ εF` for `R ≥ R₁`. ∎

**D2 [P] Lower.** The same with `r = R/(1+η)`: `V ⊆ ψ_i⁻¹{d_D(ζ,·) < R}`, so `N(ζ) ≥ Σ_{d_D>1/2}P_i ≥ Σ_{d>1/2}P - C ≥ (1+3ε)∫P dν - C ≥ (1+3ε)∫gR (R/(1+η)²)(d_D)dν_i - C ≥ (1+3ε)F(ζ) - C'`. ∎

---
# Part E. Transfer (about 100 lines)
**E1 [P]** `upperDensity_lt_one_iff`, `one_lt_lowerDensity_iff`: C5 and D1, D2 (in D1 one may take `ε < 1/4`; in C5 `min(ε,1/2)`).
**E2 [P]** `density_iff_disc`: apply E1 to `S` and to `unitDisc ρ` (`ρ < s₀`) with the measure `μᵢ` and the set `pts i s₀ Λ` (separated by A5). No weight `φᵢ` is needed. For `R` fixed and `s` near 1, `D_D(ζ,R) ⊆ {|w| > max(s₀,s₁)}`, where the measures and the points agree; so `LCp R ε s` is the same statement for both. The number of ends is finite: take the smallest `ε` and the largest `R₁`, `s`. ∎
**E3 [P]** `LCp_of_measure_close` (M16): if `|μ - μ'| ≤ θA_D` near the boundary, `μ, μ' ≥ cA_D`, `θ ≤ εc/4`, then `LCp R ε s` for `μ` implies `LCp R (ε/2) s'` for `μ'`. (`F_{μ} ≤ F_{μ'}(1+θ/c)`.) ∎

## Misprints of the paper on p. 885 (for NOTEBOOK)
- "`sup_{w∈D(z,r)}|g_r(z,w) - g(z,w)| → 0` as `z` approaches the boundary" is false for fixed `r`: in the disc the difference is the constant `-log tanh(r/2)` for every `z`. It tends to 0 as `r → ∞`, like `2e^{-r}`. As there are `O(e^r)` points in `D(z,r)`, the total change is `O(1)`, and the conclusion (one may use `g` in (1.1)) is right in the disc. On `S` it is **[E]**, and it is not needed.
- "the condition is only relevant near the boundary" is true, and it is C5; it needs an argument.

## Attacks
- *Holes.* `D_S(z,r)` may have small holes in the core for special `r` (local maxima of `d(z,·)`), and then `∫P_{z,r}` and `∫P_{z,r-1}` are not close. The proof never compares two radii at the same `z` when the disc meets the core. Holes in the core are inside `core(s)`, where the crude G4 is enough.
- *Holes in the ends?* A2 and A3 have only an error `ηr`, so the shell may be thick, `≤ 4ηr`. B2 accepts it.
- *`z` in one end, points in another.* Case 2 of B2 step 2; `b` may be near `r`.
- *Is `C*` in B2 really independent of `η'`?* Yes: `X`, `s₀`, `s₀'` are fixed first. If the cut-off were placed at `s_{η'}` the proof would be circular.
- *B4 uses the sub-mean inequality across `∂V`.* It holds for `P` extended by 0; the boundary of `V` may be irregular.
- *C3 with `Λ` empty in some end:* `LCp` trivial, `LCm` false. Correct.
- *`S = 𝔻`:* one end, `core(s₀)` is a disc. Correct.

## Size and risks
A 450, B 700, C 450, D 250, E 100: **about 1970 lines** (range 1600-2600), without the Needs.
Risks: (1) B1 and B2 rest on G3 for irregular `V` (M05, proved there on paper, not compiled). (2) Bookkeeping `ℝ`/`ℝ≥0∞` in C3, C4: work in `ℝ≥0∞` for sums and integrals, and pass to `ℝ` only in C5.

## Lean statements of the lemmas
All elaborate (`scratch/bpC_M14b.lean`, every proof is `sorry`; `[PreconnectedSpace X]` is among the variables). The section `Needs` is the form used here of the statements of M03, M04, M05, M08. B1 = `mass_lower` and B2 = `shell_estimate` and E1 = the two `…_iff` are in `scratch/bpC_M14.lean`; C5 = the two `…_of_LC…`, E2 = `density_iff_disc`, E3 = `LCp_of_measure_close`. D1 and D2 are the direction `→` of the two `…_iff`.
```lean
noncomputable def P (S : FiniteSurface X) (r : ℝ) (z w : X) : ℝ := green (hypDisc S.carrier z r) z w
noncomputable def dS (S : FiniteSurface X) (p q : X) : ℝ := (hypEDist S.carrier p q).toReal
/-- the part of the disc where the averaging fails -/
def bad (S : FiniteSurface X) (s a r : ℝ) (z : X) : Set X :=
  {w ∈ S.carrier | w ∈ S.core s ∨ dS S z w < a ∨ (r - a ≤ dS S z w ∧ dS S z w < r)}
variable (S : FiniteSurface X) (hS : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))
section Needs
include hS hH
theorem N1 : (∀ p ∈ S.carrier, ∀ q ∈ S.carrier, hypEDist S.carrier p q ≠ ∞) ∧
    ContinuousOn (fun x : X × X ↦ dS S x.1 x.2) (S.carrier ×ˢ S.carrier) ∧
    ∀ p q x, hypEDist S.carrier p x ≤ hypEDist S.carrier p q + hypEDist S.carrier q x := sorry
theorem N2 {p q : X} (hp : p ∈ S.carrier) (hq : q ∈ S.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) S.carrier ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = 0 → t n = 1 →
        ∑ k ∈ Finset.range n, dS S (γ (t k)) (γ (t (k + 1))) ≤ dS S p q + ε := sorry
theorem N3 {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier) (r : ℝ) :
    ∃ L ⊆ S.carrier, IsCompact L ∧ ∀ z ∈ K, hypDisc S.carrier z r ⊆ L := sorry
theorem N4 {η : ℝ} (hη : 0 < η) : ∃ s < (1 : ℝ), ∀ i, ∀ p ∈ S.funnel i s, ∀ q ∈ S.funnel i s,
    (dS S p q ≤ 1 ∨ dd (S.collar i p) (S.collar i q) ≤ 1) →
      dd (S.collar i p) (S.collar i q) ≤ (1 + η) * dS S p q ∧
      dS S p q ≤ (1 + η) * dd (S.collar i p) (S.collar i q) := sorry
theorem N5 {A : Measure X} (hA : IsHypArea S.carrier A) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) :
    ∃ B ≥ (1 : ℝ≥0), ∀ i, B⁻¹ • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ A ∧
      S.push i s₀ A ≤ B • areaDisc.restrict {ζ | s₀ < ‖ζ‖} := sorry
/-- from M08, E3' -/
theorem N5_mu {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) :
    ∃ c C : ℝ≥0, 0 < c ∧ ∀ i, c • areaDisc.restrict {ζ | s₀ < ‖ζ‖} ≤ S.push i s₀ μ ∧
      S.push i s₀ μ ≤ C • areaDisc.restrict {ζ | s₀ < ‖ζ‖} := sorry
theorem N5_ratio {A : Measure X} (hA : IsHypArea S.carrier A) {η : ℝ≥0} (hη : 0 < η) : ∃ s < (1 : ℝ), ∀ i,
    (1 + η)⁻¹ • areaDisc.restrict {ζ | s < ‖ζ‖} ≤ S.push i s A ∧
      S.push i s A ≤ (1 + η) • areaDisc.restrict {ζ | s < ‖ζ‖} := sorry
theorem N6 {A : Measure X} (hA : IsHypArea S.carrier A) {a : ℝ} (ha : 0 < a) : ∃ B ≥ (1 : ℝ≥0),
    ∀ z ∈ S.carrier, (B : ℝ≥0∞)⁻¹ ≤ A (hypDisc S.carrier z a) ∧ A (hypDisc S.carrier z a) ≤ B := sorry
theorem G1 {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V) :
    (∀ w ≠ z, 0 ≤ green V z w) ∧ (∀ w ∉ V, green V z w = 0) ∧
      ∀ V', IsOpen V' → V ⊆ V' → V' ⊆ S.carrier → ∀ w ≠ z, green V z w ≤ green V' z w := sorry
theorem G1_bound {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ w ∈ S.carrier, ε ≤ dS S z w →
    green S.carrier z w ≤ C := sorry
theorem G2 {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V) (i : Fin S.numEnds) :
    InnerProductSpace.HarmonicOnNhd (green V z ∘ (S.collar i).symm)
      ((S.collar i).target ∩ (S.collar i).symm ⁻¹' (V \ {z})) ∧
    ∀ a ρ, 0 < ρ → closedBall a ρ ⊆ {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1} →
      (∀ ζ ∈ closedBall a ρ, (S.collar i).symm ζ ≠ z) →
      green V z ((S.collar i).symm a) ≤ Real.circleAverage (green V z ∘ (S.collar i).symm) a ρ := sorry
theorem G3 {V : Set X} (hV : IsOpen V) (hVS : closure V ⊆ S.carrier) {z : X} (hz : z ∈ V) (i : Fin S.numEnds)
    {E : ℂ → ℝ} (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hc : HasCompactSupport E)
    (hs : tsupport E ⊆ {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1}) :
    ((∀ ζ, 0 ≤ E ζ) → -∫ ζ, green V z ((S.collar i).symm ζ) * Laplacian.laplacian E ζ ≤
      2 * Real.pi * (S.collar i).source.indicator (E ∘ S.collar i) z) ∧
    (tsupport E ⊆ S.collar i '' ((S.collar i).source ∩ V) →
      -∫ ζ, green V z ((S.collar i).symm ζ) * Laplacian.laplacian E ζ =
        2 * Real.pi * (S.collar i).source.indicator (E ∘ S.collar i) z) := sorry
theorem G4 {A : Measure X} (hA : IsHypArea S.carrier A) :
    (∀ K ⊆ S.carrier, IsCompact K → ∃ C : ℝ≥0, ∀ z ∈ S.carrier,
      ∫⁻ w in K, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C) ∧
    ∀ a : ℝ, ∃ C : ℝ≥0, ∀ z ∈ S.carrier,
      ∫⁻ w in hypDisc S.carrier z a, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C := sorry
theorem G5 {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S.carrier) : ∃ κ > (0 : ℝ), ∃ r₁ : ℝ, ∀ r ≥ r₁,
    ∀ z ∈ K, ∀ w ∈ K, z ≠ w → κ ≤ P S r z w := sorry
theorem G6 (i : Fin S.numEnds) {ζ : ℂ} {R : ℝ} (hζ : ζ ∈ 𝔻) (hR : 0 < R)
    (hsub : ∀ w ∈ 𝔻, dd ζ w < R → S.inner i < ‖w‖) {w : ℂ} (hw : w ∈ 𝔻) (hwR : dd ζ w < R) (hne : w ≠ ζ) :
    green ((S.collar i).symm '' {w ∈ 𝔻 | dd ζ w < R}) ((S.collar i).symm ζ) ((S.collar i).symm w) =
      gR R (dd ζ w) := sorry
end Needs

section PartA
include hS hH
theorem A1 (i : Fin S.numEnds) {s : ℝ} (hs : S.inner i < s) (hs' : s < 1) {p x : X} (hp : p ∈ S.funnel i s)
    (hx : x ∈ S.carrier \ S.funnel i s) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ (S.collar i).source, ‖S.collar i u‖ = s ∧ dS S p u + dS S u x ≤ dS S p x + ε := sorry
theorem A2 {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ C : ℝ, ∀ i, ∀ p ∈ S.funnel i s₀, ∀ q ∈ S.funnel i s₀,
      (1 - η) * dd (S.collar i p) (S.collar i q) - C ≤ dS S p q ∧
      dS S p q ≤ (1 + η) * dd (S.collar i p) (S.collar i q) + C := sorry
theorem A3 {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ C : ℝ, ∀ i, ∀ z ∈ S.carrier \ S.funnel i s₀, ∃ b ≥ (0 : ℝ), ∀ x ∈ S.funnel i s₀,
      b + (1 - η) * dd 0 (S.collar i x) - C ≤ dS S z x ∧
      dS S z x ≤ b + (1 + η) * dd 0 (S.collar i x) + C := sorry
theorem A4 {R η : ℝ} (hR : 1 ≤ R) (hη : 0 < η) (hη' : η ≤ 1) : ∃ s < (1 : ℝ), ∀ i, ∀ p ∈ S.funnel i s,
    (∀ w ∈ 𝔻, dd (S.collar i p) w < R / (1 + η) → w ∈ S.collar i '' ((S.collar i).source ∩ hypDisc S.carrier p R)) ∧
    ∀ q ∈ hypDisc S.carrier p R, q ∈ (S.collar i).source ∧ dd (S.collar i p) (S.collar i q) < (1 + η) * R := sorry
theorem A5 {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ) :
    (∀ a : ℝ, ∃ N : ℕ, ∀ z ∈ S.carrier, (Λ ∩ hypDisc S.carrier z a).encard ≤ N) ∧
    ∀ s₀ < (1 : ℝ), (∀ i, S.inner i < s₀) → ∃ δ > (0 : ℝ), ∀ i, ∀ a ∈ S.pts i s₀ Λ, ∀ b ∈ S.pts i s₀ Λ,
      a ≠ b → δ ≤ dd a b := sorry
end PartA

section PartBC
include hS hH
theorem B3 {A : Measure X} (hA : IsHypArea S.carrier A) {s a η : ℝ} (hs : s < 1) (ha : 0 < a) (hη : 0 < η) :
    ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∫⁻ w in bad S s a r z, ENNReal.ofReal (P S r z w) ∂A ≤ ENNReal.ofReal (η * r + C) := sorry
/-- the sub-mean value over a Euclidean disc centred at `ψᵢ l`, for `P` extended by `0` off `V` -/
theorem B4_mean {V : Set X} (hV : IsOpen V) (hVS : V ⊆ S.carrier) {z : X} (hz : z ∈ V) (i : Fin S.numEnds)
    {l : ℂ} (hl : ‖l‖ < 1) {c : ℝ} (hc : 0 < c) (hsub : ball l (c * (1 - ‖l‖ ^ 2)) ⊆ {ζ | S.inner i < ‖ζ‖ ∧ ‖ζ‖ < 1})
    (hne : ∀ ζ ∈ ball l (c * (1 - ‖l‖ ^ 2)), (S.collar i).symm ζ ≠ z) :
    ENNReal.ofReal (green V z ((S.collar i).symm l)) ≤ ENNReal.ofReal ((1 + 2 * c) ^ 2 / (4 * Real.pi * c ^ 2)) *
      ∫⁻ ζ in ball l (c * (1 - ‖l‖ ^ 2)), ENNReal.ofReal (green V z ((S.collar i).symm ζ)) ∂areaDisc := sorry
theorem B4 {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s a η : ℝ} (hs : s < 1)
    (ha : 0 < a) (hη : 0 < η) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∑' l : ↥(Λ ∩ bad S s a r z ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) ≤
        ENNReal.ofReal (η * r + C) := sorry
theorem C3 {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ R ε s η : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (hR : 1 ≤ R) (hε : 0 < ε) (hε' : ε < 1) (hs : s < 1) (hη : 0 < η)
    (h : ∀ i, LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) ≤
        ENNReal.ofReal (1 - ε) * ((∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 * Real.pi)) +
          ENNReal.ofReal (η * r + C) := sorry
theorem C4 {μ : Measure X} (hb : HasBoundedLaplacian S.carrier μ)
    {Λ : Set X} (hΛ : Λ ⊆ S.carrier) (hsep : IsUniformlySeparated S.carrier Λ) {s₀ R ε s η : ℝ}
    (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (hR : 1 ≤ R) (hε : 0 < ε) (hs : s < 1) (hη : 0 < η)
    (h : ∀ i, LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) : ∃ C : ℝ, ∀ z ∈ S.carrier, ∀ r > 0,
      ENNReal.ofReal (1 + ε) * ((∫⁻ w, ENNReal.ofReal (P S r z w) ∂μ) / ENNReal.ofReal (2 * Real.pi)) ≤
        ∑' l : ↥(Λ ∩ {w | 1 / 2 < dS S z w}), ENNReal.ofReal (P S r z l) + ENNReal.ofReal (η * r + C) := sorry
theorem upperDensity_lt_one_of_LCp {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1)
    (h : ∃ ε > 0, ∃ R ≥ 1, ∃ s < 1, ∀ i, LCp R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    upperDensity S.carrier μ Λ < 1 := sorry
theorem one_lt_lowerDensity_of_LCm {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1)
    (h : ∃ ε > 0, ∃ R ≥ 1, ∃ s < 1, ∀ i, LCm R ε s (S.pts i s₀ Λ) (S.push i s₀ μ)) :
    1 < lowerDensity S.carrier μ Λ := sorry
theorem density_iff_disc {μ : Measure X}
    (hb : HasBoundedLaplacian S.carrier μ) {Λ : Set X} (hΛ : Λ ⊆ S.carrier)
    (hsep : IsUniformlySeparated S.carrier Λ) {s₀ s₁ : ℝ} (h₀ : ∀ i, S.inner i < s₀) (h₁ : s₀ < 1) (hs₁ : s₁ < 1)
    (μ' : Fin S.numEnds → Measure ℂ)
    (hb' : ∀ i, HasBoundedLaplacian 𝔻 (μ' i))
    (he : ∀ i, (μ' i).restrict {ζ | s₁ < ‖ζ‖} = (S.push i s₀ μ).restrict {ζ | s₁ < ‖ζ‖}) :
    (upperDensity S.carrier μ Λ < 1 ↔ ∀ i, upperDensity 𝔻 (μ' i) (S.pts i s₀ Λ) < 1) ∧
    (1 < lowerDensity S.carrier μ Λ ↔ ∀ i, 1 < lowerDensity 𝔻 (μ' i) (S.pts i s₀ Λ)) := sorry
end PartBC
theorem C1 {R : ℝ} (hR : 1 ≤ R) {l : ℂ} (hl : l ∈ 𝔻) {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ w ∈ 𝔻, dd w l ≤ R → w ∈ U) (hu : InnerProductSpace.HarmonicOnNhd u U) :
    ∫ w, u w * kap R w l ∂areaDisc = (∫ w, kap R 0 w ∂areaDisc) * u l := sorry
/-- E3: `LCp` is stable under a small change of the measure. -/
theorem LCp_of_measure_close {R ε s : ℝ} (hR : 3 ≤ R) (hε : 0 < ε) (hε' : ε < 1) (hs : s < 1) {c θ : ℝ≥0} (hc : 0 < c)
    (hθ : (θ : ℝ) ≤ ε * c / 4) {μ μ' : Measure ℂ} {s₁ : ℝ} (hs₁ : s₁ < 1)
    (h₁ : c • areaDisc.restrict {ζ | s₁ < ‖ζ‖} ≤ μ') (h₂ : μ.restrict {ζ | s₁ < ‖ζ‖} ≤ μ' + θ • areaDisc)
    {Λ : Set ℂ} (h : LCp R ε s Λ μ) : ∃ s' < (1 : ℝ), LCp R (ε / 2) s' Λ μ' := sorry
```
