# M12 WeakLimits: Lemma 10 (corrected), Theorem 13, Lemma 14, Theorem 9

Agent B, 2026-12-22. Nothing is proved in Lean. [S] = the statement elaborates in `scratch/bpB_Skeleton.lean`.

## Verdict
- **Lemma 10 is false as printed** (counterexample in A below, complete). True: "`Λ` is a uniqueness set for `A_φ(S)` iff **at least one** `Λ_i` is one for `A_{φ_i}(D_i)`", for `Λ` locally finite in `S`.
- The proof of Lemma 10 has a second gap: the quotient on the annulus can have a nonzero winding number, so the Cousin II problem has no logarithm. Repaired with a factor `ζ^{-k}` (M09, G1).
- **Theorem 9 is true.** "Follows immediately from Theorem 13 and Lemmas 10 and 14" fails: from "`Λ` sampling for `S`" the corrected Lemma 10 gives uniqueness in *one* disc only. The missing fact is Lemma B below: *if `Λ` is sampling, `Λ ∩ A_i` is a uniqueness set for every single funnel*.
  With Lemma B, Theorem 9 follows from Theorem 13 and Lemma 14, and Lemma 10 is not needed at all.
- Theorem 13 and Lemma 14 are true as printed, with slips of sign and notation.
- **Decision for M15.** Theorem 9 is proved *through weak limits*, as in the paper: Lemma B + Theorem 13 + Lemma 14 (sections B-F). The fallback V1-V2 of M15 is not needed; keep it only in case the Lean work on section C (zooms) turns out too long. It would cost about 700 lines (500, and 200 for G7 in M05) in place of
  the 1585 of B-F here, but it would lose Theorem 13 and Lemma 14, which are results of the paper.
- Only `p = ∞` here: the paper has no sampling theorem in `L^p` (Theorems 16 and 17 are interpolation and `∂̄`), so this module uses the sup norm forms (`theorem6`, `HasDbarSup.exists_holomorphic`) and is not touched by the parameter `N` of M10.

## Imports
M08-M11; `TauCeti` files `HolomorphicFunctions/Montel/Basic`, `Topology/ContinuousMap/Ascoli`, `MeasureTheory/Measure/Prokhorov`, `Annulus/ThreeCircles` (B1, Step 3), `Geometry/Manifold/ContMDiff/Analytic`; `AnalysisToolkit/Weights/GlobalPotentialDisc`. All are compiled in the shared store (`Annulus/ThreeCircles` since the last store build).

## Definitions [S]
```lean
def IsUniquenessSet (V : Set X) (φ : X → ℝ) (Λ : Set X) : Prop := ∀ f, MemA V φ f → (∀ l ∈ Λ, f l = 0) → ∀ x ∈ V, f x = 0
structure IsZoom (V : Set X) (z : ℕ → X) (r : ℕ → ℝ) (e : ℕ → OpenPartialHomeomorph X ℂ) : Prop where
  mem_Ioc : ∀ n, r n ∈ Ioc (0 : ℝ) 1
  tendsto_radius : Tendsto r atTop (𝓝 1)
  mem_maximalAtlas : ∀ n, e n ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X
  source_subset : ∀ n, (e n).source ⊆ V
  target_eq : ∀ n, (e n).target = ball 0 (r n)
  mem_source : ∀ n, z n ∈ (e n).source
  apply_eq : ∀ n, e n (z n) = 0
  hypDisc_subset : ∀ R : ℝ, ∀ᶠ n in atTop, hypDisc V (z n) R ⊆ (e n).source
def Escapes (V : Set X) (z : ℕ → X) : Prop := (∀ n, z n ∈ V) ∧ ∀ K ⊆ V, IsCompact K → ∀ᶠ n in atTop, z n ∉ K
def VagueDisc (ν : ℕ → Measure ℂ) (ν' : Measure ℂ) : Prop := ∀ χ : ℂ → ℝ, Continuous χ → HasCompactSupport χ →
  tsupport χ ⊆ ball 0 1 → Tendsto (fun n ↦ ∫ ζ, χ ζ ∂ν n) atTop (𝓝 (∫ ζ, χ ζ ∂ν'))
/-- Definitions 11, 12: `(𝔻, φ', Λ') ∈ W(V, φ, Λ)`; only `μ = Δφ` enters. -/
def IsWeakLimit (V : Set X) (μ : Measure X) (Λ : Set X) (φ' : ℂ → ℝ) (Λ' : Set ℂ) : Prop :=
  Λ' ⊆ ball 0 1 ∧ (∀ s < (1 : ℝ), (Λ' ∩ closedBall 0 s).Finite) ∧
  ∃ (z : ℕ → X) (r : ℕ → ℝ) (e : ℕ → OpenPartialHomeomorph X ℂ) (μ' : Measure ℂ),
    Escapes V z ∧ IsZoom V z r e ∧ IsSubharmonicWeight (ball 0 1) φ' μ' ∧
    VagueDisc (fun n ↦ (μ.restrict (e n).source).map (e n)) μ' ∧
    VagueDisc (fun n ↦ Measure.count.restrict (e n '' (Λ ∩ (e n).source))) (Measure.count.restrict Λ')
```
*Fidelity.* The paper takes `D_n = {z : d(z,z_n) < d(z_n,p)/2}` and says that it is a hyperbolic disc in the funnel. It is not exactly a disc of `𝔻`; what one uses is a holomorphic coordinate on a neighbourhood of `z_n` containing discs of radius `→ ∞`. `IsZoom` says just that. The coordinate is unique up to a rotation and
errors `→ 0`: if `e_n, e_n'` are two zooms at `z_n`, `e_n' ∘ e_n.symm` is injective from `ball 0 r_n` (less a thin annulus) into `𝔻` fixing 0, and so is its inverse; by Schwarz every limit is a rotation. So `W` is the paper's `W` up to rotations of `𝔻`. "`d(z_n,p) → ∞`" is `Escapes` (closed `S`-balls are compact). `Λ'` finite in
compact parts is the "discrete sequence" of Def. 11.

---
## A. Lemma 10

**A1. Counterexample to the printed statement.** `R > 0`, `S = {e^{-R} < |z| < e^R}`, two ends, `φ(z) = -log cos(π log|z|/(2R)) ≥ 0`. With `u = log|z|`: `Δφ = |z|^{-2}(π/2R)² cos^{-2}(πu/2R) = κ²`, κ the density of the metric of curvature -1 of `S`; so the invariant Laplacian of φ is 1. At the outer end use `ζ = z/e^R`;
there `φ = log(1/(1-|ζ|)) + O(1)`.
Let `Λ = ∪_{k ≥ k₀} Λ^{(k)}`, `Λ^{(k)}` = `q 2^k` equidistributed points on `|ζ| = ρ_k = 1 - 2^{-k}`, `q ≥ 2` an integer, `k₀` large. `Λ` is uniformly separated (the hyperbolic distance of neighbours on a circle is `≍ 1/q`, that of consecutive circles `≍ log 2`).
*`Λ` is a uniqueness set for `A_φ(S)`.* Let `f ∈ A_φ(S)`, `f ≠ 0`, `f = 0` on `Λ`. Fix `a < 1` with `a` larger than `ρ_{k₀-1}` and less than `ρ_{k₀}`, inside the collar, without zeros of `f` on `|ζ| = a`. Let `m(r) = (2π)^{-1}∫ log|f(re^{iθ})|dθ`. By Jensen on the annulus, `m(r) = m(a) + c log(r/a) + Σ_{a<|λ|<r} log(r/|λ|)`, sum over the
zeros of `f`, `c` a constant (flux through `|ζ| = a`). For `r = ρ_m`, `log(ρ_m/ρ_k) = ∫_{2^{-m}}^{2^{-k}} dt/(1-t) ≥ 2^{-k} - 2^{-m}`, so the sum is `≥ Σ_{k₀≤k<m} q2^k(2^{-k} - 2^{-m}) ≥ q(m - k₀) - q`. But `|f| ≤ Ce^{φ}` gives `m(ρ_m) ≤ m log 2 + C'`. As `q ≥ 2 > log 2`, contradiction for `m → ∞`.
*`Λ_2 = ∅` is not a uniqueness set for `A_{φ_2}(D_2)`:* `φ_2` is bounded below (near the circle since `φ ≥ 0`, elsewhere by continuity), so `1 ∈ A_{φ_2}(D_2)`. So `Λ` is a uniqueness set and not all `Λ_i` are. ∎
(Without separation it is simpler: a sequence that accumulates at an interior point of one funnel.) No contradiction with Theorem 9: `Λ` is not sampling.

**A2 [S] (Lemma 10, corrected).**
```lean
theorem lemma10 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier) (hf : ∀ K ⊆ S.carrier, IsCompact K → (Λ ∩ K).Finite)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ) (μ' : Fin S.numEnds → Measure ℂ)
    (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsUniquenessSet S.carrier φ Λ ↔ ∃ i, IsUniquenessSet (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i)))
```
*Proof, by negation as in the paper.* Write `Λ_i = ψ_i(Λ ∩ funnel i t_i)`.
**(from `S` to `D_i`)** Let `0 ≠ f ∈ A_φ(S)`, `f = 0` on `Λ`; fix `i`. We construct `0 ≠ h ∈ A_{φ'_i}(D)` with `h = 0` on `Λ_i`. `F = f ∘ ψ_i.symm` is holomorphic on `{inner_i < |ζ| < 1}` and not identically 0 (identity theorem on `S`, connected: `TauCeti.eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt`, which asks `IsManifold 𝓘(ℂ) ω X`: from the instance with 1 by `IsManifold.of_ne_zero`, `TauCeti/Geometry/Manifold/Complex/Analytic`).
G2 of M09: `F` zero-free on `{α < |ζ| < β}`, `t_i < α < β < 1`. G1: `F = ζ^k e^L` there. Let `α < α' < β' < β`, `θ` smooth radial, 0 for `|ζ| ≤ α'`, 1 for `|ζ| ≥ β'`. `G = 1` for `|ζ| ≤ α'`, `= e^{θL}` on the annulus, `= ζ^{-k}F` for `|ζ| ≥ β'`: smooth on `D`, `dbar G = G·L dbar θ`. `u = cauchyTransform(L dbar θ)`, bounded, smooth.
`h₁ = G e^{-u}` is holomorphic on `D`, `|h₁| ≤ C|F| ≤ C'e^{φ'_i}` for `|ζ| ≥ β'`, bounded for `|ζ| ≤ β'`: `h₁ ∈ A_{φ'_i}(D)`; `h₁ ≠ 0` as `|h₁| ≥ C^{-1}` for `|ζ| ≤ α'`. `h₁ = 0` at the points of `Λ_i` with `|ζ| ≥ β'`. The other points of `Λ_i` are in the compact `t_i ≤ |ζ| ≤ β'`: finitely many (`hf`); multiply `h₁` by
`∏ discInvolution λ`. This is G3 for the finite surface `unitDisc`, so in Lean: `exists_glue` for `P = unitDisc (inner_i)` and `g = F`. Then (a), (b) of G3 give the bounds.
**(from the `D_i` to `S`)** Let `0 ≠ f_i ∈ A_{φ'_i}(D)`, `f_i = 0` on `Λ_i`, for *every* `i`. G2: `f_i` zero-free on `{α_i < |ζ| < β_i}`, `α_i > t_i`. G3 (`exists_glue`) with `g_i = f_i` gives `F` on `S`: `|F| ≤ C|f_i∘ψ_i| ≤ C'e^φ` for `|ψ_i| ≥ α_i'`, bounded on the core; so `F ∈ A_φ(S)`, not 0 on the core. `F = 0` at the points of `Λ` with
`|ψ_i| ≥ α_i'` for some `i` (G3(a)). The others lie in a compact part of `S` (N5): finitely many, `λ_1..λ_m`. `F·∏ h_{λ_j}` with `HasBlaschke`: in `A_φ(S)`, zero on `Λ`, and not identically 0 (product of nonzero holomorphic functions on a connected surface). ∎ 190 lines.
*Remark.* The paper divides out the zeros of `f` in `1 < |z| ≤ e^{R_i/2}`; a zero-free thin annulus is enough. "The reciprocal implication follows with the same argument" is where "all" enters: the argument needs functions `f_i` for **all** `i`, so its negation is "at least one".

---
## B. The repair

**B1 [S].** *A sampling set is a uniqueness set for every funnel.*
```lean
theorem eq_zero_of_isSampling (h : IsGoodPair S φ μ) (hΛ : IsSampling S.carrier φ Λ) (i : Fin S.numEnds) {t : ℝ}
    (ht : t ∈ Ioo (S.inner i) 1) {f : X → ℂ} (hf : MemA (S.funnel i t) φ f) (h0 : ∀ l ∈ Λ ∩ S.funnel i t, f l = 0) :
    ∀ x ∈ S.funnel i t, f x = 0
```
*Proof.* `ζ = ψ_i x`, `τ = 2 artanh|ζ|`, `τ₀ = 2 artanh t`; `e^{-τ} = (1-|ζ|)/(1+|ζ|)`, so `¼(1-|ζ|²) ≤ e^{-τ} ≤ 1-|ζ|²`. `C_s ≥ 1`: constant of sampling; `C₆`: Theorem 6; `k`: N1 for `t`; `ℓ`: D3 (M10). `T = max(1, (C_s+1)C₆ℓk)`, `α = (log 2)/T`. **`α` does not depend on `f`.**
*Step 1 (gain of decay).* For every `f` as in the statement there is `C` with `|f| ≤ C e^{φ}e^{-ατ}` on the funnel. Let `N(s) = sup{|f|e^{-φ} : τ ≥ s}`, `s > τ₀` (finite, nonincreasing). `χ` = cut-off of D3 for `s, T`; `p = χf`, extended by 0, is smooth on `S`, `length ∂̄p ≤ (ℓk/2T)N(s)e^φ`. D2: `g` holomorphic on `S`,
`|g - p| ≤ εe^φ` on `S`, `ε = C₆ℓkN(s)/(2T)`. Replace `g` by `S.carrier.indicator g`: it is still in `A_φ(S)`, and `supNorm Λ φ g` sees only `Λ ∩ S` (`Λ ⊆ S` is not assumed in B1; rv4 F7). On `Λ ∩ S`, `p = 0` (either `χ = 0` or `f = 0`), so `|g| ≤ εe^φ` there, and `Λ` is sampling: `|g| ≤ C_sεe^φ` on `S`. Where `τ ≥ s+T`, `p = f`: `|f| ≤ (C_s+1)εe^φ ≤ ½N(s)e^φ`. So `N(s+T) ≤ ½N(s)`, `N(s+jT) ≤ 2^{-j}N(s)`. For `τ ∈ [s+jT, s+(j+1)T)`: `2^{-j} ≤ 2^{1+s/T}e^{-ατ}`.
For `τ < s` use boundedness. ∎(1)
*Step 2 (all orders).* For every `m ≥ 1`: `|f| ≤ C_m e^φ e^{-mατ}`. Induction; `m = 1` is Step 1. Given `m`: the weight `ψ(z) = mα log(1/(1-|z|²))` on `D` has `Δψ = 4mα/(1-|z|²)²`, so measure `4mα•hyperbolicArea` (`isSubharmonicWeight_of_contDiffOn`). M07-D1: `h_1..h_n` holomorphic, `|h_j| ≤ C(1-|z|²)^{-mα}`, and `max_j|h_j| ≥ C^{-1}(1-|z|²)^{-mα}`
everywhere. `f_j = f·(h_j∘ψ_i)` satisfies `|f_j| ≤ C_mC e^φ` (as `e^{-τ} ≤ 1-|ζ|²`), and vanishes on `Λ ∩ funnel`. Step 1 for `f_j`: `|f_j| ≤ C'e^φe^{-ατ}`. At each point choose `j` with `|h_j|` large: `|f| ≤ C''(1-|ζ|²)^{mα}e^φe^{-ατ} ≤ C_{m+1}e^φe^{-(m+1)ατ}` (as `1-|ζ|² ≤ 4e^{-τ}`). ∎(2)
*Step 3 (end).* `(φ', μ')` associated to `(φ, i)`, `μ' ≤ b•A`, `A = hyperbolicArea`. Put `γ = (b+1)/4`, `ψ = γ log(1/(1-|z|²)) - φ'`. It is a weight with measure `σ`, `σ + μ' = 4γ•A` (B2), and `A ≤ σ ≤ 4γ•A`. M07-D1: `k_1..k_n`, `|k_j| ≤ Ce^{ψ}`, `max_j|k_j| ≥ C^{-1}e^ψ > 0`. `F_j = (f∘ψ_i.symm)·k_j` is holomorphic on `{t < |ζ| < 1}`, and by Step 2
with `mα > γ`: `|F_j| ≤ C e^{φ-φ'}(1-|ζ|²)^{mα-γ} → 0` as `|ζ| → 1`. So `F_j`, extended by 0 to `|ζ| = 1`, is `DiffContOnCl` on `{t' < |ζ| < 1}`, `t < t'`, and 0 on the unit circle: `TauCeti.Complex.eqOn_zero_closure_of_iSup_norm_sphere_eq_zero` (`r = r₃ = 1`) gives `F_j = 0`. At each point some `k_j ≠ 0`; so `f = 0`. ∎ 210 lines.

**B2.** `(ψ,ν)`, `(φ',μ')` weights on `D`, `μ' + σ = ν` ⟹ `(ψ - φ', σ)` weight. Here `σ = A.withDensity (4γ - g)`, `μ' = A.withDensity g`, `g ≤ b` (`Measure.rnDeriv`, `Measure.withDensity_rnDeriv_eq`; `A` and `μ'` σ-finite, `μ' ≪ A`). 40 lines.

*Comment.* This is the only new idea of the module. It replaces nothing of the paper: it is the missing uniqueness statement. The heuristic reason: a sampling set stays sampling after small changes, so it cannot be only just a uniqueness set. Steps 2, 3 are needed since a holomorphic function on an annulus can decay as `(1-|ζ|)^{α}e^{φ}` without vanishing.

---
## C. Tools for weak limits

**C1 (potentials).** Let `ν ≤ b•A` on `D`. (a) `(discPotential ν, ν)` is a weight on `D`. (b) For `s < 1`: `|discPotential ν| ≤ M(s,b)` on `closedBall 0 s`. (c) If `ν_n ≤ b•A`, `VagueDisc ν_n ν`, **`ν Dᶜ = 0` and `ν K < ∞` for every compact `K ⊆ D`**, then `ν ≤ b•A` and `discPotential ν_n → discPotential ν` uniformly on `closedBall 0 s`.
*Proof.* Let `K` = `discPotentialKernel`, `|z| ≤ s`. `abs_discPotentialKernel_le` and `|1 - conj ζ z| ≥ 1-s`, `ρ(ζ,z) ≥ |ζ-z|/2` give `|K(z,ζ)|(1-|ζ|²)^{-2} ≤ c_s(1 + log(2/|ζ-z|))`, `c_s = (4/π)(1-s)^{-2}`. So
(i) `∫_{|ζ-z|<δ}|K|dν ≤ bc_sπδ²(3/2 + log(2/δ))`; (ii) `∫_{s'<|ζ|<1}|K|dν ≤ bc_sπ(1-s'²)(1 + log(4/(1-s)))` for `s' ≥ (1+s)/2`; (iii) `∫_D|K|dν ≤ M(s,b)`: this is (b).
Let `K_{δ,s'} = K(z,ζ)·(1-cut(|ζ-z|/δ))·cut'(|ζ|)`, cut-offs that remove `|ζ-z| < δ/2` and `|ζ| > s''`: continuous on `closedBall 0 s × ℂ`, support in `ζ` in a fixed compact of `D`. So `z ↦ ∫K_{δ,s'}(z,ζ)dν` is continuous, and equicontinuous for all `ν ≤ b•A`. By (i), (ii) `discPotential ν` is a uniform limit of these on `closedBall 0 s`:
continuous. The equation is `integral_discPotential_mul_laplacian` (`∫(1-|ζ|²)²dν ≤ bπ < ∞`). (a) done.
(c) `ν(U) ≤ liminf ν_n(U) ≤ bA(U)` for `U` open (test functions `χ ↑ 1_U`; both measures are regular), so `ν ≤ b•A`. For fixed `z`, `∫K_{δ,s'}(z,·)dν_n → ∫K_{δ,s'}(z,·)dν`; uniform in `z` by equicontinuity and a finite net; the errors (i), (ii) are uniform in `n`. ∎ 230 lines.
The two hypotheses on `ν` cannot be dropped (rv4 F3): `VagueDisc` does not see mass outside `D`, and `∫χdν = 0` if `χ` is not integrable. Examples with `ν_n = 0`: `ν = δ_2`, or `ν = ∞•volume.restrict D`. In D2 they are fields of `IsSubharmonicWeight`; in D1 they come from the compactness theorem on the subtype `D` (the limit is locally finite; push it forward to `ℂ`).
The same argument with `≥`: if `a•A ≤ ν_n` on `ball 0 r_n`, `r_n → 1`, then `a•A ≤ ν` (`IsCompact.measure_le_of_tendsto_integral`-type inequality on compacts). 20 lines.

**C2 (limits of point sets).** Let `P_n ⊂ D` be such that for each `s < 1` there are `δ_s > 0`, `n_s` with: for `n ≥ n_s` two different points of `P_n ∩ closedBall 0 s` are at distance `≥ δ_s`. For (a) let also **each `P_n` be finite in compacts of `D`**.
(a) There are a subsequence and `P ⊂ D`, finite in compacts, with `VagueDisc (count.restrict P_n) (count.restrict P)`. (b) Let `P ⊂ D` be **finite in compacts of `D`**. If `VagueDisc (count.restrict P_n) (count.restrict P)` and `λ ∈ P`, there are `λ_n ∈ P_n` for large `n`, `λ_n → λ`. (c) If moreover `λ_{n_j} ∈ P_{n_j}`, `λ_{n_j} → λ ∈ D`, `n_j → ∞`, then `λ ∈ P`.
*Proof.* (a) The masses on a compact `K` are finite for each `n` and uniformly bounded for `n ≥ n_s`, so their supremum is finite: `TauCeti.exists_subseq_tendsto_integral_of_iSup_measure_ne_top` gives a subsequence and a limit `σ`. (That lemma lives on a locally compact space: apply it on the subtype `D`, or to the restrictions to `closedBall 0 (1-1/j)` and a diagonal.) Let `w ∈ D`, `δ` less than half the separation near `w`. In
`closedBall w δ` there is at most one point `λ_n` of `P_n`, `n` large. Pass to a further subsequence (depending on `w`): either there is none, and `σ = 0` on `ball w δ`; or `λ_n → λ ∈ closedBall w δ` and `∫χdσ = χ(λ)` for `χ` supported in `ball w δ`: `σ = δ_λ` or `0` there. So `σ` is locally 0 or a Dirac mass, `σ = count.restrict {w : σ{w} = 1}`.
(b) `χ` a bump at `λ` with small support containing no other point of `P`: `∫χ → 1`. (c) If `λ ∉ P`, a bump at `λ` with support disjoint from `P` has `∫χd(count.restrict P) = 0` but `≥ χ(λ_{n_j}) → 1`. ∎ 130 lines.
(If `P` is not finite in compacts, (b) is false: `P_n = ∅`, `P = D`; no `χ ≠ 0` is integrable for `count.restrict D`. In all uses `P = Λ'` of `IsWeakLimit`, whose definition contains the finiteness, or `P` comes from (a).)

**C3 (zooms).** Let `S` be a good surface.
(a) *Existence.* `z_n` escapes, `z_n ∈ funnel i t` for all `n` ⟹ there is a zoom at `z_n` with sources in `funnel i t`. *Proof.* `ζ_n = ψ_i z_n`, `|ζ_n| → 1`. `r_n = (|ζ_n|-t)/(1-t|ζ_n|) → 1`: the pseudo-hyperbolic disc of centre `ζ_n` and radius `r_n` does not meet `closedBall 0 t`. `e_n = B_n ∘ ψ_i` restricted, `B_n(ζ) = (ζ-ζ_n)/(1-conj ζ_n ζ)`; in the
maximal atlas (composition with a biholomorphic map: `TauCeti … transOpenPartialHomeomorph_mem_maximalAtlas` or `OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn`). By N4', `hypDisc S z_n R ⊆ {x ∈ funnel i t : β(ζ_n,ψ_i x) < R'}` for large `n`, and `tanh R' < r_n` eventually.
(b) *Every escaping sequence* has a subsequence in one funnel (N5, pigeonhole).
(c) *Compact control.* For a zoom with `z_n ∈ funnel i t` for all `n`, and `R > 0`, there is `s < 1` with `hypDisc S z_n R ⊆ e_n.symm '' ball 0 s` for large `n`. *Proof.* Let `ε > 0` with `(1+ε)²R < R+1`, `σ = tanh((R+1)/(2(1+ε)))`. For large `n`, `hypDisc_collar` (M04, radii up to `R+1`) gives
`{2β(ζ_n,·) < (R+1)/(1+ε)} ⊆ ψ_i(hypDisc S z_n (R+1)) ⊆ ψ_i(e_n.source)` and `ψ_i(hypDisc S z_n R) ⊆ {2β(ζ_n,·) < (1+ε)R}`. Let `m` be the Möbius map of `D` with `m(0) = ζ_n`. `H(w) = e_n(ψ_i.symm(m(σw)))` maps `D` into `D`, `H(0) = 0`, so `|H(w)| ≤ |w|` (Schwarz). A point `x ∈ hypDisc S z_n R` is `ψ_i.symm(m(σw))` with
`|w| ≤ s' := tanh((1+ε)R/2)/σ < 1`; so `|e_n x| ≤ s'`, and `s = (1+s')/2` will do for the open ball. Conversely `e_n.symm '' ball 0 s ⊆ hypDisc S z_n (R_s)` with
`R_s = 2 artanh((1+s)/2)`, once `s/r_n < (1+s)/2` (N7: `e_n.symm` contracts).
(d) *Shrinking.* If `0 < r_n' ≤ r_n`, `r_n' → 1`, the restrictions of `e_n` to `e_n⁻¹(ball 0 r_n')` form a zoom (by (c)); `VagueDisc` limits do not change (the support of a test function is in `ball 0 r_n'` eventually). A subsequence of a zoom is a zoom.
(e) *Densities.* In the chart `e_n`, `κ_n(w) = hypDensity S e_n (e_n.symm w)`: `κ_n(w) ≤ 2r_n/(r_n²-|w|²)`; and for `s < 1`, for large `n`, `κ_n(w) ≥ ½·2/(1-|w|²)` on `|w| ≤ s`. *Proof.* First: the disc `v ↦ e_n.symm(…)` of `U`, N7. Second: for `x = e_n.symm w`, `hypDisc S x 2 ⊆ hypDisc S z_n (R_s+2) ⊆ U`, so N9' gives
`κ_S ≥ tanh(1) κ_U`, `tanh 1 > ½`, and `κ_U` in the chart is the density of `ball 0 r_n`, `≥ 2/(1-|w|²)`.
(f) *Measures.* With `r_n' = 2r_n - 1` (large `n`) and `ν_n = ((μ.restrict U).map e_n).restrict (ball 0 r_n')`: `ν_n ≤ b•A` with `b = 64C`. *Proof.* `|w| < r_n'` ⟹ `1-|w| ≤ 2(r_n-|w|)` ⟹ `1-|w|² ≤ (4/r_n)(r_n²-|w|²)` ⟹ `κ_n ≤ 8/(1-|w|²)`; E3' of M08 for the chart `e_n`. And `ν_n ≥ c•A` on `ball 0 s` for large `n`, by (e).
(g) *Points.* If `r_n` is replaced by a smaller radius (d), or for the zooms of (a), `e_n.source` has compact closure in `S`; so `P_n` is finite (M11, I5). `Λ` uniformly separated ⟹ `P_n = e_n(Λ ∩ U)` satisfies the hypothesis of C2. *Proof.* `d_S ≥ ε` and N7 (`e_n.symm` contracts): `2β_{ball 0 r_n}(w,w') ≥ ε`, so `|w-w'| ≥ δ_s` for `|w|,|w'| ≤ s`. ∎ 220 lines in all.

---
## D. Theorem 13 [S]
```lean
theorem theorem13 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ) :
    IsSampling S.carrier φ Λ ↔ IsUniquenessSet S.carrier φ Λ ∧
      ∀ φ' Λ', IsWeakLimit S.carrier μ Λ φ' Λ' → IsUniquenessSet (ball 0 1) φ' Λ'
```
**D1 (←).** Suppose `Λ` is not sampling. For `n ≥ 1` there is `f_n ∈ A_φ(S)` with `‖f_n‖_S > n‖f_n‖_Λ`; normalize: `‖f_n‖_S = 1`, `|f_n| ≤ (1/n)e^φ` on `Λ`; `z_n ∈ S` with `|f_n(z_n)| ≥ ½e^{φ(z_n)}`.
*Case 1: `z_n` does not escape.* Some compact `K ⊆ S` contains `z_n` for infinitely many `n`. The `f_n` are locally bounded on `S`, so equicontinuous on `S` (chart by chart, `TauCeti.IsLocallyBoundedOn.equicontinuousOn`, which is for normed spaces); `exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn` asks `[LocallyCompactSpace] [SecondCountableTopology]` for the whole space, which `X` may not have, so apply it **on the subtype `S`**: `closure S` is compact, hence
covered by finitely many chart sources, each homeomorphic to an open set of `ℂ` (`TopologicalSpace.secondCountableTopology_of_countable_cover`), and `ChartedSpace.locallyCompactSpace` (30 lines). It gives a subsequence with
`f_n → f` locally uniformly and `z_n → z* ∈ K`. `f` is holomorphic, `|f| ≤ e^φ`, `f = 0` on `Λ`, `|f(z*)| ≥ ½e^{φ(z*)}`: against (i).
*Case 2: `z_n` escapes.* C3(a),(b): after a subsequence, a zoom `e_n`, radii `r_n`; let `r_n' = 2r_n - 1 > 0`. `ν_n` from C3(f). A subsequence of `ν_n` converges vaguely to `ν*` (same compactness as C2), `ν* ≤ b•A`. `P_n → Λ*` for a further subsequence, C3(g), C2(a). `φ* = discPotential ν*`: by C1, C3(d), `IsWeakLimit S μ Λ φ* Λ*`.
`u_n = discPotential ν_n`. `φ∘e_n.symm - u_n` is harmonic on `ball 0 r_n'` (`IsSubharmonicWeight.harmonicOnNhd_sub`, both have Laplacian `ν_n` there), so `= Re g_n`, `g_n` holomorphic (`InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`).
`h_n = (f_n∘e_n.symm)·e^{-g_n}` on `ball 0 r_n'`: `|h_n| ≤ e^{φ_n - Re g_n} = e^{u_n}`, `|h_n(0)| ≥ ½e^{u_n(0)}`, `|h_n| ≤ (1/n)e^{u_n}` on `P_n`. (The paper has `h_n = f_ne^{g_n}` and in the last bound `e^{-φ_n+Re g_n}`: with its convention it must be `e^{-φ_n-Re g_n}`; the normalization `h_n(0) = 1` is not needed.)
`h̃_n(w) = h_n(r_n'w)` is holomorphic on `D` and locally bounded (C1(b)): `TauCeti.montel` gives `h̃_n → h` locally uniformly (subsequence). As `r_n' → 1`, `h_n(w_n) → h(w)` whenever `w_n → w ∈ D`. By C1(c): `|h| ≤ e^{φ*}`, `|h(0)| ≥ ½e^{φ*(0)} > 0`. For `λ ∈ Λ*` take `λ_n ∈ P_n`, `λ_n → λ` (C2(b)): `|h(λ)| = lim|h_n(λ_n)| ≤ lim(1/n)e^{u_n(λ_n)} = 0`.
So `h ∈ A_{φ*}(D)`, `h = 0` on `Λ*`, `h ≠ 0`: against (ii). ∎ 260 lines.

**D2 (→).** `‖f‖_S ≤ C_s‖f‖_Λ`. (i) is clear. (ii) Let `(φ*, Λ*)` be a weak limit, with `z, r, e, ν*`; `f ∈ A_{φ*}(D)`, `f = 0` on `Λ*`, and suppose `f(w₀) ≠ 0`. (The paper assumes `f(0) = 1`; but `f(0)` may be 0. No translation is needed.) Scale: `|f| ≤ e^{φ*}`; `m = |f(w₀)|e^{-φ*(w₀)} > 0`.
1. *Weights.* `ν_n, u_n, g_n, r_n'` as in D1. `ν_n → ν*` vaguely, so `ν* ≤ b•A`, `φ* - discPotential ν* = Re g*`, `g*` holomorphic on `D`. With `G_n = g_n - g*` on `ball 0 r_n'`: `φ_n - Re G_n - φ* = u_n - discPotential ν* → 0` locally uniformly (`φ_n = φ∘e_n.symm`). This makes precise "`|φ_n - φ*| ≤ 1/n`", which is true only after adding a harmonic function.
2. *Cut-off.* `τ₀ = 2artanh|w₀|`, `T ≥ 1` to be chosen, `χ(w) = 1 - Θ((2artanh|w| - τ₀)/T)`, `Θ = Real.smoothTransition`: 1 for `2artanh|w| ≤ τ₀`, 0 for `|w| ≥ s := tanh((τ₀+T)/2)`; `|dbar χ| ≤ (ℓ/T)/(1-|w|²)`. (At `w = 0`, where `2artanh|w|` is not smooth, `χ = 1` near 0 if `τ₀ > 0`; so replace `τ₀` by `max(τ₀, 1)`.)
3. *Transplant.* For large `n`, `s < r_n'` and `|φ_n - Re G_n - φ*| ≤ log 2` on `|w| ≤ s`. `p_n = (f e^{G_n}χ)∘e_n` on `U = e_n.source`, 0 elsewhere in `S`: smooth on `S` (compact support in `U`). `|f e^{G_n}| ≤ e^{φ*+Re G_n} ≤ 2e^{φ_n}`, so by C3(e) `length ∂̄p_n ≤ 2e^{φ}·(ℓ/T)(1/(1-|w|²))/(½·2/(1-|w|²)) = (2ℓ/T)e^φ`.
4. *Correction.* D2 of M10: `q_n` holomorphic on `S`, `|q_n - p_n| ≤ (2ℓC₆/T)e^φ`.
5. *On `Λ`.* `η_n = sup{|f|e^{-φ*} : w ∈ P_n, |w| ≤ s} → 0`: otherwise `λ_{n_j} → λ`, `|λ| ≤ s`, `|f(λ)| > 0`, but `λ ∈ Λ*` by C2(c). So `|p_n| ≤ 2η_ne^φ` on `Λ`, `‖q_n‖_Λ ≤ 2η_n + 2ℓC₆/T`.
6. *At `x_n = e_n.symm w₀`*: `|p_n|e^{-φ} ≥ m/2`, so `‖q_n‖_S ≥ m/2 - 2ℓC₆/T`.
7. `m/2 - 2ℓC₆/T ≤ C_s(2η_n + 2ℓC₆/T)`. Choose `T` with `2ℓC₆(C_s+1)/T ≤ m/8` (before `n`), then `n` with `2C_sη_n ≤ m/8`: `m/2 ≤ m/4`, contradiction. ∎ 200 lines.
(Paper: "Σ" in the last lines is `Λ`; `f` "very small in `D(z_n,s_n) ∩ Λ`" is step 5. Here `s` is fixed and not `s_n → 1`; simpler, and enough.)

---
## E. Lemma 14 [S]
`IsWeakLimit S.carrier μ Λ φ₀ Λ₀ ↔ ∃ i, IsWeakLimit (ball 0 1) (μ' i) (S.collar i '' (Λ ∩ S.funnel i (t i))) φ₀ Λ₀`, for associated `(φ' i, μ' i)`, `t i ∈ (inner i, 1)`, `Λ` separated.
*Proof.* Let `s_i ≥ t_i` be such that `μ'_i = ψ_i(μ)` on `{s_i < |ζ| < 1}`.
(→) `z, r, e` for `(φ₀,Λ₀)`. Subsequence: `z_n ∈ funnel i s_i` (C3(b)). *Claim:* for each `ρ < 1`, `e_n.symm '' ball 0 ρ ⊆ funnel i s_i` for large `n`: it is in `hypDisc S z_n R_ρ` (C3(c)), and N4'. A diagonal choice gives `r_n' → 1` with `e_n.symm '' ball 0 r_n' ⊆ funnel i s_i`; shrink (C3(d)) and drop finitely many `n`. Then
`e_n' = e_n ∘ ψ_i.symm`, with source `ψ_i(e_n.source)`, is a chart of `ℂ` onto `ball 0 r_n'`. It is a zoom of `D` at `ζ_n = ψ_i z_n`: `hypDisc D ζ_n R ⊆ ψ_i(hypDisc S z_n R'')` for large `n` (N2': the upper estimate `d_S ≤ C·2β` on discs near the circle), and this is in the source. `ζ_n` escapes. The two measures are equal: `(μ'_i.restrict source').map e_n' = (μ.restrict source).map e_n`,
since `source' ⊆ {|ζ| > s_i}`; the point sets are equal, `e_n'(Λ_i ∩ source') = e_n(Λ ∩ source)`, since the source is in `funnel i t_i`. So the vague limits are the same.
(←) The same with `D` and `S` exchanged: `z, r, e` for `D`; `|z_n| → 1`; shrink so that `e_n.symm '' ball 0 r_n' ⊆ {|ζ| > s_i}`; `e_n' = e_n ∘ ψ_i`; `hypDisc S (ψ_i.symm z_n) R ⊆ ψ_i.symm(hypDisc D z_n R'')` by N4'. ∎ 150 lines.
Only *comparability* of the two metrics on discs of fixed radius near the end is used, not that the ratio tends to 1 (which the paper invokes). M14 needs the ratio.

---
## F. Theorem 9 [S]
```lean
theorem theorem9 (h : IsGoodPair S φ μ) (hΛ : Λ ⊆ S.carrier) (hs : IsUniformlySeparated S.carrier Λ)
    (t : Fin S.numEnds → ℝ) (ht : ∀ i, t i ∈ Ioo (S.inner i) 1) (φ' : Fin S.numEnds → ℂ → ℝ) (μ' : Fin S.numEnds → Measure ℂ)
    (h' : ∀ i, IsAssociatedWeight S i φ μ (φ' i) (μ' i)) :
    IsSampling S.carrier φ Λ ↔ ∀ i, IsSampling (ball 0 1) (φ' i) (S.collar i '' (Λ ∩ S.funnel i (t i)))
```
*Proof.* `Λ_i = ψ_i(Λ ∩ funnel i t_i)`, separated in `D` (N2); `(D, φ'_i)` is a good pair (M10-D4), with `P_i = unitDisc (inner i)`, so Theorem 13 and B1 apply to it.
(→) Fix `i`. Theorem 13 for `S`: all `(φ₀,Λ₀) ∈ W(S)` have the uniqueness property; by Lemma 14 so do those of `W(D, φ'_i, Λ_i) ⊆ W(S)`. *`Λ_i` is a uniqueness set for `A_{φ'_i}(D)`:* let `f ∈ A_{φ'_i}(D)`, `f = 0` on `Λ_i`. `f∘ψ_i ∈ A_φ(S.funnel i t_i)` (`|φ'_i∘ψ_i - φ| ≤ C`) vanishes on `Λ ∩ funnel`; by **B1 for `S`** it is 0;
so `f = 0` on an open annulus, hence on `D`. Theorem 13 (←) for `D`: `Λ_i` is sampling.
(←) Theorem 13 for each `D`: all elements of `W(D, φ'_i, Λ_i)`, and by Lemma 14 all of `W(S)`, have the uniqueness property. *`Λ` is a uniqueness set for `A_φ(S)`:* let `f ∈ A_φ(S)`, `f = 0` on `Λ`. Take one end `i` (`numEnds_pos`). `f∘ψ_i.symm` on the funnel `{t_i < |ζ| < 1}` of `P_i` vanishes on `Λ_i`, which is sampling for `D`; by **B1 for `D`** it is 0. `S` is
connected: `f = 0`. (Or by the corrected Lemma 10: only one `i` is needed.) Theorem 13 (←) for `S`. ∎ 80 lines.

---
## Interface
`IsUniquenessSet`, `IsWeakLimit`, `lemma10`, `theorem13`, `lemma14`, `eq_zero_of_isSampling`, `theorem9` (this is N3 of M15; the sets are `S.pts i t Λ` there).

## Needs
All of these are now in the interfaces of M03, M04 (posted after this module was planned); names there:
- N1 `hypDensity_collar_global`; N2 `hypEDist_funnel`; N5 `isCompact_core`, `exists_subset_core`; N5' `isOpen_hypDisc`, `hypEDist_comm`, `hypEDist_triangle`; N8 `hypEDist_ball_zero_one`, `hypDensity_ball_zero_one`.
- **N7** `hypEDist_map_le`, monotonicity in the domain (M03, 2) and the transport M03, 12; for `hypDensity` the same two facts and the value `2r/(r²-|w|²)` on `ball 0 r` (scale; 15 lines, to be added to M03 or here).
- **N4'** and **N2'**: `hypDisc_collar` and `hypEDist_collar` with `ε = 1`: for `x` far in the end, `hypDisc S x R ⊆ {y ∈ funnel i t | 2β < 2R}`, and `2β(ψ_i x, ζ) < R` implies `|ζ| > t`, `d_S ≤ 2·2β`.
- **N9'** `hypDisc V x η ⊆ U ⊆ V` ⟹ `tanh(η/2)·hypDensity U e x ≤ hypDensity V e x`. *Proof (here, 20 lines):* a disc `f` of `V` with `f 0 = x` satisfies `hypEDist V x (f v) ≤ 2 artanh|v| < η` for `|v| < ρ = tanh(η/2)`, so `v ↦ f(ρv)` is a disc of `U`, and its derivative at 0 is `ρ` times that of `f`.
- They require `HasFunction (closure S.carrier)` (defined in M01): it is a field of `IsGoodPair` (M10).

## Size
A 190, B 255, C 610, D 490, E 150, F 80: about **1775 lines**. This is the largest of my modules. Order: B (independent of C-E, and the mathematical risk), then C, D, E, F, and A last.

## Risks
1. C2 and C1 (measure theory with vague limits on the open disc): long but standard.
2. C3 (partial homeomorphisms, maximal atlas): tedious.
**Way out** if C-E are late: M15 V1-V2 gives Theorem 1(B) without Theorem 13 and Lemmas 10, 14. But these are numbered results of the paper, so they should be proved anyway.

## Attack on the proofs
- *B1, Step 1:* `g ∈ A_φ(S)` requires `f` bounded only on the funnel: yes, `p` is 0 off `{τ ≥ s}`. `T` depends on `C_s, C₆, k, ℓ`, not on `f`: this is what makes the induction of Step 2 possible.
- *B1, Step 2:* `f_j` satisfies the hypotheses with the same `φ, Λ, t`. Yes. The number `n` of the `h_j` depends on `m`: harmless.
- *B1, Step 3:* upper bound of `μ'` only. The lower bound `A ≤ σ` is what M07-D1 needs. Yes, `4γ - b = 1`.
- *B1 against the counterexample A1:* there `Λ_2 = ∅` and `Λ` is not sampling; B1 says that no sampling set misses an end. Consistent with Theorem 9.
- *B1 for `S = D`, `φ = α log 1/(1-|z|²)`:* a sampling set minus the points in `|ζ| ≤ t` stays a uniqueness set: consistent with Seip's density.
- *Theorem 13, trivial cases:* if `Λ = ∅`, it is not sampling (`A_φ(S) ≠ 0` by Lemma 5), and (i) fails. Good.
- *Condition (i) in Theorem 13* follows from the other conditions a posteriori (via Theorem 9 and M15); kept as in the paper.
- *Lean:* `IsWeakLimit` uses Bochner integrals, 0 when not integrable; for large `n` the test function has support in `ball 0 (r n)`, where the measures are finite on compacts, so there is no junk in the limit.
- *Separation in Lemma 14* is used only to have `(Λ₀ ∩ closedBall 0 s).Finite`, which is part of the definition; probably superfluous.
- *Junk values:* C1(c) and C2(b) are false without the finiteness hypotheses on the limit; `IsWeakLimit`, Theorem 13 and Lemma 14 contain them.
- **Proved on paper:** A-F, given the Needs. **Only expected:** the sizes.
