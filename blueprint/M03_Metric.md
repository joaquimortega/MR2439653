# M03 Metric: the Kobayashi distance and density of an open set

File `FiniteRiemannSurfaces/Metric.lean` (split: `Metric/Basic`, `Metric/Disc`, `Metric/Local`). Paper: §1, §2.1. [T] = type-checked in `scratch/bpA_Interface.lean`; all proofs below are complete on paper.

## Notes
- **Needs of M14:** N1 = `hypEDist_ne_top`, `_comm`, `_triangle`, `continuousOn_hypEDist`, `continuousOn_hypEDist_prod`; N2 = `exists_almost_geodesic_Icc`; N3: discs open here, the two compactness statements are in M04 (5), because they use the collars.
- `hypEDist`, `hypDensity` in `Defs.lean` are usable. They are the Kobayashi distance and the Royden density; **nothing in the project needs that they are the Poincaré metric given by uniformization**, nor that `hypEDist` is the integrated form of `hypDensity`.
- *Continuity of `hypDensity` is not proved* and not needed: it is upper semicontinuous, which gives measurability. For a general open `V` of a compact `X` only this and local bounds are claimed.
- **Dependency different from the overview:** the local lower bounds need a bounded nonconstant function, `HasFunction (closure V)` (defined in M01). For `closure S ≠ univ`, `X` compact, this is `hasFunction_of_closure_ne_univ`; for `𝔻 ⊆ ℂ` it is `H = id`.
  With this hypothesis nothing in M03-M05 needs `CompactSpace X`, only `IsCompact (closure S.carrier)`, as M14 and M10 ask; then `D_i` is `unitDisc : FiniteSurface ℂ`.

## Imports
Modules. M01 (Lemmas 1, 4; `HasFunction`, whose existence proof is in M02; forms, for (13)). M03 does not import M02. `TauCeti.Analysis.Complex.Conformal.{SchwarzPick.Basic, Hyperbolic.Distance, Hyperbolic.Triangle}`, `AnalysisToolkit.Disc.{PseudoHyperbolic, Hyperbolic}`,
`TauCeti.Topology.Frontier`, `Mathlib.Analysis.Complex.Schwarz`, `Mathlib.Analysis.Complex.OpenMapping`.

## Interface [T]
`X : Type`, charted on `ℂ`, `[IsManifold 𝓘(ℂ) 1 X]`; `V` open where said.
```lean
theorem hypEDist_comm : hypEDist V p q = hypEDist V q p
theorem hypEDist_triangle (p q w : X) : hypEDist V p w ≤ hypEDist V p q + hypEDist V q w
theorem hypEDist_self (p : X) : hypEDist V p p = 0                      -- also for p ∉ V
theorem hypEDist_ne_top (hV : IsOpen V) (hc : IsPreconnected V) (hp : p ∈ V) (hq : q ∈ V) : hypEDist V p q ≠ ∞
theorem hypEDist_map_le (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V) (hV : IsOpen V) (hm : MapsTo F V V') : hypEDist V' (F p) (F q) ≤ hypEDist V p q
theorem hypEDist_ball_zero_one (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : hypEDist (ball (0 : ℂ) 1) a b = ENNReal.ofReal (2 * hyperbolicDist a b)
theorem hypDensity_ball_zero_one (h : ‖ζ‖ < 1) : hypDensity (ball (0 : ℂ) 1) (.refl ℂ) ζ = ENNReal.ofReal (2 / (1 - ‖ζ‖ ^ 2))
theorem hypDensity_change (he : e ∈ charts X) (he' : e' ∈ charts X) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
  hypDensity V e x = hypDensity V e' x * ENNReal.ofReal ‖deriv (e' ∘ e.symm) (e x)‖
theorem isOpen_hypDensity_lt (hV : IsOpen V) (he : e ∈ charts X) (c : ℝ≥0∞) : IsOpen {x ∈ e.source | hypDensity V e x < c}
theorem measurable_hypDensity (hV : IsOpen V) (he : e ∈ charts X) : Measurable (e.target.indicator fun ζ ↦ hypDensity V e (e.symm ζ))
theorem exists_mapsTo_of_isDisc [T2Space X] (hH : HasFunction (closure V)) (hp : p ∈ closure V) (hN : N ∈ 𝓝 p) :
  ∃ U ∈ 𝓝 p, ∃ σ ∈ Ioo (0 : ℝ) 1, ∀ f, IsDisc V f → f 0 ∈ U → MapsTo f (ball 0 σ) N
theorem exists_local_comparison [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) (he : e ∈ charts X) (hp : p ∈ V) (hpe : p ∈ e.source) :
  ∃ U ∈ 𝓝 p, U ⊆ V ∩ e.source ∧ ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ),
    (∀ x ∈ U, ENNReal.ofReal a ≤ hypDensity V e x ∧ hypDensity V e x ≤ ENNReal.ofReal A) ∧
    (∀ x ∈ U, ∀ y ∈ U, hypEDist V x y ≤ ENNReal.ofReal (A * ‖e x - e y‖)) ∧
    ∀ x ∈ U, ∀ y, hypEDist V x y < ENNReal.ofReal δ → y ∈ V ∩ e.source ∧ ENNReal.ofReal (a * ‖e x - e y‖) ≤ hypEDist V x y
theorem continuousOn_hypEDist [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) (p : X) : ContinuousOn (hypEDist V p) V
theorem continuousOn_hypEDist_prod [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) : ContinuousOn (fun x : X × X ↦ hypEDist V x.1 x.2) (V ×ˢ V)
theorem exists_hypDensity_bounds [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) (he : e ∈ charts X) (hL : IsCompact L) (hLV : L ⊆ V ∩ e.source) :      -- M09 N6
  ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∀ x ∈ L, ENNReal.ofReal a ≤ hypDensity V e x ∧ hypDensity V e x ≤ ENNReal.ofReal A
theorem exists_uniform_comparison [T2Space X] (the same hypotheses) : ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ L,
  (∀ y ∈ e.source, ‖e x - e y‖ < δ → y ∈ V ∧ hypEDist V x y ≤ ENNReal.ofReal (A * ‖e x - e y‖)) ∧
  ∀ y, hypEDist V x y < ENNReal.ofReal δ → y ∈ V ∩ e.source ∧ ENNReal.ofReal (a * ‖e x - e y‖) ≤ hypEDist V x y
theorem Form01.IsSmoothOn.exists_length_le [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) (h : ω.IsSmoothOn V) (hK : IsCompact K) (hKV : K ⊆ V) :        -- M02 E
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ω.length V x ≤ ENNReal.ofReal M
theorem Form01.IsSmoothOn.measurable_length [MeasurableSpace X] [BorelSpace X] (hV : IsOpen V) (hc : IsCompact (closure V)) (h : ω.IsSmoothOn V) :                 -- M10 step 4
  Measurable (V.indicator (ω.length V))
theorem hypEDist_eq_of_inverse (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V) (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G V') (hV : IsOpen V) (hV' : IsOpen V') (hm : MapsTo F V V')
  (hm' : MapsTo G V' V) (hGF : LeftInvOn G F V) (hFG : LeftInvOn F G V') (hp : p ∈ V) (hq : q ∈ V) (r : ℝ) :
  hypEDist V' (F p) (F q) = hypEDist V p q ∧ F '' hypDisc V p r = hypDisc V' (F p) r
theorem isOpen_hypDisc [T2Space X] (hV : IsOpen V) (hH : HasFunction (closure V)) (z : X) (r : ℝ) : IsOpen (hypDisc V z r)
theorem exists_almost_geodesic (hp : p ∈ V) (h : hypEDist V p q < ENNReal.ofReal c) : ∃ L ∈ Ico (0 : ℝ) c, ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 L) ∧
  MapsTo γ (Icc 0 L) V ∧ γ 0 = p ∧ γ L = q ∧ ∀ s ∈ Icc 0 L, ∀ s' ∈ Icc 0 L, hypEDist V (γ s) (γ s') ≤ ENNReal.ofReal |s - s'|     -- M14, N2
theorem exists_almost_geodesic_Icc (hp : p ∈ V) (h : hypEDist V p q ≠ ∞) (hε : 0 < ε) : ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) V ∧     -- M14 N2 as asked
  γ 0 = p ∧ γ 1 = q ∧ ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = 0 → t n = 1 → ∑ k ∈ Finset.range n, hypEDist V (γ (t k)) (γ (t (k + 1))) ≤ hypEDist V p q + ENNReal.ofReal ε
theorem isPreconnected_hypDisc (hz : z ∈ V) (r : ℝ) : IsPreconnected (hypDisc V z r)
```

## Proofs

**1. Reparametrization.** If `IsDisc V f` and `m : ℂ → ℂ` is holomorphic on `𝔻` with `m(𝔻) ⊆ 𝔻`, then `IsDisc V (f ∘ m)` (`MDifferentiableOn.comp`, `mdifferentiableOn_iff_differentiableOn`). For `a, b ∈ 𝔻`, `t = pseudoHyperbolicExpr a b < 1`: there is `m` with `m 0 = a`, `m t = b`.
*Proof.* `φ_a = discInvolution a` is an involution of `𝔻` with `φ_a 0 = a`, `‖φ_a b‖ = t`. Choose `u`, `‖u‖ = 1`, `φ_a b = t u` (`u = 1` if `t = 0`). `m w = φ_a (u w)`. ∎
Hence `discDist V p q < ENNReal.ofReal c` iff there are a disc `f` and `t ∈ [0,1)` with `f 0 = p`, `f t = q`, `2 artanh t < c`. (Unfold with `iInf_lt_iff`; `‖a - b‖/‖1 - conj a b‖ = pseudoHyperbolicExpr a b` by `pseudoHyperbolicExpr_eq_norm_div_norm`, `_comm`.) (40 lines)
**Chain lemma.** `hypEDist V p q < ofReal c` ⇒ `∃ n, x : ℕ → X, f : ℕ → ℂ → X, t : ℕ → ℝ`, `x 0 = p`, `x n = q`, and for `i < n`: `IsDisc V (f i)`, `t i ∈ [0,1)`, `f i 0 = x i`, `f i (t i) = x (i+1)`, `Σ_{i<n} 2 artanh (t i) < c`.
*Proof.* `iInf_lt_iff` gives a chain with `Σ discDist < ofReal c`; let `η > 0` be the gap divided by `n+1` (all terms are finite); for each `i` take a disc with `ofReal (2 artanh t_i) < discDist + η`. ∎ (35 lines)

**2. Distance axioms.** `self`: the chain `n = 0`. Symmetry of `discDist`: exchange `a, b` (`pseudoHyperbolicExpr_comm`); of `hypEDist`: the chain `x (n - i)`, `Finset.sum_range_reflect`. Triangle: join the chains (`x' i = if i ≤ n then x i else y (i - n)`), `Finset.sum_range_add`;
with `ENNReal.iInf_add_iInf`-free form: `le_of_forall_lt'` and two chains almost optimal. `hypEDist_map_le`: `F ∘ f` is a disc in `V'`. Monotone: `V ⊆ V'` ⇒ `hypEDist V' ≤ hypEDist V`, `hypDensity V' ≤ hypDensity V`. If `hypEDist V p q < ∞` and `p ≠ q` then `p, q ∈ V`. (90 lines)

**3. `hypDensity_change`.** For a disc `f` with `f 0 = x`: `e ∘ f = (e ∘ e'.symm) ∘ (e' ∘ f)` near `0`, so `‖(e∘f)'(0)‖ = ‖(e'∘f)'(0)‖ · k⁻¹`, `k = ‖deriv (e' ∘ e.symm) (e x)‖ ∈ (0,∞)` (M01 Lemma 1). So `2/‖(e∘f)'(0)‖ = k · 2/‖(e'∘f)'(0)‖` in `ℝ≥0∞` (both are `∞` if the derivative is `0`). Take the infimum:
`ENNReal.mul_iInf_of_ne`. ∎ (35 lines)

**4. The disc.** *Distance.* `≤`: the identity is a disc: `discDist ≤ ofReal (2 artanh (pseudo a b))`, and the chain `n = 1`. `≥`: for a chain and any discs, `hyperbolicDist (x i) (x (i+1)) ≤ artanh(...)` by `hyperbolicDist_map_le`; add with `hyperbolicDist_triangle` (all points are in `𝔻` if `n ≥ 1`, being values of discs).
*Density.* `≤`: `f w = φ_ζ(w)`, `‖φ_ζ'(0)‖ = 1 - ‖ζ‖²` (`norm_deriv_discInvolution`). `≥`: `f` a disc in `𝔻`, `f 0 = ζ`; `φ_ζ ∘ f` maps `𝔻` to `𝔻` and `0` to `0`, so `‖(φ_ζ∘f)'(0)‖ ≤ 1` (`Complex.norm_deriv_le_one_of_mapsTo_ball`), and `‖φ_ζ'(ζ)‖ = 1/(1-‖ζ‖²)`; so `‖f'(0)‖ ≤ 1 - ‖ζ‖²`. ∎ (70 lines)

**5. Finiteness.** Fix `p ∈ V`, `G = {q ∈ V | hypEDist V p q < ∞}`. For `x ∈ V` take the chart `τ = chartAt ℂ x` restricted to `V` and `ρ > 0` with `ball (τ x) ρ ⊆ τ(V)`; the disc `w ↦ τ.symm (τ x + ρ w)` (L3Glue `isDisc_chart`) shows `hypEDist V x y < ∞` for `y` in the open set `τ⁻¹ ball(τ x, ρ)`. So `G` and `V \ G` are open;
`IsPreconnected.subset_left_of_subset_union` gives `V ⊆ G`. ∎ (30 lines)

**6. Upper semicontinuity, measurability.** Let `x ∈ e.source`, `hypDensity V e x < c`. There is a disc `f` in `V`, `f 0 = x`, `2/ofReal ‖h'(0)‖ < c`, `h = e ∘ f` (holomorphic near `0`). Then `h'(0) ≠ 0`, because `2/0 = ∞`. For `a ∈ 𝔻` small, `f ∘ m_a`, `m_a(w) = φ_a(-w)`, is a disc with value `f(a)` at `0`
and `‖(e∘f∘m_a)'(0)‖ = ‖h'(a)‖(1-‖a‖²)`. This is continuous in `a` (`h'` continuous near `0`), and `t ↦ 2/ofReal t` is continuous into `ℝ≥0∞`, so there is `δ > 0` with `hypDensity V e (f a) < c` for `‖a‖ < δ`. And `f(ball 0 δ) ∈ 𝓝 x`: `h` maps `ball 0 δ` onto a neighbourhood of `e x`
(`HasStrictDerivAt.map_nhds_eq` with `h'(0) ≠ 0`; strict derivative from `AnalyticAt`), and `f = e.symm ∘ h` near `0`. So the set is open.
Measurability: with `c < ∞`, `{ζ | indicator < c} = (e.target)ᶜ ∪ (e.target ∩ e.symm⁻¹' {κ < c})` for `c > 0`: union of a closed and an open set; `measurable_of_Iio`. (Off `V` the density is `∞`: no disc.) ∎ (70 lines)

**7. `exists_mapsTo_of_isDisc` (small discs are small).** `H, W, M` from `HasFunction (closure V)`; `p ∈ closure V ⊆ W`. Take `e = chartAt ℂ p` and `ρ > 0` with `closedBall (e p) ρ ⊆ e.target`, `B = e.symm '' closedBall (e p) ρ ⊆ N ∩ W` and `H ≠ H p` on `B \ {p}`. `B` is compact, and `∂ := e.symm '' sphere (e p) ρ` contains `frontier B`
(`X` is T2, so `B` is closed; the image of the open ball is open). `c = min_∂ ‖H - H p‖ > 0`. `M ≥ 1` without loss. Put `U = {x ∈ e.symm '' ball (e p) ρ | ‖H x - H p‖ < c/2}` (open, contains `p`), `σ = min (1/2) (c/(4M))`.
Let `f` be a disc in `V`, `f 0 ∈ U`. `g = H ∘ f` is holomorphic on `𝔻`, `‖g‖ ≤ M`, so `g` maps `𝔻` to `closedBall (g 0) (2M)`, and `Complex.dist_le_div_mul_dist_of_mapsTo_ball` gives `‖g w - g 0‖ ≤ 2M‖w‖ < c/2` for `‖w‖ < σ`. So `‖H(f w) - H p‖ < c` on `ball 0 σ`. The set `f '' ball 0 σ` is preconnected and contains
`f 0 ∈ B`. If it were not inside `B`, it would meet `frontier B ⊆ ∂` (`IsPreconnected.inter_frontier_nonempty`), where `‖H - H p‖ ≥ c`: contradiction. ∎ (70 lines) *Attack:* `p ∈ frontier V` is allowed, `f w ∈ V` always; only `H` near `closure V` is used.

**8. `exists_local_comparison`.** Take `ρ > 0` with `e.symm '' ball (e p) ρ ⊆ V`, `ball (e p) ρ ⊆ e.target`, and `U₀, σ` from 7 for `N = e.symm '' ball (e p) ρ`. Choose `0 < ρ₁ ≤ ρ/8` with `e.symm '' ball (e p) ρ₁ ⊆ U₀` and `U = e.symm '' ball (e p) (ρ₁/2)`.
*(i) Density.* `x ∈ U`: `ball (e x) (ρ/2) ⊆ ball (e p) ρ`, so `κ ≤ 2/(ρ/2) = 4/ρ`. A disc `f`, `f 0 = x`, maps `ball 0 σ` into `N`: `e∘f` maps it into `closedBall (e x) (2ρ)`, so `‖(e∘f)'(0)‖ ≤ 2ρ/σ` (`norm_deriv_le_div_of_mapsTo_ball`), `κ ≥ σ/ρ`.
*(ii) Upper bound of `d`.* `x, y ∈ U`: `s = ‖e x - e y‖ < ρ₁ ≤ ρ/8`; the disc `w ↦ e.symm (e x + (ρ/2) w)` gives `d ≤ 2 artanh (2s/ρ)`, `2s/ρ ≤ 1/4`, and `artanh t ≤ t/(1-t²) ≤ 2t` (`Real.artanh_le_self_div_one_sub_sq`): `d ≤ 8s/ρ`.
*(iii) Lower bound.* Let `x ∈ U₀`, `f` a disc, `f 0 = x`, `f t = y`, `0 ≤ t < σ`: then `y ∈ N` and by Schwarz `‖e y - e x‖ ≤ (2ρ/σ) t ≤ (ρ/σ) 2 artanh t` (`Real.self_le_artanh`). Let `δ = min σ (σρ₁/(2ρ))`, `x ∈ U`, `d(x,y) < δ`. For every `c' ∈ (d(x,y), δ]` take the chain of Lemma 1 with sum `< c'`. By induction the points `x_i` satisfy
`‖e x_i - e x‖ ≤ (ρ/σ) Σ_{j<i} 2 artanh t_j < ρ₁/2`, so `x_i ∈ e.symm '' ball (e p) ρ₁ ⊆ U₀`; `t_i ≤ artanh t_i < δ ≤ σ`: the step applies. At the end `y ∈ N` and `‖e y - e x‖ ≤ (ρ/σ) c'`. Let `c' → d(x,y)`. So `a = σ/ρ`, `A = 8/ρ`. (`a ≤ κ`: yes.) ∎ (120 lines)
*Attack.* The chain may contain steps with large `t_i`? No: every `t_i` is at most the total `< δ ≤ σ`.

**8'. Uniform forms on a compact `L ⊆ V ∩ e.source`.** For each `p ∈ L` take `U_p, a_p, A_p, δ_p` from 8 and `ρ_p > 0` with `ball (e p) (2ρ_p) ⊆ e.target` and `e.symm '' ball (e p) (2ρ_p) ⊆ U_p`. The sets `U'_p = {x ∈ e.source | ‖e x - e p‖ < ρ_p}` are open neighbourhoods of `p`; finitely many, for `p_1..p_n`, cover `L`
(`IsCompact.elim_nhds_subcover`). `a = min(1, a_k)`, `A = max(1, A_k)`, `δ = min(1, δ_k, ρ_k)` over `k`; the `1` is for `L = ∅`.
*`exists_hypDensity_bounds`*: `x ∈ L` lies in some `U'_{p_k} ⊆ U_{p_k}`; 8, first part.
*`exists_uniform_comparison`*: let `x ∈ L ∩ U'_{p_k}`. If `y ∈ e.source`, `‖e x - e y‖ < δ ≤ ρ_k`, then `e y ∈ ball (e p_k) (2ρ_k)`, so `y = e.symm (e y) ∈ U_{p_k} ⊆ V`; now `x, y ∈ U_{p_k}` and 8, second part, gives `d ≤ A_k‖e x - e y‖ ≤ A‖e x - e y‖`. If `d(x,y) < δ ≤ δ_k`, 8, third part, with `a ≤ a_k`. ∎ (45 lines)

**9. Continuity, open discs.** `x ∈ V`, `y → x`: `d(y,x) → 0` by 8(ii). `|d(p,y) - d(p,x)| ≤ d(x,y)` in `ℝ≥0∞`: `ENNReal.tendsto_nhds`-type squeeze with `d(p,y) ≤ d(p,x) + d(x,y)` and the converse; if `d(p,x) = ∞` then `d(p,y) = ∞` near `x`. `hypDisc V z r = V ∩ {d(z,·) < r}` is open: `ContinuousOn.isOpen_inter_preimage`. ∎ (35 lines)
*`continuousOn_hypEDist_prod`*: for `x, y ∈ V`, `d(x',y') ≤ d(x',x) + d(x,y) + d(y,y')` and the converse; `d(x',x) → 0`, `d(y,y') → 0` as `(x',y') → (x,y)`. (10 lines)

**10. `exists_almost_geodesic`.** Prove by induction on `n`: a chain of discs `(f_i, t_i)_{i<n}` from `p` to `q` gives `γ` on `[0, L]`, `L = Σ 2 artanh t_i`, with the four properties. `n = 0`: `L = 0`, `γ = p`. Step: `γ` on `[0,L]` from `p` to `x_n`, and `γ' s = f_n (tanh ((s - L)/2))` for `L ≤ s ≤ L' = L + 2 artanh t_n`;
`γ'(L) = f_n 0 = x_n`, `γ'(L') = x_{n+1}`. Glue with `if s ≤ L`: `ContinuousOn.if'` or `ContinuousOn.union_of_isClosed`. Lipschitz: both parameters in the second part: `d ≤ 2 artanh (pseudo (tanh u) (tanh v)) = 2|u - v|` (`hyperbolicDist_radial`, `Real.artanh_tanh`); one in each part: triangle through `x_n`. ∎ (90 lines)
*Form of M14 N2 (`exists_almost_geodesic_Icc`)*: apply it with `c = d(p,q) + ε` and `γ₁ u = γ (L u)`: `Σ d(γ₁ t_k, γ₁ t_{k+1}) ≤ Σ L (t_{k+1} - t_k) = L < d(p,q) + ε`. (15 lines)

**11. `isPreconnected_hypDisc`.** `isPreconnected_of_forall z`: for `w ∈ D = hypDisc V z r` take `γ` from 10 with `c = r`. `d(z, γ s) ≤ s ≤ L < r`, so `γ '' Icc 0 L ⊆ D` is preconnected and contains `z, w`. If `r ≤ 0`, `D = ∅`. ∎ (15 lines)

**12. Transport `hypEDist_eq_of_inverse`.** `p, q ∈ V`. `≤` is `hypEDist_map_le` for `F`; `≥` is the same for `G`, with `G (F p) = p`, `G (F q) = q`. Discs: `w ∈ V`, `d_V(p,w) < r` ⇒ `F w ∈ V'`, `d_{V'}(F p, F w) < r`; if `w' ∈ hypDisc V' (F p) r`, then `w' = F (G w')`, `G w' ∈ V` and `d_V(p, G w') = d_{V'}(F p, w') < r`. ∎ (20 lines)
*The hypothesis `p ∈ V` is necessary:* for `p ∉ V` the left disc is empty, while the junk value `F p` may lie in `V'`.

**13. The length of a smooth form.** Let `ω` be smooth on `V`.
*`exists_length_le`.* Each `p ∈ K` has a compact neighbourhood `N_p ⊆ V ∩ e.source`, `e = chartAt ℂ p` (image of a closed ball under `e.symm`). On `N_p`, `ω.coeff e = (ω.coeff e ∘ e.symm) ∘ e` is continuous, so `‖ω.coeff e‖ ≤ M_p`, and `hypDensity V e ≥ ofReal a_p`, `a_p > 0` (8'). By M01 Lemma 4 `length V ω x = ofReal ‖ω.coeff e x‖ / hypDensity V e x ≤ ofReal (M_p/a_p)` on `N_p`
(`ENNReal.div_le_div`, `ENNReal.ofReal_div_of_pos`). Finitely many `N_p` cover `K`; take the largest constant and `0`. ∎ (25 lines)
*`measurable_length`.* `length` uses `chartAt ℂ x`, which changes with `x`, so (6) is not enough. The compact `closure V` is covered by the sources of finitely many `e_k = chartAt ℂ p_k`; `V_k = V ∩ e_k.source` is open. By M01 Lemma 4, `length V ω = q_k := ofReal ‖ω.coeff e_k ·‖ / hypDensity V e_k` on `V_k`. On `V_k` the numerator is continuous, and `{x ∈ V_k | hypDensity V e_k x < c}` is open by (6);
so `q_k` restricted to `V_k` is measurable (`measurable_of_Iio`, `Measurable.div`), and `V_k ∩ q_k⁻¹' B` is measurable for `B` measurable (`MeasurableSet.subtype_image`). Then `(V.indicator (length V ω))⁻¹' B = ⋃_k (V_k ∩ q_k⁻¹' B) ∪ (Vᶜ or ∅)`, with `Vᶜ` when `0 ∈ B`. ∎ (30 lines) No `HasFunction` is needed here.

## Size and risks
735 + 45 (8') + 55 (13) = about **835 lines**. File split: put (13) in `Metric/Form.lean`. Risks: `ℝ≥0∞` bookkeeping in 1, 2, 8 (state the chain lemma once, in `ℝ`, and always use it); real-analytic part is easy. No unproved step.
