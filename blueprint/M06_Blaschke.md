# M06 Blaschke: functions with one zero and `|log|h_z| + g(z,·)| ≤ C` (Proposition 4)

File `FiniteRiemannSurfaces/Blaschke.lean` (split `Blaschke/Periods`, `Blaschke/OneZero`, `Blaschke/Main`). Paper: Prop. 4 and its proof, p. 878-879.
[T] = type-checked in `scratch/bpA_Interface.lean`; [C] = compiled without `sorry` in `scratch/bpA_Core.lean`. The rest: complete paper proofs, not compiled.

## The statement of the paper: sign error
The paper bounds `|log|h_z(w)| - g(z,w)|`. As `log|h_z| → -∞` and `g → +∞` at `z`, this is false. **Correct: `|log|h_z(w)| + g(z,w)| ≤ C`**, with `C` independent of `z` and `w` (the paper's proof uses `u = -g - log|k_z|`, the right sign). The second part is `g(z,w) < C(ε)` for `d(z,w) > ε` (M05), which gives `|h_z(w)| ≥ c(ε) > 0`.

## What is taken from the paper and what changes
- *Kept:* choose `k_z` with its only zero at `z`; `u = -g(z,·) - log|k_z|` is harmonic on `S`; correct it by `Σ (period) log|h_j|`, and then put back `Σ [period] log|h_j|`, at a cost bounded independently of `u`: `v = u - Σ t_j log|h_j| + Σ ⌊t_j⌋ log|h_j|`. **The uniformity in `z` comes from this step, which holds for every harmonic `u`**; nothing about `k_z` has to be uniform.
- *Changed:* [16, Lemma 1] gives zero-free `h_j` with periods `δ_ij` on a homology basis. Homology of `S` is not available. We work with the cocycle of local conjugates on a finite cover, and take finitely many **integral** cocycles that span the real ones (elementary linear algebra). They need not be a basis nor dual to anything. The zero-free functions `h_j` are proved to exist, with bounds, by M02 (Cousin).
  [16, Lemma 1] itself is neither proved nor needed.
- *`k_z`*: the paper gives no construction ("take a function vanishing only at z"). Proved here by a connectedness argument.

## Imports, hypotheses
Modules. M02 (`exists_bounded_cousin`; its hypotheses `HasFunction (closure ·)`, `HasCompactDbar ·` from `hasFunction_of_closure_ne_univ`, `hasCompactDbar`, as `X` is compact), M05, M04 (0) (`core`), `TauCeti.Analysis.Convex.SimplyConnected`, `Mathlib.Topology.UniformSpace.{Compact, OfCompactT2}`. `X` compact, connected, T2, `[IsManifold 𝓘(ℂ) 1 X]`; `S : FiniteSurface X`. (For `𝔻`, M10 uses `h = discInvolution z` directly.)

## Interface
```lean
theorem FiniteSurface.exists_bounded_log_norm : ∃ C : ℝ, ∀ u : X → ℝ, IsHarmonicOn u S.carrier → ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier ∧       -- [T]
  (∀ x ∈ S.carrier, f x ≠ 0) ∧ ∀ x ∈ S.carrier, |Real.log ‖f x‖ - u x| ≤ C
theorem FiniteSurface.exists_one_zero {z : X} (hz : z ∈ S.carrier) : ∃ k : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k S.carrier ∧ k z = 0 ∧
  deriv (k ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧ ∀ w ∈ S.carrier, w ≠ z → k w ≠ 0
theorem FiniteSurface.exists_blaschke : ∃ C : ℝ, ∀ z ∈ S.carrier, ∃ h : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h S.carrier ∧ h z = 0 ∧                             -- [T], Prop. 4
  deriv (h ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧ ∀ w ∈ S.carrier, w ≠ z → h w ≠ 0 ∧ |Real.log ‖h w‖ + green S.carrier z w| ≤ C
theorem FiniteSurface.exists_blaschke_bounds : ∃ (C : ℝ) (c : ℝ → ℝ), (∀ ε > 0, 0 < c ε) ∧ ∀ z ∈ S.carrier, ∃ h : X → ℂ,                                    -- [T]; `h` does not depend on `ε`
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h S.carrier ∧ h z = 0 ∧ deriv (h ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 ∧
  (∀ w ∈ S.carrier, w ≠ z → h w ≠ 0 ∧ |Real.log ‖h w‖ + green S.carrier z w| ≤ C) ∧ (∀ w ∈ S.carrier, ‖h w‖ ≤ Real.exp C) ∧
  ∀ ε > 0, ∀ w ∈ S.carrier, ENNReal.ofReal ε ≤ hypEDist S.carrier z w → c ε ≤ ‖h w‖
def HasBlaschke (V : Set X) : Prop := ∀ z ∈ V, ∃ h : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h V ∧ h z = 0 ∧ (∃ C : ℝ, ∀ x ∈ V, ‖h x‖ ≤ C) ∧                        -- the only definition; M10 imports it
  ∀ ε > 0, ∃ c > 0, ∀ w ∈ V, ENNReal.ofReal ε ≤ hypEDist V z w → c ≤ ‖h w‖
theorem FiniteSurface.hasBlaschke : HasBlaschke S.carrier                                    -- compiled from `exists_blaschke_bounds`
```

## Part A. Integral solutions of integral equations
**A1 [C] `exists_integral_span`.** `ι` finite, `E ⊆ (ι → ℤ)` any set. There are `m` and `n_1..n_m ∈ ℤ^ι` with `Σ_i a_i n_{j,i} = 0` for `a ∈ E`, such that every `c ∈ ℝ^ι` with `Σ a_i c_i = 0` for all `a ∈ E` is `Σ_j t_j n_j`, `t_j ∈ ℝ`.
*Proof.* Write the `c_i` in a `ℚ`-basis `b` of `span_ℚ {c_i} ⊆ ℝ`: `c_i = Σ_j q_{ji} b_j`. Linear independence gives `Σ_i a_i q_{ji} = 0` for each `j`; clear denominators. So `c` is in the real span of the integral solutions, and a finite subset spans. ∎ (compiled, 75 lines)

## Part B. The cover
Let `ρ_i = inner i`; fix `t'' < t` in `(max_i ρ_i, 1)`. `A_i^+ = {x ∈ source_i | t < ‖ζ_x‖}` (open in `X`; it contains the boundary circle), `A_i = {x ∈ source_i | t'' < ‖ζ_x‖ < 1} ⊆ S`; so `A_i^+ ∩ S ⊆ A_i`. `K₀ = core t` is compact in `S` (M04 (0)), and `closure S ⊆ K₀ ∪ ⋃ A_i^+`.
**B1.** Each `x ∈ K₀` has an open neighbourhood `D_x ⊆ S` of one of two kinds:
 (1) if `x ∈ A_i` for some `i`: `D_x = ψ_i.symm '' ball (ζ_x) δ`, `δ < min(‖ζ_x‖ - t'', 1 - ‖ζ_x‖)`, so `D_x ⊆ A_i` and `0 ∉ ball (ζ_x) δ`;
 (2) if not: `D_x = e.symm '' ball (e x) δ ⊆ S`, `e = chartAt ℂ x`, disjoint from the compact sets `{y ∈ source_i | t ≤ ‖ζ_y‖ ≤ 1}` (`x` is not in them).
 *If `D_x ∩ A_i^+ ≠ ∅` then `D_x` is of kind (1) for the same `i`*: kind (2) is excluded (`D_x ⊆ S`, so a common point has `t < ‖ζ‖ < 1`); kind (1) for `j ≠ i` by `disjoint_collar`.
**B2.** There are finitely many open **connected** sets `B_a ⊆ S` (`a ∈ 𝒜`) covering `K₀` such that `B_a ∩ B_b ≠ ∅` ⇒ `B_a ∪ B_b ⊆ D_x` for some `x ∈ K₀` (in particular each `B_a` lies in one `D_x`).
*Proof.* Give `X` its uniform structure (`uniformSpaceOfCompactR1`, as a local instance). `lebesgue_number_lemma` for `K₀ ⊆ ⋃ D_x`: an entourage `V` such that for each `y ∈ K₀` the ball `V[y]` lies in some `D_x`. Take a symmetric entourage `W` with `W ○ W ○ W ⊆ V` (`comp_comp_symm_mem_uniformity_sets`), and for `y ∈ K₀` an open chart ball
`B_y ∋ y`, `B_y ⊆ W[y] ∩ S`; connected as the image of a ball. If `p ∈ B_y ∩ B_{y'}` and `q ∈ B_{y'}`: `(y,p), (p,y'), (y',q) ∈ W`, so `q ∈ V[y]`; and `B_y ⊆ V[y]`. Finite subcover. ∎
**B3.** `U = {B_a} ∪ {A_i^+}` covers `closure S`, and two different members do not meet on `frontier S` (`B_a ⊆ S` open; the `A_i^+` are disjoint). So `exists_bounded_cousin` applies to `S.carrier` (`closure S ≠ univ`: `FiniteSurface.exists_notMem_closure`) and `U`, with index type `𝒜 ⊕ Fin numEnds`. (130 lines)

## Part C. Local conjugates
Let `u` be harmonic on `S`.
**C1.** On `D_x`: `F` holomorphic with `Re F = u` (`HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` in the chart). So for each `a` a holomorphic `F_a` on `B_a` with `Re F_a = u`, the restriction of one on some `D_x ⊇ B_a`.
**C2 (annulus).** *`w` harmonic on `Ω = {r < ‖ζ‖ < 1}`, `r > 0` ⇒ `w = c log‖ζ‖ + Re F`, `c ∈ ℝ`, `F` holomorphic on `Ω`.* *Proof.* `Σ = {log r < Re s < 0}` is open and convex; `ŵ(s) = w(e^s)` is harmonic (M05 1(a)); `ŵ = Re F̂`, `F̂` analytic on `Σ` (`exists_analyticOnNhd_re_eq_of_isSimplyConnected`, `Convex.isSimplyConnected`). `F̂(s+2πi) - F̂(s)` has real part `0`,
so it is a constant `2πi c`, `c ∈ ℝ` (an analytic function with constant real part on a connected open set is constant: `AnalyticOnNhd.is_constant_or_isOpen`, a vertical line contains no open set). `G(s) = F̂(s) - c s` has period `2πi`, and `Re G(s) = ŵ(s) - c Re s`. Define `F(ζ) = G(Complex.log ζ)`. Then `F(e^s) = G(s)` for all `s ∈ Σ` (`Complex.exp_eq_exp_iff_exists_int`, periodicity),
so `F` is holomorphic at each `ζ₀ = e^{s₀}`: near `ζ₀`, `F = G ∘ (local inverse of exp at s₀)`. And `Re F(ζ) = w(ζ) - c log‖ζ‖`. ∎ (70 lines)
So on `A_i`: `u = c_i log‖ζ‖ + Re F_i`, `F_i` holomorphic on `A_i`.
**C3 (branches).** For `(a,i)` with `B_a ∩ A_i^+ ≠ ∅`: `B_a ⊆ D_x ⊆ A_i` by B1, `ζ(D_x)` is a ball without `0`. Fix, **independently of `u`**, `L_ai` holomorphic on `B_a` with `exp L_ai = ζ_i`: `L = log ζ_x + Complex.log(ζ/ζ_x)`, `Re (ζ/ζ_x) > 0` since `|ζ/ζ_x - 1| < 1`. It is bounded: `|Re L| ≤ log(1/t'')`, imaginary part within `π/2` of a constant.
If also `B_b ∩ A_i^+ ≠ ∅` and `B_a ∩ B_b ≠ ∅`: `L_ai - L_bi = 2πi m_abi` on `B_a ∩ B_b`, with **one** integer `m_abi`: by B2 `B_a ∪ B_b ⊆ D_x`, which meets `A_i^+`, so it is of kind (1), there is a branch `L` on `D_x`, and `L_ai - L`, `L_bi - L` are constants in `2πiℤ` on the connected sets `B_a`, `B_b`.
**C4 (constants).** (a) `B_a ∩ B_b ≠ ∅`: `F_a - F_b = 2πi x_ab` on `B_a ∩ B_b`, one real number `x_ab`: compare both with a conjugate on `D_x ⊇ B_a ∪ B_b`; on the connected `B_a`, `F_a - F_x` has real part `0`, so it is constant. (b) `B_a ∩ A_i^+ ≠ ∅`: `F_a - c_i L_ai - F_i = 2πi x_ai` on `B_a` (`⊆ A_i`): its real part is `u - c_i log‖ζ‖ - Re F_i = 0`.
**C5 (equations).** Index set `ι = (𝒜 × 𝒜) ⊕ (𝒜 × Fin numEnds) ⊕ Fin numEnds`, unknowns `(x_ab), (x_ai), (c_i)`; put `0` where the intersections are empty. They satisfy
 (E1) `x_ab + x_bd - x_ad = 0` if `B_a ∩ B_b ∩ B_d ≠ ∅`;  (E2) `x_ab - x_ai + x_bi - m_abi c_i = 0` if `B_a ∩ B_b ∩ A_i^+ ≠ ∅`;  (E3) `x_ab = 0`, `x_ai = 0` where the intersection is empty.
 (E2): `F_a - F_b = c_i(L_ai - L_bi) + 2πi(x_ai - x_bi)` at a common point. The coefficients are integers and **depend only on the cover and on the `L_ai`, not on `u`**. (120 lines)

## Part D. The zero-free functions `h_j`
Let `n = (n_ab, n_ai, n_i)` be an **integral** solution of (E1)-(E3). Define on the cover `U` the cocycle `c_ab = 2πi n_ab` on `B_a ∩ B_b`; `c_{a,i} = n_i L_ai + 2πi n_ai` and `c_{i,a} = -c_{a,i}` on `B_a ∩ A_i^+`; `c_{i,i} = 0`; `c_{i,j} = 0` for `i ≠ j` (empty intersection).
*It is a cocycle.* `(a,b,d)`: (E1) (`a = b = d` gives `n_aa = 0`, and `(a,b,a)` gives `n_ba = -n_ab`). `(a,b,i)`: `c_ab + c_bi = c_ai` is `n_ab = n_ai - n_bi + n_i m_abi`: (E2). `(a,i,b)`, `(i,a,b)`: the same relation with signs. `(a,i,a)`, `(i,a,i)`: antisymmetry. Triples with two different ends: empty.
It is holomorphic and bounded (C3), say by `N ≥ 1`. `exists_bounded_cousin` for `c/N`: holomorphic `G_a` on `B_a`, `G_i` on `A_i^+ ∩ S`, bounded by `CN`, with differences `c`.
*Definition.* `h = exp G_a` on `B_a`, `h = ζ_i^{n_i} exp G_i` on `A_i^+ ∩ S`. It is well defined: `exp(G_a - G_b) = exp(2πi n_ab) = 1`; `exp(G_a - G_i) = exp(n_i L_ai) = ζ_i^{n_i}`. So `h` is holomorphic on `S`, without zeros, and `|log|h|| ≤ CN + max|n_i| log(1/t) =: C_n`. ∎ (110 lines)

## Part E. `exists_bounded_log_norm`
Let `n^1..n^m` be the integral solutions of A1 for the equations (E1)-(E3), and `h_j`, `G^j_a`, `G^j_i`, `C_j` from D. **All this is fixed before `u`.** Let `u` be harmonic, `(x,c)` its solution (C5), `(x,c) = Σ_j t_j n^j`.
Put `P_a = F_a - Σ_j t_j G^j_a` on `B_a`, `P_i = F_i - Σ_j t_j G^j_i` on `A_i^+ ∩ S`. Then `P_a - P_b = 2πi(x_ab - Σ t_j n^j_ab) = 0`, and
`P_a - P_i = (c_i L_ai + 2πi x_ai) - Σ_j t_j (n^j_i L_ai + 2πi n^j_ai) = 0`. So they define one holomorphic `P` on `S`. `Re P = u - Σ_j t_j log|h_j|`: on `B_a`, `Re G^j_a = log|h_j|`; on `A_i^+ ∩ S`, `Re P_i = u - c_i log‖ζ‖ - Σ t_j (log|h_j| - n^j_i log‖ζ‖)` and `Σ_j t_j n^j_i = c_i`.
`f = exp(P) Π_j h_j^{⌊t_j⌋}` is holomorphic, without zeros, and `log|f| - u = -Σ_j (t_j - ⌊t_j⌋) log|h_j|`, so `|log|f| - u| ≤ C := Σ_j C_j`, independent of `u`. ∎ (90 lines)

## Part F. A function with one simple zero (`exists_one_zero`)
**F1 (moving a zero).** Let `W ⊆ X` be open, `closure W ≠ univ`; `τ ∈ charts X`, `r > 0`, `closedBall 0 (2r) ⊆ τ.target`, `D = τ.symm '' ball 0 (2r)`, `closure D ⊆ W`. For `p, q ∈ τ.symm '' ball 0 (r/2)` there are holomorphic `λ₁` on `D`, `λ₂` on `W \ τ.symm '' closedBall 0 r` such that `R = ((τ - τ p)/(τ - τ q)) e^{-λ₁}` on `D \ {q}` and `R = e^{-λ₂}` on the second set agree on the intersection.
*Proof.* On `r < ‖τ‖ < 2r`: `λ = Log(1 - τ p/τ) - Log(1 - τ q/τ)`, holomorphic, since `‖τ p/τ‖ < 1/2`; bounded by `2 log 2 + π`; and `e^λ = (τ - τ p)/(τ - τ q)`. Apply `exists_bounded_cousin` to `W` (`HasFunction (closure W)` and `HasCompactDbar W` from M02, as `closure W ≠ univ`) and the cover `U₁ = D`, `U₂ = X \ τ.symm '' closedBall 0 r` (`U₁ ∩ U₂ ∩ frontier W = ∅` as `D ⊆ W`), cocycle `c₁₂ = λ = -c₂₁`, `c₁₁ = c₂₂ = 0`, scaled. `λ₁ - λ₂ = λ`. ∎ (80 lines)
**F2 (domain).** `W = S ∪ {x ∈ source_0 | ‖ζ_x‖ < T}`, `1 < T < ρ_0⁻¹`. Open. Connected: `S` is connected, the collar part is the image of an annulus, connected (image of a strip under `exp`), and they meet. `W ⊄ S`: points with `1 ≤ ‖ζ‖ < T`. `closure W ≠ univ`: the open set `{x ∈ source_0 | T < ‖ζ_x‖ < ρ_0⁻¹}` is not empty and does not meet `W` (its points are not in `S`, `mem_carrier_iff`).
**F3 (connectedness).** For `z ∈ X` let `𝒫(z)`: there is `k` holomorphic on `S`, with `k w ≠ 0` for `w ∈ S \ {z}`, and, if `z ∈ S`, `k z = 0` with derivative `≠ 0`. If `z ∈ W \ S`, `𝒫(z)` holds with `k = 1`. Every `z₀ ∈ W` has a neighbourhood `N = τ.symm '' ball 0 (r/2)` as in F1 (`τ z₀ = 0`), and for `p, q ∈ N`: `𝒫(q) ⇒ 𝒫(p)`. Indeed let `k_q` be given and set
`k_p = k_q R` on `S \ {q}`. Away from `D` it is holomorphic without zeros other than those of `k_q` (`q ∈ D`), so none. On `D ∩ S`: `k_p = (k_q/(τ - τ q)) (τ - τ p) e^{-λ₁}`. If `q ∈ S`, `k_q/(τ - τ q)` extends holomorphically and without zeros at `q` (simple zero, `Complex.differentiableOn_dslope`); if `q ∉ S`, `τ - τ q` has no zero on `D ∩ S`. So `k_p` is holomorphic on `S`, zero only at `p`
(if `p ∈ S`), and there simple. Hence `{z ∈ W | 𝒫(z)}` and its complement in `W` are open; `W` is connected and the set is not empty: it is `W ⊇ S`. ∎ (150 lines)

## Part G. Conclusion
**G1 `exists_blaschke`.** `C` from E. `z ∈ S`, `k_z` from F. `exists_harmonic_green_add_log` (M05) for `V = S`, `k_z`: `u₀` harmonic on `S`, `u₀ = green S z + log|k_z|` off `z`. E for `u = -u₀`: `f` without zeros with `|log|f| + u₀| ≤ C`. `h = f k_z`: holomorphic, zero only at `z`, simple. For `w ≠ z`: `log|h| + g = log|f| + log|k_z| + g = log|f| + u₀`. So `|log|h| + g| ≤ C`. ∎ (40 lines)
**G2 `exists_blaschke_bounds`.** `C` and `h = h_z` are those of G1, chosen before any `ε`. `C ≥ 0` (if `S` has a point `w ≠ z`; it has). `g ≥ 0` gives `log|h w| ≤ C - g ≤ C`, so `|h w| ≤ e^C` for `w ≠ z`; and `h z = 0`. Let `C(ε)` be the constant of M05 `exists_green_le` for `V = S` (choice, for each `ε > 0`), and `c ε = exp(-C - C(ε)) > 0`.
If `ε > 0` and `d(z,w) ≥ ofReal ε`, then `w ≠ z` (`hypEDist_self`), `g(z,w) ≤ C(ε)`, so `log|h w| ≥ -C - C(ε)` and `|h w| ≥ c ε` (`h w ≠ 0`). Neither `C` nor `c` depends on `z`. `hasBlaschke` follows: the same `h`, the bound `e^C`, and `c ε`. ∎ (25 lines)

## Attack
- *Uniformity.* The order is: cover, `L_ai`, equations, `n^j`, `h_j`, `C`; then `z`, `k_z`, `u`. `C` does not see `z`. The `t_j` are not bounded uniformly, and need not be: only their fractional parts enter.
- *`u` is not bounded near `∂S`.* Nothing is assumed: `F_i` and `P` may be unbounded; bounds are used only for `G^j`.
- *Intersections with many components.* `B_a ∩ B_b` and `B_a ∩ A_i^+` may be disconnected; C3, C4 give one constant because each is compared on the connected set `B_a` with a function on a larger `D_x`, or (4b) on all of `B_a ⊆ A_i`. This is why B2 (star refinement) is needed. A plain finite cover would not be enough.
- *(E2) when `B_a ∩ B_b ≠ ∅`, both meet `A_i^+`, but the triple intersection is empty:* the relation still holds (both sides are constants on `B_a ∩ B_b`), but it is not needed; the cocycle condition is only for points of the triple intersection.
- *`numEnds = 1`, `S` a disc:* the equations may have nonzero solutions (coboundaries); harmless.
- *F: `z` near the end.* `W` is larger than `S`, so the set where the trivial `k = 1` works is not empty; the zero is brought in from outside `S`. For `S ≠ X` this always starts.
- *Is `h_z` measurable or continuous in `z`?* Not claimed; M11 uses each `z` separately.

## Size and risks
75 (A, compiled) + 130 + 190 (C) + 110 + 90 + 230 (F) + 65 = **about 890 lines**. Risks: gluing of functions given on a finite cover (`P`, `h`, `k_p`): write one lemma "holomorphic on each member of an open cover and equal on the overlaps ⇒ one function on `S`", used three times; bookkeeping of the index type `ι`. No unproved step. No quoted literature remains in Prop. 4.
