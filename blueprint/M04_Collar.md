# M04 Collar: the metric near the ends, completeness, areas

File `FiniteRiemannSurfaces/Collar.lean` (split `Collar/Localize`, `Collar/Compare`, `Collar/Area`). Paper: §2.1 (collar theorem, funnels, "the quotient of the metrics tends to 1 at the boundary").
[T] = type-checked in `scratch/bpA_Interface.lean` (section `Collar`, with exactly the hypotheses below). All proofs complete on paper.

## Notes on the paper
- **Deviation.** The paper takes the collar theorem (a funnel is `{e^{-π²/ℓ}…<|z|<1}` with an explicit metric), which needs uniformization. Not in Mathlib nor Tau Ceti. Here `D_i` is the unit disc in the given collar coordinate and
  the comparison is proved by **localization of holomorphic discs near the boundary** (§1 below): a disc of `S` centred near the end `i` stays, up to radius `s < 1`, in the end `i`. It needs only Schwarz-Pick and one bounded nonconstant function near `closure S`. No normal families, no three circles theorem.
- `S = 𝔻` has no closed geodesic (the paper leaves this case out); here nothing changes.
- All statements are uniform in the point; the quantifier order matters for M14.

## Imports, common definitions
Modules. M03 (and M01). M05 and M06 import this file. **`FiniteSurface.funnel`, `FiniteSurface.core`, `IsHypArea` are defined here and nowhere else**; M08 and M14 use these.

## Hypotheses of all statements
`X : Type`, `[IsManifold 𝓘(ℂ) 1 X] [T2Space X]`, `(S : FiniteSurface X) (hc : IsCompact (closure S.carrier)) (hH : HasFunction (closure S.carrier))`. For compact `X`: `isClosed_closure.isCompact` and `hasFunction_of_closure_ne_univ`; for `unitDisc`: `H = id`.
Notation: `ψ = S.collar i`, `ζ_x = ψ x`, `Q(x) = 1 - ‖ζ_x‖²`, `ρ_i = inner i`, `E_i(t) = S.funnel i t = {x ∈ source | t < ‖ζ_x‖ < 1}`. For `t ≥ ρ_i`, `E_i(t) ⊆ S` and is open.

## Interface
```lean
def FiniteSurface.funnel (S : FiniteSurface X) (i : Fin S.numEnds) (t : ℝ) : Set X := {x ∈ (S.collar i).source | t < ‖S.collar i x‖ ∧ ‖S.collar i x‖ < 1}
def FiniteSurface.core (S : FiniteSurface X) (t : ℝ) : Set X := S.carrier \ ⋃ i, S.funnel i t
def IsHypArea [MeasurableSpace X] (S : Set X) (A : Measure X) : Prop := A Sᶜ = 0 ∧ ∀ e ∈ atlas ℂ X, (A.restrict e.source).map e =
  (volume.restrict (e.target ∩ e.symm ⁻¹' S)).withDensity fun ζ ↦ hypDensity S e (e.symm ζ) ^ 2
noncomputable def areaDisc : Measure ℂ := (4 : ℝ≥0) • AnalysisToolkit.hyperbolicArea          -- area of the disc for the density 2/(1-|ζ|²)
theorem isCompact_core (ht : ∀ i, S.inner i < t) (h1 : t < 1) : IsCompact (S.core t)
theorem exists_subset_core (hK : IsCompact K) (hKS : K ⊆ S.carrier) (t₀ < 1) : ∃ t ∈ Ioo t₀ 1, K ⊆ S.core t
theorem localize (i) (hs : s < 1) : ∃ B ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ f, IsDisc S.carrier f → f 0 ∈ (S.collar i).source → 1 - ‖S.collar i (f 0)‖ ^ 2 < δ →
  ∀ w, ‖w‖ ≤ s → f w ∈ (S.collar i).source ∧ 1 - ‖S.collar i (f w)‖ ^ 2 ≤ B * (1 - ‖S.collar i (f 0)‖ ^ 2)                                      -- [T]
theorem hypDensity_collar (i) (hε : 0 < ε) : ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t,                                                       -- [T]
  ENNReal.ofReal ((1 + ε)⁻¹ * (2 / (1 - ‖S.collar i x‖ ^ 2))) ≤ hypDensity S.carrier (S.collar i) x ∧
  hypDensity S.carrier (S.collar i) x ≤ ENNReal.ofReal ((1 + ε) * (2 / (1 - ‖S.collar i x‖ ^ 2)))
theorem hypDensity_collar_global (i) (t ∈ Ioo (S.inner i) 1) : ∃ k ≥ (1 : ℝ), ∀ x ∈ S.funnel i t, (the same two bounds with k in place of 1 + ε)       -- M08 N1
theorem hypEDist_collar (i) (hR : 0 < R) (hε : 0 < ε) (ht₀ : t₀ < 1) : ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t,                                    -- [T]; M14 N4
  (∀ y, hypEDist S.carrier x y < ENNReal.ofReal R → y ∈ S.funnel i t₀ ∧
    ENNReal.ofReal (2 * hyperbolicDist (S.collar i x) (S.collar i y)) ≤ ENNReal.ofReal (1 + ε) * hypEDist S.carrier x y) ∧
  ∀ ζ : ℂ, ‖ζ‖ < 1 → 2 * hyperbolicDist (S.collar i x) ζ < R → max t₀ (S.inner i) < ‖ζ‖ ∧
    hypEDist S.carrier x ((S.collar i).symm ζ) ≤ ENNReal.ofReal ((1 + ε) * (2 * hyperbolicDist (S.collar i x) ζ))
theorem exists_dist_ratio (hη : 0 < η) : ∃ s < 1, ∀ i, S.inner i < s ∧ ∀ x ∈ S.funnel i s, ∀ y ∈ S.funnel i s,                                              -- M14 N4 as asked
  (hypEDist S.carrier x y ≤ 1 ∨ 2 * hyperbolicDist (S.collar i x) (S.collar i y) ≤ 1) →
  ENNReal.ofReal (2 * hyperbolicDist (S.collar i x) (S.collar i y)) ≤ ENNReal.ofReal (1 + η) * hypEDist S.carrier x y ∧
  hypEDist S.carrier x y ≤ ENNReal.ofReal ((1 + η) * (2 * hyperbolicDist (S.collar i x) (S.collar i y)))
theorem hypDisc_collar (i) (hR) (hε) (ht₀) : ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t, ∀ r ∈ Ioc 0 R, hypDisc S.carrier x r ⊆ S.funnel i t₀ ∧
  {ζ | ‖ζ‖ < 1 ∧ 2 * hyperbolicDist (S.collar i x) ζ < r / (1 + ε)} ⊆ S.collar i '' hypDisc S.carrier x r ∧
  S.collar i '' hypDisc S.carrier x r ⊆ {ζ | ‖ζ‖ < 1 ∧ 2 * hyperbolicDist (S.collar i x) ζ < (1 + ε) * r} ∧
  {ζ | ‖ζ‖ < 1 ∧ 2 * hyperbolicDist (S.collar i x) ζ < (1 + ε) * r} ⊆ {ζ | max t₀ (S.inner i) < ‖ζ‖ ∧ ‖ζ‖ < 1}            -- so the outer disc lies in the target of the collar (M05 9)
theorem isCompact_closedBall (hz : z ∈ S.carrier) (R : ℝ) : IsCompact {w ∈ S.carrier | hypEDist S.carrier z w ≤ ENNReal.ofReal R}                      -- [T]
theorem exists_isCompact_iUnion_hypDisc (hK : IsCompact K) (hKS : K ⊆ S.carrier) (R) : ∃ K' ⊆ S.carrier, IsCompact K' ∧ ∀ z ∈ K, hypDisc S.carrier z R ⊆ K'
theorem hypEDist_funnel (i) (t ∈ Ioo (S.inner i) 1) : ∃ c > (0 : ℝ), ∀ x ∈ S.funnel i t, ∀ y ∈ S.funnel i t, with β = hyperbolicDist (S.collar i x) (S.collar i y),
  ENNReal.ofReal (min 1 (c * β)) ≤ hypEDist S.carrier x y ∧ (β ≤ c → hypEDist S.carrier x y ≤ ENNReal.ofReal (c⁻¹ * β))                                 -- M09 N2
theorem hypEDist_ends (hij : i ≠ j) (t_i, t_j above inner) : ∃ c > (0 : ℝ), ∀ x ∈ S.funnel i t_i, ∀ y ∈ S.funnel j t_j, ENNReal.ofReal c ≤ hypEDist S.carrier x y   -- M09 N4
theorem exists_uniform_discs : ∃ r₁ ∈ Ioc (0 : ℝ) 1, ∃ B ≥ (1 : ℝ), ∀ p ∈ S.carrier, ∃ h : ℂ → X, IsDisc S.carrier h ∧ InjOn h (ball 0 1) ∧ h 0 = p ∧
  ∀ q, hypEDist S.carrier p q < ENNReal.ofReal r₁ → ∃ b, h b = q ∧ ‖b‖ ≤ 1 / 2 ∧ ‖b‖ ≤ B * (hypEDist S.carrier p q).toReal                                -- M15 N4
-- areas; [MeasurableSpace X] [BorelSpace X]
theorem exists_isHypArea : ∃ A : Measure X, IsHypArea S.carrier A
-- `AD` = `areaDisc`; push i s A = (A.restrict (S.funnel i s)).map (S.collar i)
theorem area_collar (hA : IsHypArea S.carrier A) (i) (s₀ ∈ Ioo (S.inner i) 1) : ∃ B : ℝ≥0, 1 ≤ B ∧ B⁻¹ • AD.restrict {s₀ < ‖ζ‖} ≤ push i s₀ A ∧ push i s₀ A ≤ B • AD.restrict {s₀ < ‖ζ‖}      -- M14 N5
theorem area_collar_ratio (hA) (i) (hη : 0 < η) : ∃ s₁ ∈ Ioo (S.inner i) 1, ∀ s₀ ∈ Ico s₁ 1, (the same with B = 1 + η)                                       -- M14 N5, M16 N2
theorem area_hypDisc (hA) (ha : 0 < a) : (∃ C : ℝ≥0, ∀ z ∈ S.carrier, ∀ ρ ∈ Ioc 0 1, A (hypDisc S.carrier z ρ) ≤ ENNReal.ofReal (C * ρ ^ 2)) ∧                   -- [T]; M05 (13)
  (∃ C : ℝ≥0, ∀ z ∈ S.carrier, A (hypDisc S.carrier z a) ≤ C) ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ z ∈ S.carrier, c ≤ A (hypDisc S.carrier z a)                                 -- M14 N6
```

## Proofs

**0. Topology.** For `ρ_i < a ≤ b < ρ_i⁻¹`, `{x ∈ source | a ≤ ‖ζ_x‖ ≤ b} = ψ.symm '' {a ≤ ‖ζ‖ ≤ b}` is compact, so closed (T2); call `Γ_i(1)` the one with `a = b = 1`.
*`E_i(t)` is open*: `ψ` is continuous on the open source. *`core t` is compact*: `core t = closure S \ ⋃_i {x ∈ source_i | ‖ζ_x‖ > t}`. Indeed `closure S = S ∪ frontier S` and every point of the frontier has `‖ζ_x‖ = 1 > t` in some collar (`frontier_eq`); a point of `S` in `source_i` has `‖ζ_x‖ < 1` (`mem_carrier_iff`). A closed subset of a compact set.
*`exists_subset_core`*: the open sets `S \ ⋃_i {x ∈ source_i | t ≤ ‖ζ_x‖ ≤ 1}` increase with `t` and cover `S`; `IsCompact.elim_directed_cover`. (60 lines)

**1. `localize`.** We may take `0 < s`.
*One step.* Let `t* = (1+ρ_i)/2`, `N = {x ∈ source | t* < ‖ζ_x‖}`, an open neighbourhood of each point of the compact circle `Γ_i(1) ⊆ frontier S ⊆ closure S`. M03 (7) gives for each `p ∈ Γ_i(1)` a neighbourhood `U_p` and `σ_p ∈ (0,1)`; by compactness there are an open `U ⊇ Γ_i(1)` and `σ ∈ (0,1)` such that
every disc `f` of `S` with `f 0 ∈ U` has `f(ball 0 σ) ⊆ N ∩ S = E_i(t*)`. There is `t₂ ∈ (t*,1)` with `{x ∈ source | t₂ < ‖ζ_x‖ ≤ 1} ⊆ U`: the compact `{t* ≤ ‖ζ_x‖ ≤ 1} \ U` misses `Γ_i(1)`, so `‖ζ‖` has on it a maximum `< 1` (or it is empty). Put `q = 1 - t₂²`.
(1a) *If `f` is a disc of `S`, `f 0 ∈ source`, `Q(f 0) < q`, then for `‖w‖ ≤ σ/2`: `f w ∈ source`, `Q(f w) ≤ 3 Q(f 0)`.* `G(w) = ψ(f(σ w))` is holomorphic from `𝔻` to `𝔻`. By `pseudoHyperbolicExpr_map_le`, `pseudoHyperbolicExpr (G (w/σ)) (G 0) ≤ ‖w‖/σ ≤ 1/2`, and
`one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le` with `t = 1/2` gives the factor `(1+½)/(1-½) = 3`.
*Iteration.* `τ = artanh (σ/2) > 0`. Claim `P(k)`: for every disc `f` of `S` with `f 0 ∈ source`, `3^k Q(f 0) < q`, and every `w ∈ 𝔻` with `hyperbolicDist 0 w ≤ kτ`: `f w ∈ source` and `Q(f w) ≤ 3^k Q(f 0)`.
`k = 0`: `w = 0` (`hyperbolicDist_eq_zero_iff_of_mem_ball`). `k → k+1`: `w = ‖w‖ u`; let `a = tanh((k/(k+1)) artanh ‖w‖) u`. By `hyperbolicDist_radial`, `hyperbolicDist 0 a ≤ kτ`, `hyperbolicDist a w ≤ τ`. `P(k)` gives `Q(f a) ≤ 3^k Q(f 0) < q/3 < q` (from `3^{k+1}Q(f 0) < q`). The disc `f ∘ φ_a` (`φ_a = discInvolution a`) has value `f a` at `0`, and
`w = φ_a(w')`, `w' = φ_a w`, `‖w'‖ = pseudoHyperbolicExpr a w ≤ tanh τ = σ/2`. (1a) gives `Q(f w) ≤ 3 Q(f a) ≤ 3^{k+1} Q(f 0)`.
Finally `k = ⌈artanh s/τ⌉₊`, `B = 3^k`, `δ = q/3^k`. ∎ (150 lines)
*Attack.* `σ` is fixed before `s`; no circularity. `f 0 ∈ source` with `f 0 ∈ S` gives `‖ζ‖ < 1`, so `Q > 0`. Points of other ends: excluded because the conclusion says `f w ∈ source_i`.

**2. Ratio lemma.** `0 ≤ t ≤ T < s < 1` ⇒ `artanh (t/s) ≤ (1 + (1/s - 1)/(1 - T²/s²)) artanh t`.
*Proof.* `x = t/s ≥ t`. `Real.artanh_sub`: `artanh x - artanh t = artanh y`, `y = (x-t)/(1-xt) ∈ [0,x]`... use the mean value form: `artanh' u = 1/(1-u²) ≤ 1/(1-x²)` on `[t,x]`, so the difference is `≤ (x - t)/(1-x²) ≤ t (1/s - 1)/(1 - T²/s²)`, and `t ≤ artanh t`. ∎ (25 lines) For `s → 1` the factor tends to `1` (`T` fixed).

**3. `hypDensity_collar`.** Let `s = 1/(1+ε)`; `B, δ` from 1. Take `t` with `t > ρ_i`, `1 - t² < δ`, and `((1+s)/(1-s))(1-t²) < 1 - ρ_i²`. Let `x ∈ E_i(t)`.
*Lower.* `f` a disc of `S`, `f 0 = x`. `F(w) = ψ(f(s w))` is a disc of `𝔻` by 1, `F 0 = ζ_x`; so `s‖(ψ∘f)'(0)‖ = ‖F'(0)‖ ≤ 1 - ‖ζ_x‖²` (M03 (4)); `2/‖(ψ∘f)'(0)‖ ≥ s · 2/Q(x)`.
*Upper.* `f(w) = ψ.symm (φ_{ζ_x}(s w))`: for `‖w‖ < 1`, `pseudoHyperbolicExpr (φ(sw)) ζ_x < s`, so `1 - ‖φ(sw)‖² ≤ ((1+s)/(1-s)) Q(x) < 1 - ρ_i²`: the point is in the target, and in `S`. `f` is a disc of `S`, `‖(ψ∘f)'(0)‖ = s Q(x)`. So `κ ≤ (1/s) 2/Q(x)`. ∎ (60 lines)
*Global form*: near the circle `ε = 1`. On the compact `{t ≤ ‖ζ_x‖ ≤ t₁} ⊆ S`: `exists_hypDensity_bounds` (M03 (8')) with `e = ψ` bounds `κ` above and below by positive constants, and `2/Q` too. ∎ (30 lines)

**4. `hypEDist_collar`.** `T = tanh (R/2)`. Choose `s ∈ (T,1)` with `(1/s-1)/(1-T²/s²) ≤ ε` (2). `B, δ` from 1 for this `s`. `T' = tanh((1+ε)R/2)`, `D = (1+T')/(1-T')`, `D₁ = (1+s)/(1-s)`, `m = max t₀ ρ_i < 1` (and `m ≥ 0`). Choose `t ∈ (ρ_i,1)` with `(D+D₁)(1-t²) < min δ (1-m²)`. Let `x ∈ E_i(t)`.
*First part.* `d(x,y) < R`; let `c' ∈ (d(x,y), R]`, and a chain `x_j, f_j, t_j` (`j < n`) with `Σ 2 artanh t_j < c'` (M03 (1)). Claim: `x_j ∈ E_i(m)` and `hyperbolicDist ζ_{x_0} ζ_{x_j} ≤ (1+ε) Σ_{l<j} artanh t_l`. `j = 0`: clear (`t ≥ m` since `1 - t² < 1 - m²`). Step: the bound gives `pseudo ≤ T'`, so
`Q(x_j) ≤ D Q(x) < δ`; 1 applies to `f_j` and radius `s`: `F(w) = ψ(f_j(s w))` maps `𝔻` to `𝔻`. `t_j < T < s`, because `2 artanh t_j < R`; Schwarz-Pick for `0` and `t_j/s`: `hyperbolicDist ζ_{x_j} ζ_{x_{j+1}} ≤ artanh(t_j/s) ≤ (1+ε) artanh t_j`. Triangle. And then
`Q(x_{j+1}) ≤ D Q(x) < 1 - m²`. At the end `y ∈ E_i(m)`, `2 hyperbolicDist ζ_x ζ_y ≤ (1+ε)c'`; `c' → d(x,y)`.
*Second part.* `p = pseudoHyperbolicExpr ζ_x ζ < T`. `1 - ‖ζ‖² ≤ D Q(x) < 1 - m²` gives `m < ‖ζ‖`. `f(w) = ψ.symm (φ(s w))`, with `φ` a Möbius map, `φ 0 = ζ_x`, `φ p = ζ` (M03 (1)). As in 3 (with `D₁`), it is a disc of `S`; `f 0 = x`, `f (p/s) = ψ.symm ζ`, `p/s < 1`. So `d ≤ 2 artanh(p/s) ≤ (1+ε) 2 artanh p`. ∎ (150 lines)
*`hypDisc_collar`*: take the larger `t` of 4 for the radius `R` and of 4 for the radius `R' = (1+ε)R` (a larger `t` gives a smaller funnel, so both hold). For `r ≤ R`, with `R`: first part, `d < r` ⇒ `y ∈ E_i(t₀)` and `d_𝔻 ≤ (1+ε)d < (1+ε)r`; second, `d_𝔻 < r/(1+ε) ≤ R` ⇒ `d ≤ (1+ε) d_𝔻 < r`.
With `R'`, second part: `d_𝔻 < (1+ε)r ≤ R'` ⇒ `max t₀ ρ_i < ‖ζ‖`; this is the last claim. (25 lines)
*`exists_dist_ratio` (M14 N4)*: `R = 2`, `ε = min η ½`, `t₀ = 0`, `s` the largest of the finitely many `t_i`. If `d ≤ 1` the first part, and then `d_𝔻 ≤ 3/2 < 2` and the second part; if `d_𝔻 ≤ 1` the second part, and then the first.

**5. Completeness.** *`exists_isCompact_iUnion_hypDisc`.* `K ⊆ core t₀` with `t₀ > ρ_i` for all `i` (0). For each `i`, 4 with `R+1` (or `max R 1`), `ε = 1`, `t₀` gives `t_i`; `t = max_i t_i`. Let `z ∈ K`, `d(z,w) < R`. If `w ∈ E_i(t)`, then by symmetry `d(w,z) < R+1` and 4 gives `z ∈ E_i(t₀)`, contradiction. So `w ∈ core t =: K'`, compact.
So `closure (hypDisc S z R) ⊆ K' ⊆ S` is compact (M14 N3).
*`isCompact_closedBall`*: with `K = {z}` and radius `R+1`: the closed ball is `core t ∩ {w | d(z,w) ≤ R}`; `d(z,·)` is continuous on `S ⊇ core t` (M03 (9)), so it is closed in the compact `core t` (`ContinuousOn.preimage_isClosed_of_isClosed`). ∎ (50 lines)

**6. `hypEDist_funnel`.** Let `β = β(x,y)`, `R = 2`, `ε = 1`, `t₁` from 4 (`t₀ := t`). *Case `x ∈ E_i(t₁)`.* If `d < 1`: `2β ≤ 2d`, so `d ≥ β`. If `β ≤ 1/2`: `d ≤ 4β`. *Case `t < ‖ζ_x‖ ≤ t₁`*, `x` in the compact `L = {t ≤ ‖ζ‖ ≤ t₁}`. By 5 there is a compact `L' ⊆ S` with `y ∈ L'` if `d(x,y) < 1`; so `β ≤ β₀` then
(`‖ζ_y‖ ≤ t' < 1` for `y ∈ L' ∩ E_i(t)`). `exists_uniform_comparison` (M03 (8')) for `L` and `e = ψ` gives `a, A, δ > 0`, and we may take `δ ≤ 1`: `d < δ` ⇒ `d ≥ a‖ζ_x - ζ_y‖`; `‖ζ_x - ζ_y‖ < δ` ⇒ `d ≤ A‖ζ_x - ζ_y‖`. On `{‖ζ‖ ≤ t'}`: `‖ζ_x-ζ_y‖ ≤ 2β`, and `β ≤ C‖ζ_x-ζ_y‖` when both are in it.
If `d < δ` (`≤ 1`): `d ≥ (a/C)β`. If `δ ≤ d < 1`: `d ≥ (δ/β₀) β`. If `d ≥ 1` trivial. If `β ≤ δ/2`: `d ≤ 2Aβ`. Take `c` the smallest of the constants. ∎ (80 lines)
**`hypEDist_ends`.** 4 with `R = 1`, `ε = 1` at `i` and `j`: if `x ∈ E_i(t₁)` and `d(x,y) < 1`, then `y ∈ source_i`, impossible (`disjoint_collar`). The same for `y ∈ E_j(t₁)`. Otherwise `x, y` are in two disjoint compact sets, where `d` is jointly continuous (`continuousOn_hypEDist_prod`, M03 (9)) and positive (M03 (8): `d(x,y) < δ` forces `y` into any small neighbourhood of `x`): minimum `> 0`. ∎ (40 lines)

**7. `exists_uniform_discs`.** *Near the ends*: `s = 1/2`, `h(b) = ψ.symm(φ_{ζ_p}(b/2))` for `p ∈ E_i(t₁)`: a disc of `S` as in 3, injective. If `d(p,q) < r₁ ≤ 1/8`: by 4 (`ε = 1`) `pseudo(ζ_p,ζ_q) = tanh(β) ≤ β ≤ d ≤ 1/8`; `b = 2φ_{ζ_p}(ζ_q)`, `‖b‖ ≤ 2d ≤ 1/4`.
*Core*, `p ∈ core t₁` compact: cover it by finitely many compact `L_k ⊆ S ∩ e_k.source` (closed chart balls) and use `exists_uniform_comparison` (M03 (8')) on each, with the smallest `a, δ` and a common `ρ` such that `ball (e_k p) ρ ⊆ e_k(S)` for `p ∈ L_k`; `e = e_k`: `h(b) = e.symm(e p + ρ b)`, `‖b‖ = ‖e q - e p‖/ρ ≤ d/(aρ)`; `r₁ ≤ min δ (aρ/2)`. ∎ (60 lines)

**8. Areas.** *Existence*: finitely many `e_1..e_m ∈ atlas` cover `closure S`. `F_k = S ∩ e_k.source \ ⋃_{j<k} e_j.source`; `A = Σ_k ((volume.restrict (e_k '' F_k)).withDensity (κ_{e_k}² ∘ e_k.symm)).map e_k.symm`. For `e ∈ charts X`, `Y ⊆ e.target` measurable: `A(e.symm '' Y) = Σ_k ∫_{e_k(F_k ∩ e.symm '' Y)} κ_{e_k}² = Σ_k ∫_{e(F_k) ∩ Y} κ_e²`
(`lintegral_image_eq_lintegral_abs_det_fderiv_mul`, real Jacobian `= ‖derivative‖²`, `hypDensity_change`) `= ∫_{Y ∩ e(S)} κ_e²`. Measurability from M03 (6). ∎ (110 lines) So the identity of `IsHypArea` holds for all `e ∈ charts X`, in particular for `ψ`; the same argument for a given `A` with the identity on `atlas` only.
*N5*: in the coordinate `ψ` the density of `A` is `κ_S²`, and 3 compares it with `(2/(1-|ζ|²))²`: factor `(1+ε)^{±2}` near the circle, `k^{±2}` on `E_i(t)`; for `area_collar_ratio` take `(1+ε)² ≤ 1+η`. (30 lines)
The part of N5 about `μ` (`c₁A ≤ μ ≤ C₁A`, `c₁A_D ≤ push i s₀ μ ≤ C₁A_D`): the change of charts for `μ` is M08 E3'; together with `area_collar` it gives the claim with constants `c/B`, `CB`. Not repeated here.
*`area_hypDisc`.* The area of a disc of radius `a` in `𝔻` is `4π sinh²(a/2)` (M13, or `AnalysisToolkit.Disc.Area`). For `z ∈ E_i(t₁)`, 4 with `R = max a 1`, `ε = 1`: `A(D(z,a)) ≤ 4 · 4π sinh²(a)` and `≥ ¼ · 4π sinh²(a/4)`, and `≤ C a²` for `a ≤ 1`. For `z` in the compact `core t₁`: `D(z,a)` lies in a compact `K' ⊆ S` (5), with `A(K') < ∞`
(density bounded on compact subsets of charts, `exists_hypDensity_bounds`; `core t₁` is covered by finitely many compact `L_k` as in 7, and `δ', A', a₀` come from `exists_uniform_comparison` on each); it contains `e.symm '' ball (e z) (min(a,δ')/A')`, whose area is `≥ c`; for `ρ < δ`, `D(z,ρ) ⊆ {‖e·-e z‖ ≤ ρ/a₀}`, area `≤ Cρ²`; for `δ ≤ ρ ≤ 1`, `≤ A(K')ρ²/δ²`. ∎ (90 lines)

## Needs of M14 and M16
N3 (compactness), N4, N5, N6: provided in the form asked. The ratio in N4 and N5 tends to 1, not only comparability; both are uniform in the point.

## What M14 proves itself
The comparison of large distances `(1-η)d_𝔻 - C ≤ d_S ≤ (1+η)d_𝔻 + C` is M14 A2; it needs only 4 (as N4) and M03 (10).

## Size and risks
60+150+25+90+175+50+110+55+240 = **955 lines**. Risks: (a) `localize` is the heart; its proof has been checked line by line on paper, but not compiled. (b) M08, M09, M14 use 4 and 6 in the forms of the interface above. (c) 8 is measure bookkeeping; `exists_isHypArea` is only needed if M14 does not take `A` as `∃`.
No unproved step.
