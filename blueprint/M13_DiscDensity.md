# M13 DiscDensity: the density theorems in the disc

Status words: **[P]** proved here on paper, step by step; **[P/std]** a standard fact, proof indicated, not written in full; **[N]** needed from another module; **[E]** only expected.
Statements marked (sk) typecheck, with `sorry`, in `scratch/bpC_M13.lean` or `bpC_M13b.lean`. Constants marked (num) were also checked numerically.
Revised after `reviews/rv3_densities.md` (F3, F4, F5, F8, F9, F10).

## Purpose
The paper quotes the disc theorems from [1, 9] and [14]. No finished project has them in sup norm for continuous weights. This module proves them, for `Δφ` comparable to the hyperbolic area:
- interpolating iff separated and `D⁺ < 1`;
- sampling iff it contains a separated sequence with `D⁻ > 1`.

The interpolation half is done **for all `p ∈ [1,∞]` at once**: the proof is the same and it gives the disc part of Theorem 16 (M16). Sampling only for `p = ∞`.

### Choice of proof (the paper gives none)
| Part | Method | Origin |
|---|---|---|
| interpolation, sufficient | average weight and points with the *same* kernel; a holomorphic `F` with zeros `Λ`; `∂̄` | Berndtsson and Ortega-Cerdà [1]; here `F` replaces the singular weight, so the `∂̄` theorem for continuous weights is enough |
| interpolation, necessary | move the points a distance `η` towards `z`; Jensen | [9], Beurling |
| sampling, sufficient | Jensen on one large disc after a finite Lagrange correction; **no weak limits** | new, elementary |
| sampling, necessary | `f` on a disc with `|f| = e^{φ+M}`; cut-off at the maximum of `M`; `∂̄`; move the points away from `z` | HANDOVER_w2 step 4 |

Strictness comes from moving the points: `g` changes by a factor `1 ± cη`, uniformly. Beurling's weak limits are not needed.
From M07 only **one** thing is used: the `∂̄` estimate with uniform constants (N1). The multiplier theorem is not used.

## Imports
`FiniteRiemannSurfaces.Defs`, `Norms.lean` (the abstract norms and I1; section `Norms.lean` of M10), M03 (disc metric), M04 (`areaDisc`), M05 (Green function of a disc), M07 (`Disc/Dbar.lean`: `dbarEstimate` and the definitions below), `TauCeti.Analysis.Complex.{PrescribedZeros, JensenFormula, Conformal.Laplacian, Conformal.Hyperbolic.Triangle, Conformal.Poincare.Ball}`. The `.olean` files of these five exist in the store.
All files of the project, the vendored `OrtegaCerdaMultipliers` included, are modules: `module`, `public import`. Part A uses neither M07 nor `Norms`; M14 needs only Part A, so a file `DiscDensity/Kernel.lean` for Part A shortens its imports.

## Notation and definitions (sk)
Curvature -1. The library has `hyperbolicDist = artanh ρ` and `hyperbolicArea = dm/(1-|z|²)²` (curvature -4), hence the factors 2 and 4.
**Imported, not defined here:** `areaDisc = 4 • hyperbolicArea` (M04); `𝔻 = ball 0 1`, `IsDW c C φ μ` (fields `weight : IsSubharmonicWeight 𝔻 φ μ`, `lower : c • areaDisc ≤ μ`, `upper : μ ≤ C • areaDisc`), `dm1 = dm/(1-|z|²)` on `𝔻`, `wt φ f z = f z * e^{-φ z}` and `DbarEstimate` (M07, file `Disc/Dbar.lean`, namespace `FRS.Disc`). The skeletons contain copies.
```lean
namespace FRS.Disc
noncomputable def dd (z w : ℂ) : ℝ := 2 * TauCeti.hyperbolicDist z w
noncomputable def gR (R d : ℝ) : ℝ := max 0 (Real.log (Real.tanh (R/2)) - Real.log (Real.tanh (d/2)))
noncomputable def kap (R : ℝ) (z w : ℂ) : ℝ := if 1/2 < dd z w then gR R (dd z w) else 0
noncomputable def discSum (R : ℝ) (Λ : Set ℂ) (z : ℂ) : ℝ≥0∞ := ∑' l : Λ, ENNReal.ofReal (kap R z l)
noncomputable def discMass (R : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  (∫⁻ w in 𝔻, ENNReal.ofReal (kap R z w) ∂μ) / ENNReal.ofReal (2 * Real.pi)
noncomputable def cnt1 (Λ : Set ℂ) : Measure ℂ :=
  (Measure.count.restrict Λ).withDensity fun z ↦ ENNReal.ofReal (1-‖z‖^2)
def MemP (p : ℝ≥0∞) (φ) (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f 𝔻 ∧ eLpNorm (wt φ f) p dm1 < ∞
def IsInterpWith (p) (φ) (Λ : Set ℂ) (K : ℝ≥0) : Prop := ∀ v, eLpNorm (wt φ v) p (cnt1 Λ) < ∞ →
  ∃ f, MemP p φ f ∧ (∀ l ∈ Λ, f l = v l) ∧ eLpNorm (wt φ f) p dm1 ≤ K * eLpNorm (wt φ v) p (cnt1 Λ)
-- constant `K`, sup norms of `Defs`; no hypothesis on `Λ`
def IsInterpSup (φ : ℂ → ℝ) (Λ : Set ℂ) (K : ℝ≥0) : Prop := ∀ v : ℂ → ℂ, supNorm Λ φ v < ∞ →
  ∃ f, DifferentiableOn ℂ f 𝔻 ∧ (∀ l ∈ Λ, f l = v l) ∧ supNorm 𝔻 φ f ≤ K * supNorm Λ φ v
def Sep (δ : ℝ) (Λ : Set ℂ) : Prop := Λ ⊆ 𝔻 ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dd a b
```
On paper: `ν = μ/2π`, `h(d) = -log tanh(d/2)`, `t_R = tanh(R/2)`, `N_R(z) = discSum`, `F_R(z) = discMass`, `Φ_R(z) = ∫ gR R (dd z w) dν(w)` (no cut at 1/2), `φ_a(z) = (a-z)/(1-āz)` = `discInvolution a`.
`p = ∞`: `dm1` has the null sets of `dm` on `𝔻` and `cnt1 Λ` charges every point of `Λ ⊆ 𝔻`, so both norms are the suprema of the paper: for `dm1` if `f` is continuous, for `cnt1 Λ` if `Λ` is **countable**. In this Mathlib `eLpNorm f p μ = ∞` when `f` is not a.e. strongly measurable, so this needs a proof (`eLpNorm_top_dm1`, `eLpNorm_top_cnt1` below).

## Interface
```lean
theorem interp_of_discSum_le (c C : ℝ≥0) (hc : 0 < c) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
  ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ K : ℝ≥0, ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
    (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) → ∀ p, 1 ≤ p → IsInterpWith p φ Λ K   -- (sk)
theorem discSum_le_of_interp (c C : ℝ≥0) (hc : 0 < c) (hδ : 0 < δ) (K : ℝ≥0) : ∃ η B : ℝ, 0 < η ∧
  ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p, 1 ≤ p → IsInterpWith p φ Λ K → ∀ z ∈ 𝔻, ∀ R > 1,
    ENNReal.ofReal (1 + η) * discSum R Λ z ≤ discMass R μ z + ENNReal.ofReal B                                -- (sk)
theorem disc_interpWith_iff (hc : 0 < c) (h : IsDW c C φ μ) (hδ : 0 < δ) (hΛ : Sep δ Λ) (hp : 1 ≤ p) :
  (∃ K, IsInterpWith p φ Λ K) ↔ FRS.upperDensity 𝔻 μ Λ < 1                                                   -- (sk); for M16
theorem disc_interpolating_iff (hΛ : Λ ⊆ 𝔻) (hw : IsWeight 𝔻 φ μ) (hb : HasBoundedLaplacian 𝔻 μ) :
  IsInterpolating 𝔻 φ Λ ↔ IsUniformlySeparated 𝔻 Λ ∧ FRS.upperDensity 𝔻 μ Λ < 1                              -- (sk)
theorem disc_sampling_iff (hE : E ⊆ 𝔻) (hw) (hb) :
  IsSampling 𝔻 φ E ↔ ∃ Λ ⊆ E, IsUniformlySeparated 𝔻 Λ ∧ 1 < FRS.lowerDensity 𝔻 μ Λ                         -- (sk)
```
The hypothesis is interpolation **with a constant**. The passage from interpolation to a constant is I1 of M11: for the sup norm it is D1 here; for `p < ∞` it is P3 of M16 (from `isWeightedNorm_lpNorm` and `isDataNorm_eLpNorm` of `LpNorm.lean`), the only place that uses it. M13 does not import `LpNorm.lean`, which imports M13 (D2).
Also exported: Part A (kernel, areas, packing), D2 in local form (`D2_value`, `D2_sum`: for `HasPP` in `LpNorm.lean`), `lipschitz_wt` (E1), `cutoffDisc` (E3), `greenRep` and `jensen_weight` (B1, B2), `weight_comp_discInvolution` (N2).

## Needs
- **N1 (M07, its D3)** `theorem dbarEstimate : DbarEstimate` (sk): for `0 < c`, `C` there is `B` such that for every `(φ, μ)` with `IsDW c C φ μ` and measurable `f` whose right side is finite for some `p`, there is `u` with `IsWeakDbarSol 𝔻 u f` and, for **every** `p ∈ [1,∞]`, `‖u e^{-φ}‖_{L^p(dm1)} ≤ B ‖f (1-|z|²) e^{-φ}‖_{L^p(dm1)}`.
  **[proved in Lean]**, standard axioms only: M07, D3.
  For Theorem 1 the statement `dbar_sup_disc` of M07 would be enough: the data are smooth in C8 (`∂̄u₀/F`, zero near `Λ`) and in E5 (`f_t ∂̄X`, compact support); C8 step 6 and E5 step 4 are then simpler.
- **N1' (`Norms.lean`)** The exact statements used here, with the names of the section `Norms.lean` of M10 (`X` a surface, `V Λ : Set X`, `m` a measure):
```lean
theorem isWeightedNorm_supNorm (hV : IsOpen V) (hφ : ContinuousOn φ V) : IsWeightedNorm V (supNorm V φ)
theorem isDataNorm_supNorm (Λ : Set X) (φ : X → ℝ) : IsDataNorm Λ (supNorm Λ φ)                                   -- no hypothesis on Λ
theorem isInterpN_supNorm_iff (hΛ : Λ ⊆ V) : IsInterpN V (supNorm V φ) Λ (supNorm Λ φ) ↔ IsInterpolating V φ Λ
theorem IsInterpN.exists_const [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] (hV : IsOpen V) (hN : IsWeightedNorm V N) (hD : IsDataNorm Λ₀ D) (h₀ : Λ ⊆ Λ₀) (hΛ : Λ ⊆ V)      -- I1, with V = 𝔻, Λ₀ = Λ
  (h : IsInterpN V N Λ D) : ∃ K : ℝ≥0, ∀ v : X → ℂ, D (Λ.indicator v) < ⊤ →
    ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ (∀ l ∈ Λ, f l = v l) ∧ N (V.indicator f) ≤ K * D (Λ.indicator v)
-- the next three are proved in Lean (`scratch/bpB_Skeleton.lean`)
theorem aestronglyMeasurable_of_countable (hΛ : Λ.Countable) (hm : m Λᶜ = 0) (v : α → ℂ) : AEStronglyMeasurable v m    -- `[MeasurableSingletonClass α]`
theorem eLpNorm_top_eq_supNorm_of_countable (hΛ : Λ.Countable) (hm : m Λᶜ = 0) (hpos : ∀ l ∈ Λ, m {l} ≠ 0) (v : X → ℂ) :
  eLpNorm (fun x ↦ v x * ((Real.exp (-φ x) : ℝ) : ℂ)) ∞ m = supNorm Λ φ v
theorem eLpNorm_top_eq_supNorm_of_isOpen (hV : IsOpen V) (hφ : ContinuousOn φ V) (hm : m Vᶜ = 0) (hpos : ∀ U ⊆ V, IsOpen U → U.Nonempty → m U ≠ 0)
  {f : X → ℂ} (hf : ContinuousOn f V) : eLpNorm (fun x ↦ f x * ((Real.exp (-φ x) : ℝ) : ℂ)) ∞ m = supNorm V φ f
```
  Side conditions here: `cnt1 Λ Λᶜ = 0`, `cnt1 Λ {l} = ofReal (1-|l|²) ≠ 0` for `l ∈ Λ ⊆ 𝔻`; `dm1 𝔻ᶜ = 0`, `dm1 U ≠ 0` for `U ⊆ 𝔻` open, not empty (`withDensity` of a positive function). 15 lines.
- **N2 (M08, E1)** pull-back of a weight by a biholomorphic map `ψ : Ω' → Ω` of plane open sets: `IsSubharmonicWeight Ω φ μ → IsSubharmonicWeight Ω' (φ ∘ ψ) ((μ.restrict Ω).map ψ⁻¹)`. Used with `ψ = φ_a`. Proof: `∫ φ(ψ z) Δχ(z) dm = ∫ φ Δ(χ∘ψ⁻¹) dm` by `laplacian_comp_eq_norm_deriv_sq_smul` and the change of variables. Consequence: `IsDW c C` is invariant under `φ_a`, by `lintegral_hyperbolicArea_comp_discInvolution`.
- **N3 (M03, M05)** in the disc, `X = ℂ`: `hypEDist 𝔻 z w = ofReal (dd z w)`; `hypDensity 𝔻 (refl) ζ = ofReal (2/(1-|ζ|²))`; for `z, w ∈ 𝔻`, `w ≠ z`, `r > 0`: `green (hypDisc 𝔻 z r) z w = gR r (dd z w)` (`green_chart_disc` of M05 inside the disc, `green_eq_zero` outside). For `‖w‖ ≥ 1` `dd` is junk; it is never used there.
  With these, `IsWeight 𝔻 φ μ ∧ HasBoundedLaplacian 𝔻 μ → ∃ c C, 0 < c ∧ IsDW c C φ μ` (`atlas ℂ ℂ` has one chart).

---
# Part A. Kernel, areas, packing (about 350 lines)

**A1 [P] (num).** For `d > 0`: `h' = -1/sinh d`, `h` is convex and decreasing, and `h(d) ≤ 2/sinh d`.
*Proof.* `-log x ≤ 1/x - 1` with `x = tanh(d/2)` gives `h(d) ≤ coth(d/2) - 1`. And `(coth(d/2) - 1) sinh d = 2 cosh(d/2)(cosh(d/2) - sinh(d/2)) = 2 cosh(d/2) e^{-d/2} = 1 + e^{-d} ≤ 2`. `h'' = cosh d/sinh² d > 0`. ∎

**A2 [P] (num) (points moved towards the centre).** `d > 1/2`, `0 < η ≤ 1/4`: `(1 + η/2) gR R d ≤ gR R (d-η)`.
*Proof.* If `d ≥ R` the left side is 0. If `d < R`: convexity (tangent at `d`) gives `h(d-η) - h(d) ≥ η/sinh d ≥ (η/2) h(d) ≥ (η/2) gR R d`. ∎

**A3 [P] (num) (points moved away).** `d > 1/2`, `0 < η ≤ 1`: `gR R (d+η) ≤ (1 - η/9) gR R d`.
*Proof.* If `d + η ≥ R` the left side is 0 and the right side is `≥ 0`. Otherwise `h(d) - h(d+η) ≥ η/sinh(d+η)` (tangent at `d+η`). `sinh(d+η)/sinh d = cosh η + coth d sinh η ≤ cosh 1 + coth(1/2) sinh 1 < 4.1`. So the decrease is `≥ η/(4.1 sinh d) ≥ (η/8.2) h(d) ≥ (η/9) gR R d`. ∎

**A4 [P] (num).** `∫ gR R (dd z w) dA(w) = 4π log cosh(R/2)`. With `c₀ = ∫_{d ≤ 1/2} h(d(z,w)) dA(w)`, `c₀ ≤ 2`. Hence `4π log cosh(R/2) - 2 ≤ ∫ kap R z w dA(w) =: a_R ≤ 4π log cosh(R/2)`, and
`∫ (gR (R+1) - gR R)(dd z w) dA(w) = 4π log (cosh((R+1)/2)/cosh(R/2)) ≤ 2π`.
*Proof.* Invariance reduces to `z = 0`. In the variable `x = |w|²`, `dA` becomes `4π dx/(1-x)²` (`map_norm_sub_sq_volume`), with primitive `4πx/(1-x)`. Integrate by parts `∫₀^{t²} ½ log(t²/x) 4π dx/(1-x)² = ∫₀^{t²} 2π dx/(1-x) = 2π log 1/(1-t²)`. ∎

**A5 [P].** `R ≥ 1`, `z ∈ 𝔻`, `μ` **any** measure.
(`A5_upper`) If `μ ≤ C • areaDisc`: `F_R(z) ≤ (C/2π) a_R ≤ CR`; `0 ≤ Φ_R(z) - F_R(z) ≤ C/π`; `0 ≤ Φ_{R+1}(z) - Φ_R(z) ≤ C`, `0 ≤ F_{R+1}(z) - F_R(z) ≤ C` (stated with `2C`).
(`A5_lower`) If `c • areaDisc.restrict {w | dd z w < R} ≤ μ`: `F_R(z) ≥ (c/2π) a_R ≥ c(R-2)`.
*Proof.* `kap R z` vanishes where `dd z w ≥ R`. Then A4: `a_R ≤ 4π log cosh(R/2) ≤ 2πR`, `a_R ≥ 4π log cosh(R/2) - 2 ≥ 2πR - 4π log 2 - 2`, and `2 log 2 + 1/π < 2`. ∎
For `IsDW c C φ μ` both apply (`A5`, proved in the skeleton from the two parts): `F_R(z) → ∞` uniformly in `z`. M14 applies them to `push i s₀ μ`, which is 0 on `{‖ζ‖ ≤ s₀}`, for `z` near the circle.

**A6 [P] (packing).** `Sep δ Λ` implies `#(Λ ∩ {w | dd z w < R}) ≤ P(δ,R) := sinh²((R+δ/2)/2)/sinh²(δ/4)` for `z ∈ 𝔻`.
*Proof.* The discs of radius `δ/2` around the points are disjoint, lie in the disc of radius `R + δ/2`, and `A(D(z,r)) = 4π sinh²(r/2)`. Use `hyperbolicArea_setOf_hyperbolicDist_lt`, `pairwiseDisjoint_dBall`, `encard_mul_le_measure`. ∎
So `Λ` is countable, finite in compact subsets of `𝔻`, and closed and discrete in `𝔻`.

---
# Part B. Green representation and Jensen for a weight (about 350 lines)

For `0 < t < 1`, `D_t = ball 0 t`, put `G_t(z,w) = log (‖t² - w̄ z‖/(t ‖z - w‖)) ≥ 0` for `z, w ∈ D_t`.

**B1 [P] `greenRep`.** `IsSubharmonicWeight 𝔻 φ μ`, `μ ≤ C•areaDisc`, `0 < t < 1`. There is `H` holomorphic on `D_t` with, for **every** `z ∈ D_t`,
`Re H(z) = φ(z) + (2π)⁻¹ ∫_{D_t} G_t(z,w) dμ(w)`.
*Proof.*
1. `μ(D_t) < ∞`: `D_t` is in a compact subset of `𝔻` (`IsSubharmonicWeight.measure_lt_top`).
2. `IsSubharmonicWeight.exists_harmonicOnNhd_sub_ae_eq` with `a = 0`, `R = t`: `φ = H₀ + (2π)⁻¹ ∫_{D_t} log(‖z-w‖/2t) dμ(w)` a.e. on `D_t`, `H₀` harmonic.
3. Adding `(2π)⁻¹∫ G_t dμ`, the terms `log ‖z-w‖` cancel: a.e. on `D_t`, `φ + (2π)⁻¹∫G_t dμ = H₀ + J`, `J(z) = (2π)⁻¹ ∫_{D_t} log(‖t² - w̄z‖/(2t²)) dμ(w)`.
4. `J` is the real part of `(2π)⁻¹∫ [Log(1 - w̄z/t²) - log 2] dμ(w)`. Here `|w̄z/t²| < 1`, so the principal branch is holomorphic in `z`, and it is bounded for `z` in a compact subset of `D_t`. Hence the integral is holomorphic (differentiation under the integral, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
5. Everywhere, not only a.e.: both sides are continuous on `D_t`. For the potential: `μ = ρ dm` on `D_t` with `0 ≤ ρ ≤ 4C/(1-t²)²` (`μ ≤ C•areaDisc`, Radon-Nikodym), so `∫_{D_t} log ‖z-w‖ dμ(w)` is, for `z ∈ D_t`, the convolution of the integrable function `log‖·‖ 1_{‖·‖≤2}` with the bounded function `ρ1_{D_t}`; `BddAbove.continuous_convolution_right_of_integrable` needs one of them continuous, so approximate the kernel by `max(log‖·‖, -n) 1_{‖·‖ ≤ 2}` cut off continuously, with uniform convergence `≤ sup ρ ∫(log + n)⁻`.
6. `HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` gives `H`. ∎

**B2 [P] `jensen_weight`.** For `0 < s < 1`: `circleAverage φ 0 s - φ 0 = (2π)⁻¹ ∫_{|w|<s} log(s/‖w‖) dμ(w)`, that is `Φ_R(0)` for `s = t_R`.
*Proof.* Take `t ∈ (s,1)` in B1. `circleAverage (Re H) 0 s = Re H(0)` (`HarmonicOnNhd.circleAverage_eq`). By Fubini (`G_t ≥ 0`; `sup_w circleAverage |G_t(·,w)| < ∞`) `circleAverage (∫G_t(·,w)dμ) 0 s = ∫ log(t/max(s,‖w‖)) dμ(w)`:
`circleAverage (log‖· - w‖) 0 s = log max(s,‖w‖)` from `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`, and `z ↦ log‖t² - w̄z‖` is harmonic near the closed disc of radius `s`, with value `log t²` at 0. At the centre `∫G_t(0,w)dμ = ∫log(t/‖w‖)dμ`. Subtract. ∎

**B3 [P] (num) (torsion).** For `ζ ∈ D_t`, `t = t_R`: `∫_{D_t} G_t(ζ,w) dA(w) = 4π log(cosh(R/2)/cosh(dd 0 ζ/2)) ≤ 2π (R - dd 0 ζ)`.
*Proof.* Polar coordinates in `w`, and the average of `G_t(ζ,·)` over `|w| = s` is `log(t/max(s,|ζ|))` (same computation as in B2, `G_t` is symmetric). As in A4, `∫ = ∫_{|ζ|²}^{t²} 2π dx/(1-x) = 2π log((1-|ζ|²)/(1-t²))`, and `1-|ζ|² = cosh^{-2}(d/2)`. Last step: `cosh a/cosh b ≤ e^{a-b}` for `a ≥ b ≥ 0`. ∎

**B4 [P] (Jensen for `f`).** `f` holomorphic near `closedBall 0 s`, `f(0) ≠ 0`, `Z ⊆ ball 0 s` finite, `f = 0` on `Z`: `log‖f 0‖ + Σ_{a∈Z} log(s/‖a‖) ≤ circleAverage (log‖f‖) 0 s`.
*Proof.* `AnalyticOnNhd.circleAverage_log_norm`: all the terms of the finsum are `≥ 0`, and the divisor is `≥ 1` on `Z`. ∎

---
# Part C. Interpolation, sufficiency (about 1100 lines)

**C1 [P] (smooth kernel).** For `R ≥ 2`, `θ ∈ (0,1]` there is `q : ℝ → ℝ`, smooth, `q ≥ 0`, `q = 0` on `(-∞,x₀]`, `x₀ = tanh²(1/8)`, `q = 0` on `[b,∞)`, `b = tanh²((R+1)/2)`, such that with `x = tanh²(d/2)`:
(i) `gR R d ≤ q(x) ≤ gR R d + 2θ` for `d ≥ 1/2`; (ii) `q(x) ≤ h(1/2) + 2 ≤ 4` for `d ≤ 1/2`.
*Proof.* `Q(x) = max 0 (log t_R - ½ log max(x,x₁))`, `x₁ = tanh²(1/4)`, is uniformly continuous on `ℝ` and equals `gR R d` for `d ≥ 1/2`. `UniformContinuous.exists_contDiff_dist_le` gives smooth `g`, `|g-Q| < θ`.
Put `q(x) = (g(x)+θ) · smoothTransition((x-x₀)/(x₁-x₀)) · smoothCutoff (t_R²) b x`. For `x₁ ≤ x ≤ t_R²` both factors are 1 and `q = g+θ ∈ [Q, Q+2θ]`. For `x ≥ t_R²`, `Q = 0` and `0 ≤ q ≤ 2θ`. For `x ≤ x₁`, `0 ≤ q ≤ Q + 2θ ≤ h(1/2) + 2`. ∎

**C2 [P].** Let `S_q(z) = Σ_{λ∈Λ} q(ρ(z,λ)²)`, `M_q(z) = ∫ q(ρ(z,w)²) dν(w)`. Let `0 < ε < 1` (in C8 and Part F replace `ε` by `min ε (1/2)`: the hypothesis is weaker). Given `c, C, δ, ε` there is `R₀` such that for `R ≥ R₀`, with `θ = 1/(2 max(1, P(δ,R+1)))`: if `N_R ≤ (1-ε)F_R` on `𝔻` then `S_q ≤ (1-ε/2) M_q` on `𝔻`.
*Proof.* By C1, `M_q ≥ F_R`. `S_q ≤ N_R + 2θ P(δ,R+1) + 4 P(δ,1) ≤ N_R + C₂`, `C₂ = 1 + 4P(δ,1)`. So `S_q ≤ (1-ε)F_R + C₂ ≤ (1-ε/2)F_R ≤ (1-ε/2)M_q` as soon as `(ε/2)F_R ≥ C₂`; by A5 this holds if `(ε/2)(c/2π)a_R ≥ C₂`, which fixes `R₀`. From here `R`, `q` are fixed; all constants depend on `c, C, δ, ε, R`. ∎

**C3 [P] (profile and potential).** `a = ∫ q(|w|²) dA(w) > 0`, `prof(x) = 4π q(x)/((1-x)² a)` for `x < 1`, 0 for `x ≥ b`. Then `IsRadialProfile prof b`: it is 0 near 0 (this is why `q` vanishes near 0) and `∫₀^b prof = 1` by the change of variable of A4.
Let `G = radialPotential prof b`. `0 ≤ G` off 0 (`radialPotential_nonneg`), `G = 0` for `|w|² ≥ b`, and `G(w) ≤ (2π)⁻¹ log(√b/|w|)`, since `regularizedNegLog ≥ -log b`.

**C4 [P] (transport).** For `w ∈ 𝔻` and `χ` smooth, compactly supported in `𝔻`: `∫ G(φ_w(z)) Δχ(z) dm(z) = ∫ K(z,w) χ(z) dm(z) - χ(w)`, `K(z,w) = 4 q(ρ(z,w)²)/(a (1-|z|²)²)`.
*Proof.* `-4π G(φ_w(z)) = 2 log ρ(w,z) + r(ρ(w,z)²)`, `r = regularizedNegLog prof b`, off `z = w`. First term: `integral_log_pseudoHyperbolicExpr_mul_laplacian`. The second is smooth on `𝔻`: `integral_mul_laplacian_eq_integral_laplacian_mul`, `laplacian_comp_eq_norm_deriv_sq_smul`, `IsRadialProfile.laplacian_regularizedNegLog_norm_sub_sq` (with `ζ = 0`): its Laplacian is `-4π radialKernel prof (φ_w z) |φ_w'(z)|²`. With `|φ_w'| = (1-|φ_w|²)/(1-|z|²)` (`norm_deriv_discInvolution`) the kernel is `K`. ∎

**C5 [P] (`V`).** `V(z) = ∫ G(φ_w(z)) dμ(w)`. Then `0 ≤ V ≤ C₅` on `𝔻`; `V` is continuous on `𝔻`; for test functions `χ`, `∫ V Δχ dm = ∫χ(z) (∫K(z,w)dμ(w)) dm(z) - ∫χ dμ`.
*Proof.* Bound: `|φ_w(z)| = ρ(z,w)` and C3 give `V ≤ (C/2π)∫gR (R+1) dA = 2C log cosh((R+1)/2)`. Weak equation: Fubini, with `∫∫ G|Δχ| dm dμ ≤ C₅ ∫|Δχ|`, and C4.
Continuity: `V(z) = ∫ φ(φ_z(w)) radialKernel prof (w) dm(w) - φ(z)`: apply `IsSubharmonicWeight.integral_radialKernel_mul_sub` at the centre 0 to the weight `(φ∘φ_z, φ_z*μ)` (N2; `closedBall 0 √b ⊆ 𝔻`). The integral is continuous in `z` by dominated convergence (`w` stays in the disc of radius `√b`, `φ` is continuous). ∎

**C6 [P] (the function `F` and the weight `τ₁`).** There are `F` holomorphic on `𝔻`, zero exactly on `Λ`, with simple zeros, and `(τ₁, ω)` with `IsDW (εc/2) C τ₁ ω`, and `C₆ ≥ 0`, `s₀ := δ/8`:
(a) `|F(z)| ≤ C₆ e^{φ(z)-τ₁(z)}` on `𝔻`; (b) `|F(z)| ≥ C₆⁻¹ e^{φ(z)-τ₁(z)}` if `dd z λ ≥ s₀` for all `λ ∈ Λ`.
*Proof.*
1. `F`: `TauCeti.exists_holomorphic_with_zero_orders` for the indicator of `Λ` (locally finite by A6).
2. On `𝔻∖Λ` let `τ = φ + V - 2πΣ_λ G(φ_λ(·))` (locally finite sum: `G(φ_λ(z)) ≠ 0` only if `dd z λ < R+1`) and `τ₁ = τ - log|F|`.
3. Extension. Near `z₀ ∈ 𝔻` only a finite set `L` of `λ` counts and `-2πΣ_L G(φ_λ) = Σ_L [log|φ_λ| + ½ r(|φ_λ|²)]`. The quotient `(Π_L φ_λ)/F` has a removable singularity at each `λ` and extends to a holomorphic function without zeros near `z₀` (all the zeros are simple and cancel). So `τ₁ = φ + V + ½Σ_L r(|φ_λ|²) + log|(Π_Lφ_λ)/F|` extends continuously. Define `τ₁` on `Λ` as the limit.
4. Laplacian. By C5, C4 and `isWeakLogModulus_log_norm`, for test `χ`:
 `∫τ₁Δχ = ∫χdμ + [∫χ∫K dμ dm - ∫χdμ] - 2πΣ[∫K(·,λ)χ - χ(λ)] - 2πΣχ(λ) = ∫ χ(z) [∫K(z,w)dμ(w) - 2πΣ_λK(z,λ)] dm(z)`. All the point masses cancel.
 So `ω = (2π/a)(M_q - S_q) dA`. By C2, `M_q - S_q ≥ (ε/2)M_q ≥ (ε/2)(c/2π)a`, so `ω ≥ (εc/2)dA`. Also `M_q - S_q ≤ M_q ≤ (C/2π)a`, so `ω ≤ C dA`.
5. (a), (b): `|F|e^{τ₁} = e^{τ}` off `Λ`. `τ ≤ φ + C₅`, as `G ≥ 0`. If `dd z λ ≥ s₀` for all `λ`: at most `P(δ,R+1)` terms, each `2πG ≤ h(s₀)`, so `τ ≥ φ - P(δ,R+1)h(s₀)`. ∎

**C7 [P] (local phases).** There is `C₇ = C₇(C)` such that for every `a ∈ 𝔻` there is `H_a` holomorphic on `D(a) = {dd z a < 1}` with `|Re H_a - φ| ≤ C₇` there.
*Proof.* By N2 take `a = 0`; `D(0) = ball 0 tanh(1/2)`, where `μ ≤ M•volume`, `M = 4C/(1-tanh²(1/2))²`. Use `exists_differentiableOn_re_approx_of_le_smul`. ∎

**C8 [P] Theorem `interp_of_discSum_le`.**
*Proof.* We may take `δ ≤ 1` (`Sep` is monotone). Let `v` be data with finite norm `N`; `Σ'` below is locally finite.
1. `u₀ = Σ_λ X_λ(z) v_λ e^{H_λ(z)-H_λ(λ)}`, `X_λ(z) = X(ρ(z,λ)²)`, `X` smooth, 1 for `d ≤ δ/8`, 0 for `d ≥ δ/4`. The supports `D(λ,δ/4)` are disjoint. `u₀` is smooth, `u₀(λ) = v_λ`, and `∂̄u₀ = 0` where `d(z,λ) < δ/8`.
2. Pointwise, `|u₀|e^{-φ}` and `(1-|z|²)|∂̄u₀|e^{-φ}` are `≤ C₈ Σ_λ 1_{D(λ,δ/4)}(z)|v_λ|e^{-φ(λ)}`, because `|Re H_λ - φ| ≤ C₇` twice and `(1-|z|²)|∂̄X_λ| ≤ C(δ)` by invariance.
3. Hence for every `p`, both `L^p(dm1)` norms are `≤ C₈' N`: for `p < ∞` the discs are disjoint and `dm1(D(λ,δ/4)) ≤ C(1-|λ|²)` (`one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le`, area of `D(λ,δ/4)`); for `p = ∞` it is the supremum.
4. `g = ∂̄u₀/F` (0 where `∂̄u₀ = 0`): on its support all `λ` are at distance `≥ δ/8`, so by C6(b) `(1-|z|²)|g|e^{-τ₁} ≤ C₆(1-|z|²)|∂̄u₀|e^{-φ}`. N1 for `(τ₁, ω)`, constants `(εc/2, C)`: `w` with `∂̄w = g` weakly, `‖we^{-τ₁}‖_p ≤ B C₆ C₈' N`.
5. `f₀ = u₀ - Fw`: `∂̄f₀ = 0` weakly (`IsWeakDbarSol.mul_of_differentiableOn`), so `f₀ = f` a.e., `f` holomorphic (`IsWeakDbarSol.exists_differentiableOn_ae_eq`). By C6(a) `|Fw|e^{-φ} ≤ C₆|w|e^{-τ₁}`. So `‖fe^{-φ}‖_p ≤ K N`, `K` independent of `p`.
6. Values. On `U = D(λ,δ/8)`, `g = 0`, so `w = w̃` a.e., `w̃` holomorphic on `U`, and `f = u₀ - Fw̃` a.e. on `U`, hence everywhere there by continuity. At `λ`: `f(λ) = u₀(λ) - 0 = v_λ`. ∎

**C9 [P] Corollary (peak functions).** There is `K₁(c,C)` such that for all `p`, `z ∈ 𝔻`, `(φ,μ)` with `IsDW c C`, some `f₀` has `f₀(z) = e^{φ(z)}(1-|z|²)^{-1/p}` and `‖f₀e^{-φ}‖_p ≤ K₁`.
*Proof.* `Λ = {z}`, `δ = 1`, `ε = 1/2`: `N_R ≤ h(1/2) ≤ 2 ≤ ½F_R` for `R` large by A5. ∎

---
# Part D. Interpolation, necessity (about 710 lines)

**D1 [P, given I1] (constant of interpolation, sup norm).** `φ` continuous on `𝔻`, `Λ ⊆ 𝔻` **arbitrary**: `IsInterpolating 𝔻 φ Λ → ∃ K, IsInterpSup φ Λ K`.
*Proof.* `isInterpN_supNorm_iff`, then `IsInterpN.exists_const` with `N = supNorm 𝔻 φ`, `D = supNorm Λ φ`, `Λ₀ = Λ`; `mdifferentiableOn_iff_differentiableOn`; `supNorm 𝔻 φ (𝔻.indicator f) = supNorm 𝔻 φ f`, the same on `Λ`. ∎ (20 lines)
**Order of the argument for `p = ∞` (not circular):** D1 (no hypothesis on `Λ`) → D7 (`Sep`) → A6 (`LocFin`, so countable) → `isInterpWith_top_iff` (`IsInterpWith ∞ φ Λ K`) → D6.

**D7 [P] (separation).** `IsInterpSup φ Λ K`, `IsDW c C φ μ`, `Λ ⊆ 𝔻`: `Sep δ Λ` with `δ = min(1/8, 1/(2C_L max(K,1)))`, `C_L` of E1.
*Proof.* `λ ≠ λ'` in `Λ`, data `v = e^{φ(λ)}` at `λ`, 0 elsewhere: `supNorm Λ φ v = 1`. So `f(λ) = e^{φ(λ)}`, `f(λ') = 0`, `|f| ≤ Ke^{φ}`; E1 gives `1 ≤ C_L K dd λ λ'`. ∎ (E1 does not depend on Part D.)

**Dictionary at `p = ∞` [P].** `eLpNorm_top_dm1`, `eLpNorm_top_cnt1`, `isInterpWith_top_iff`: `eLpNorm_top_eq_supNorm_of_isOpen` for `dm1`, `eLpNorm_top_eq_supNorm_of_countable` for `cnt1 Λ`, with the side conditions of N1'; `wt φ f` is by definition the function in them. ∎ (40 lines)
In C8, D3, D4 the data are functions on a countable set: `aestronglyMeasurable_of_countable` gives their measurability, once and for all.

**D2 [P] (local estimates; `f` holomorphic only near the point).** Let `D(λ) = 𝔻 ∩ {z | dd z λ < 1/2}`, `f` holomorphic on `D(λ)`, `λ ∈ 𝔻`, and `‖·‖_λ = ‖1_{D(λ)} · ‖_{L^p(dm1)}`.
(`D2_value`) `(1-|λ|²)^{1/p}|f(λ)|e^{-φ(λ)} ≤ C_D‖fe^{-φ}‖_λ`, `C_D = C_D(C)`.
(`D2_osc`) If `|Re H - φ| ≤ A` on `{dd z λ < 1}`, `H` holomorphic there (C7), `F = fe^{-H}`, `dd λ' λ ≤ η ≤ 1/8`: `(1-|λ|²)^{1/p}|F(λ') - F(λ)| ≤ C_D(A) η ‖fe^{-φ}‖_λ`.
*Proof for `p < ∞`.* Move `λ` to 0. `D(0) = ball 0 r₀`, `r₀ = tanh(1/4)`. `|F| ≤ e^{A}|f|e^{-φ}`. For `|w| ≤ r₁ = tanh(1/8)`, `enorm_le_max_mul_eLpNorm_ball` on `B(w, r₀-r₁)` (it asks `p ≠ ∞`; the constant is uniform in `p`): `|F(w)| ≤ C‖F‖_{L^p(B(0,r₀))}`.
With `w = 0`: the value. For the oscillation, `norm_sub_le_of_norm_le_closedBall` between the radii `tanh(1/16) < r₁`. On `D(λ)`, `1-|z|² ≃ 1-|λ|²` and `dm1 ≃ (1-|λ|²)dA` with universal constants; their power `1/p ≤ 1` is bounded uniformly in `p`.
*`p = ∞`.* The factor is 1 (`p.toReal⁻¹ = 0`), and `|F| ≤ e^A‖fe^{-φ}‖_λ` everywhere on `D(λ)`, being continuous (`eLpNorm_top_eq_supNorm_of_isOpen`). The rest is the same. ∎
(`D2_sum`) `Sep δ Λ`, `f` a.e. measurable on `𝔻` and holomorphic on `D(λ)` for each `λ ∈ Λ`: `‖fe^{-φ}‖_{ℓ^p(cnt1 Λ)} ≤ K‖1_{∪D(λ)}fe^{-φ}‖_{L^p(dm1)}`, `K = C_D max(1,P(δ,1/2))`. *Proof.* `p < ∞`: sum the `p`-th powers of `D2_value`; every point is in at most `P(δ,1/2)` of the `D(λ)` (A6). `p = ∞`: `D2_value` alone. ∎
(`D2_plancherel`) For `f ∈ MemP p φ` this gives `‖fe^{-φ}‖_{ℓ^p(cnt1 Λ)} ≤ K‖fe^{-φ}‖_p`.
`D2_sum` is what `HasPP` of M11 needs: there `u` is holomorphic on `{dd 0 z > s}`, and `D(λ)` lies in it if `dd 0 λ > s+1`.

**D3 [P] (stability).** `Sep δ Λ`, `IsInterpWith p φ Λ K`. There is `η₀ = η₀(c,C,δ,K) ≤ min(δ/4,1/8)` such that for every `Λ₁ ⊆ Λ` and `e : Λ₁ → 𝔻` with `dd (e λ) λ ≤ η₀`: `e` is injective and `IsInterpWith p φ (e '' Λ₁) (K')`, `K' = K'(K,C)`.
*Proof.* Injective: `dd (eλ)(eλ₁) ≥ δ - 2η₀ > 0`. Let `v'` be data on `e''Λ₁`, norm `N`. Put `v_λ = v'_{eλ}e^{H_λ(λ)-H_λ(eλ)}` on `Λ₁`, 0 on `Λ∖Λ₁`; its norm is `≤ C'N` (C7, and `1-|λ|² ≃ 1-|eλ|²`). Take `f` with `f = v` on `Λ`, norm `≤ KC'N`.
Error at `eλ`: `|f(eλ) - v'_{eλ}|e^{-φ(eλ)} ≤ e^{C₇}|F_λ(eλ) - F_λ(λ)|`, as `v'_{eλ}e^{-H_λ(eλ)} = F_λ(λ)`. By `D2_osc` and the bounded overlap the `ℓ^p` norm of the error is `≤ C''η₀KC'N ≤ N/2` for `η₀` small. Iterate: `f = Σf_k`, errors `2^{-k}N`, total norm `≤ 2KC'N`. The series converges in `MemP` and pointwise.
Model: `BD.lemma6` and `exists_interpolant_of_contraction_step` (MR1655834, `InterpStability/Lemma6Aux.lean`). ∎

**D4 [P] (test function).** In D3 let `z ∈ 𝔻`, `Λ₁ = {λ ∈ Λ | dd z λ > 1/2}`, and `e` with `dd z (eλ) ≥ 1/4`. There is `f ∈ MemP p φ`, `f = 0` on `e''Λ₁`, `f(z) = e^{φ(z)}(1-|z|²)^{-1/p}`, `‖fe^{-φ}‖_p ≤ K₂(c,C,δ,K)`.
*Proof.* `f₀` from C9. `|φ_z(eλ)| ≥ tanh(1/8) =: σ`. The data `f₀(eλ)/φ_z(eλ)` have norm `≤ σ⁻¹C‖f₀e^{-φ}‖_p` (`D2_plancherel`, `e''Λ₁` is `δ/2`-separated). Let `f₁` interpolate them with norm `≤ K'σ⁻¹CK₁`. Take `f = f₀ - φ_z f₁`; `φ_z(z) = 0` and `|φ_z| ≤ 1`. ∎

**D5 [P] (Jensen with an `L^p` bound, no loss).** `f ∈ MemP p φ`, `f(0) = e^{φ(0)}`, `‖fe^{-φ}‖_p ≤ K₂`, `K₂ ≥ 1`, `f = 0` on `Z ⊆ 𝔻`, `Z` finite in compacts, `0 ∉ Z`. For `R ≥ 1`: `Σ_{a∈Z} gR R (dd 0 a) ≤ log K₂ + Φ_{R+1}(0)`.
*Proof.* Let `m(s) = circleAverage((|f|e^{-φ})^p) 0 s`, `p < ∞`. Polar coordinates: `∫₀¹ (2πs/(1-s²)) m(s) ds ≤ K₂^p`. On `I = [t_R, t_{R+1}]` the weight has mass `2π log(cosh((R+1)/2)/cosh(R/2)) ≥ 1` for `R ≥ 1` (num: 1.97 at `R = 1`, increasing). So some `s ∈ I` has `m(s) ≤ K₂^p`.
`log` is concave: `circleAverage(log(|f|e^{-φ})) 0 s ≤ p⁻¹ log m(s) ≤ log K₂` (`ConvexOn.map_average_le` for `exp`; `MeromorphicOn.circleIntegrable_log_norm`). By B4 and B2: `φ(0) + Σ_{|a|<s} log(s/|a|) ≤ circleAverage(log|f|) ≤ log K₂ + φ(0) + ∫_{|w|<s}log(s/|w|)dν`. Finally `s ≥ t_R` on the left, `s ≤ t_{R+1}` on the right.
For `p = ∞`: `|f| ≤ K₂e^{φ}` everywhere, take `s = t_R`. ∎
*Why this matters:* the pointwise bound `|f| ≤ C e^{φ}(1-|z|²)^{-1/p}` would lose `R/p` and give the wrong density. The mean over a ring loses nothing.

**D6 [P] Theorem `discSum_le_of_interp`.**
*Proof.* `K` is given, `η = η₀` from D3; `η` and `B` depend on `c, C, δ, K` only. Fix `z`. Let `eλ` be the point of the geodesic from `z` to `λ` with `dd z (eλ) = dd z λ - η` (for `z = 0`: `eλ = tanh((d-η)/2) λ/|λ|`; `hyperbolicDist_radial`). For `λ ∈ Λ₁`, `d > 1/2`, so `dd z (eλ) > 1/4`. Take `f` of D4.
Move `z` to 0. For `p < ∞` the norm changes by the factor `(1-|z|²)/|1-z̄w|²` in `dm1`; it is absorbed in the weight: `f̃ = f∘φ_z`, `φ̃(w) = φ(φ_z w) + (2/p)log|1-z̄w| - (1/p)log(1-|z|²)`, which differs from `φ∘φ_z` by a harmonic function, so it has the same measure. Then `‖f̃e^{-φ̃}‖_p = ‖fe^{-φ}‖_p` and `f̃(0) = e^{φ̃(0)}`.
D5, A2, A5: `(1+η/2)N_R(z) ≤ Σ_{Λ₁} gR R (dd z (eλ)) ≤ log K₂ + Φ_{R+1}(z) ≤ F_R(z) + log K₂ + C + C/π`. ∎

---
# Part E. Sampling, `p = ∞` (about 900 lines)
`‖f‖ = sup_𝔻|f|e^{-φ}`, `‖f‖_E = sup_E|f|e^{-φ}`.

**E1 [P] `lipschitz_wt`.** `C_L = C_L(C)`: `||f(z)|e^{-φ(z)} - |f(w)|e^{-φ(w)}| ≤ C_L dd z w ‖f‖` for `f ∈ MemP ∞ φ`, `z, w ∈ 𝔻`.
*Proof.* If `dd z w ≤ 1/8`: move `z` to 0 and use `ofReal_abs_norm_rpow_mul_exp_sub_le_setLIntegral_ball` with `p = 1`. Otherwise the left side is `≤ ‖f‖ ≤ 8 dd z w ‖f‖`. ∎

**E2 [P] (reduction to separated sets, and stability).** Let `‖f‖ ≤ K‖f‖_E` for all `f ∈ MemP ∞ φ`, `K ≥ 1`. (i) With `δ = 1/(2KC_L)` and `Λ ⊆ E` maximal `δ`-separated (`exists_subset_separated_cover`), `‖f‖ ≤ 2K‖f‖_Λ`. (ii) If `e : E → 𝔻`, `dd (e x) x ≤ 1/(2KC_L)`, then `‖f‖ ≤ 2K‖f‖_{e''E}`.
*Proof.* `‖f‖_E ≤ ‖f‖_Λ + δC_L‖f‖`, and `‖f‖ < ∞`. ∎

**E3 [P] `cutoffDisc`.** For `a ∈ 𝔻`, `L ≥ 1` there is a smooth `X : ℂ → [0,1]`, compact support in `𝔻 ∩ {dd z a ≤ L + 2}`, `X(a) = 1`, `(1-|z|²)|∂̄X(z)| ≤ C_X/L`, `C_X` universal.
*Proof.* `ℓ(w) = log 1/(1-|w|²) = 2log cosh(d(0,w)/2) ∈ [d - 2log 2, d]`, smooth on `𝔻`, and `(1-|w|²)|∂̄ℓ(w)| = |w| ≤ 1`. `X = θ(ℓ(φ_a(z))/L)`, `θ` smooth, 1 on `(-∞,1/4]`, 0 on `[1,∞)`. The invariance of `(1-|z|²)|∂̄·|` under `φ_a` is `norm_deriv_discInvolution`. ∎

**E4 [P] Sampling, sufficiency.** Given `c, C, δ, ε` there are `R` and `η > 0` such that: if `IsDW c C φ μ`, `Sep δ Λ`, and `N_R(z) ≥ (1+ε)F_R(z)` on `𝔻`, then `‖f‖ ≤ η⁻¹‖f‖_Λ` for `f ∈ MemP ∞ φ`.
*Proof.*
1. Choose `R ≥ 1` with `εF_R ≥ log 8 + C/π + 1` everywhere (A5).
2. Let `‖f‖ = 1` and suppose `|f(λ)|e^{-φ(λ)} ≤ η` for all `λ`. Pick `z` with `|f(z)|e^{-φ(z)} ≥ 1/2`; move it to 0 (hypotheses are invariant). `Z = Λ ∩ {dd 0 λ < R}`, `n = #Z ≤ P(δ,R)`.
3. On `ball 0 t_{R+1}` there is `H` holomorphic, `|Re H - φ| ≤ A_R` (as in C7, constant depending on `R, C`).
4. Correction: `Q(w) = Σ_{λ∈Z} f(λ)e^{H(w)-H(λ)} Π_{λ'∈Z, λ'≠λ} φ_{λ'}(w)/φ_{λ'}(λ)`. Then `Q = f` on `Z` and, on that ball, `|Q| ≤ n η e^{2A_R} tanh(δ/2)^{-n} e^{φ} ≤ η C_{R,δ} e^{φ}`. Take `η = 1/(4C_{R,δ})`.
5. `f̃ = f - Q` is holomorphic near `closedBall 0 t_R`, `|f̃| ≤ 2e^{φ}` there, `|f̃(0)| ≥ ¼e^{φ(0)}`, `f̃ = 0` on `Z`; so `0 ∉ Z`.
6. B4 and B2 with `s = t_R`: `N_R(0) ≤ Σ_Z log(t_R/|λ|) ≤ log 8 + Φ_R(0) ≤ log 8 + F_R(0) + C/π`. With `N_R ≥ (1+ε)F_R` this contradicts 1. ∎
One radius `R` is enough, and the argument is local: only the values in `D(z,R+1)` count. M12 and M14 can use it near the ends of `S`.

**E5 [P] (key lemma).** Given `c, C, K` there is `m₀` such that: if `IsDW c C φ μ`, `Λ ⊆ 𝔻` is finite in compacts, `‖f‖ ≤ K‖f‖_Λ` for `f ∈ MemP ∞ φ`, `0 < t < 1`, then for all `ζ ∈ D_t∖Λ`: `M(ζ) := (2π)⁻¹∫_{D_t}G_t(ζ,w)dμ(w) - Σ_{λ∈Λ∩D_t}G_t(ζ,λ) ≤ m₀`.
*Proof.*
1. `H` from B1; `f_t = e^{H}Π_{λ∈Λ∩D_t} t(z-λ)/(t²-λ̄z)` is holomorphic on `D_t`, zero on `Λ∩D_t`, and `|f_t| = e^{φ+M}`.
2. `t = t_R`. B3: `M(ζ) ≤ (C/2π)·2π(R - dd 0 ζ) = C(R - dd 0 ζ)`. So `m = sup M < ∞`. Suppose `m > m₀`, `m₀` to be chosen. Take `ζ₀` with `M(ζ₀) ≥ m - log 2`; then `R - dd 0 ζ₀ ≥ (m - log 2)/C`.
3. Let `L = 1 + 8(K+1)BC_X`, `B` the constant of N1 for `(c,C)`, and `m₀ = C(L+3) + log 2`. Then `{dd z ζ₀ ≤ L+2} ⊆ D_t`. Take `X` of E3 at `ζ₀`.
4. `X f_t`, extended by 0, is smooth on `𝔻`; `(1-|z|²)|f_t∂̄X|e^{-φ} ≤ e^{m}C_X/L`. N1: `u`, `∂̄u = f_t∂̄X`, `|u|e^{-φ} ≤ e^{m}BC_X/L ≤ e^{m}/(8(K+1))`. `g = Xf_t - u` is holomorphic after a change on a null set (then `u = Xf_t - g` is continuous and the bound holds everywhere).
5. `g ∈ MemP ∞ φ`. At `ζ₀`: `|g|e^{-φ} ≥ e^{m}(1/2 - 1/8) ≥ e^{m}/4`. On `Λ`: `Xf_t = 0`, so `|g|e^{-φ} = |u|e^{-φ} ≤ e^{m}/(8(K+1))`. Sampling: `e^{m}/4 ≤ K e^{m}/(8(K+1)) < e^{m}/8`. Contradiction. ∎

**E6 [P] (at a point `z` that may be near `Λ`).** In E5 let `z ∈ 𝔻`, `n_z = #{λ ∈ Λ : dd z λ ≤ 1/2} ≤ n`. Then for `R ≥ 1`: `Σ_{dd z λ > 1/2}gR R (dd z λ) ≥ F_R(z) - m₀ - 2n`.
*Proof.* `z = 0`, `t = t_R`, `s = tanh(1/4)`. Average `M` over `|ζ| = s`. By E5 the average is `≤ m₀` (finitely many `λ` on the circle, a null set). As in B2 the average of `G_t(·,w)` is `log(t/max(s,|w|))`. So
`∫ log(t/max(s,|w|))dν - Σ_λ log(t/max(s,|λ|)) ≤ m₀`. The integral is `≥ F_R(0)`. The points with `|λ| ≤ s` contribute `≤ n_z h(1/2) ≤ 2n_z`; the others give `gR R (dd 0 λ)`. ∎
Without this average the lemma fails to control `N_R(z)`: near a point of `Λ` the sum with all the points is large because of one term.

**E7 [P] Sampling, necessity.** `E` sampling, constant `K ≥ 1`. There are `Λ ⊆ E`, `δ, η, B' > 0` with `Sep δ Λ` and, for `z ∈ 𝔻`, `R ≥ 1`: `(1-η/9)N_R(z) ≥ F_R(z) - B'`.
*Proof.* `Λ` from E2(i), constant `2K`. `η = min(1, δ/4, 1/(4KC_L))`. Fix `z`; `eλ` = the point on the ray from `z` through `λ` with `dd z (eλ) = dd z λ + η` if `dd z λ > 1/2`; `eλ = λ` otherwise. By E2(ii) `e''Λ` samples with constant `4K`; it is finite in compacts and `e` is injective (`δ - 2η > 0`). E6 for `e''Λ` with `n = P(δ,1)` (the points with `dd z (eλ) ≤ 1/2` are the fixed ones): `Σ_{dd z λ>1/2}gR R (dd z λ + η) ≥ F_R(z) - m₀ - 2n`. A3. ∎

---
# Part F. The four theorems with the definitions of `Defs.lean` (about 250 lines)
By N3, `densityRatio 𝔻 μ Λ r z = discSum r Λ z / Φ_r(z)`, and `F_r ≤ Φ_r ≤ F_r + C/π`. `IsUniformlySeparated 𝔻 Λ ↔ ∃ δ > 0, Sep δ Λ` (discs `D(l,ε)` disjoint ⟹ `l' ∉ D(l,ε)` ⟹ `dd l l' ≥ ε`; conversely `ε = δ/2`). `MemA 𝔻 φ f ↔ MemP ∞ φ f` (`mdifferentiableOn_iff_differentiableOn`; ess sup = sup for continuous functions).
`FRS.upperDensity 𝔻 μ Λ = AnalysisToolkit.upperDensity 𝔻 (densityRatio 𝔻 μ Λ) atTop` by `rfl`; the same for the lower one. So `upperDensity_lt_iff`, `lt_lowerDensity_iff` apply.
- **F1 [P]** interpolating ⟹ (D1, D7, `isInterpWith_top_iff`) `Sep δ Λ` and `IsInterpWith ∞ φ Λ K`; by D6 the ratio is `≤ (1+η)⁻¹(1 + B/F_r) ≤ (1+η/2)⁻¹` for `r ≥ r₀`, all `z` ⟹ `D⁺ < 1`.
- **F2 [P]** (converse; it ends with `isInterpWith_top_iff`) `D⁺ < 1` ⟹ `∃ε, R₁`: `N_r ≤ (1-3ε)Φ_r ≤ (1-3ε)F_r + C/π ≤ (1-2ε)F_r` for `r ≥ R₁`. Take `R ≥ max(R₁,R₀)` in `interp_of_discSum_le`.
- **F3 [P]** sampling ⟹ E7: ratio `≥ (F_r - B')/((1-η/9)(F_r + C/π)) → (1-η/9)⁻¹` uniformly ⟹ `D⁻ > 1`.
- **F4 [P]** `D⁻(Λ) > 1` ⟹ `N_r ≥ (1+ε)Φ_r ≥ (1+ε)F_r` for `r ≥ R₁`. E4 needs `R` large, so take `R` as in E4(1) and `≥ R₁`. `‖f‖ ≤ η⁻¹‖f‖_Λ ≤ η⁻¹‖f‖_E`.

## Attacks on the proofs
- *Finitely many points, `Λ = ∅`:* C works with `F` zero-free; E5 with `Λ = ∅` gives `Φ_R ≤ m₀`, false for `R` large, so the empty set is not sampling. Good.
- *C2 needs `N_R ≤ (1-ε)F_R` at every `z`,* also at points of `Λ`: the kernel is cut at `1/2`, so there is no infinite term. The same cut is in (1.1).
- *C6: positivity of `ω` needs `S_q ≤ (1-ε/2)M_q` everywhere in `𝔻`,* not only near the boundary. If it is known only for `|z| > s`, remove first the points with `|λ| ≤ s'`, `s'` so near 1 that `D(z,R+1)` misses the rest for `|z| ≤ s`; then add the finite set back. M11 has the second step.
- *D3: uniformity.* `η₀` depends on `K`, not on `z`. In D6 a different `e` is used for each `z`. Good.
- *D5, `p = 1`:* nothing special; `log` concave, N1 includes `p = 1`.
- *E5: `Λ` moved by `e` is not assumed separated,* only finite in compacts.
- *E5: the constant of N1 is for the class `(c,C)`,* invariant under `φ_a`. Good.
- *E7: `eλ` could leave the disc of radius `R`.* Then `gR R = 0`; covered by A3.

- *Is a non-measurable `v` harmful?* Without `aestronglyMeasurable_of_countable`, `eLpNorm (wt φ v) p (cnt1 Λ)` could be `∞` for data of finite sup norm, and `IsInterpWith ∞` would be weaker than interpolation. For `Λ` countable this does not happen; `Λ` is countable once it is separated.

## Size and risks
| Part | Lines |
|---|---|
| A, B | 360 + 350 |
| C | 1100 |
| D | 710 (D1 is now I1 of M11: -150; dictionary and local D2: +60) |
| E | 900 |
| F | 250 |
| **total** | **about 3670** (range 3000-4700); `Norms.lean` (305, M10) and `dbarEstimate` (M07) are counted there |

Risks: (1) N1 is no longer a risk: ported and proved. (2) C6 step 3 (extension of `τ₁` across `Λ`) is short on paper, fiddly in Lean; alternative: `IsWeakLogModulus.exists_analyticOnNhd_norm_eq_exp_ball`, with `τ₁` a continuous solution of `Δτ₁ = ω`. (3) I1 (`Norms.lean`) is needed for Theorem 1. (4) `eLpNorm` with `p = ∞` and `p < ∞` in C8 and D3: write a lemma for sums over disjoint discs, once. (5) Moving a point to 0 is used everywhere: write one lemma "`IsDW` and `MemP` are invariant" first.
If M16 is postponed, take `p = ∞` in C and D: about 500 lines less.

## Lean statements of the lemmas
All of these elaborate (`scratch/bpC_M13b.lean`; every proof is `sorry`, except `A5`, which follows from its two parts; preamble and definitions as in `scratch/bpC_M13.lean`). The names are those of the text; C8 = `interp_of_discSum_le`, D6 = `discSum_le_of_interp`, E1 = `lipschitz_wt`, E3 = `cutoffDisc`. That they elaborate says nothing about their truth: the proofs are those above.
```lean
/-- `h(d) = -log tanh (d/2)`, the Green function of the disc at distance `d`. -/
noncomputable def hh (d : ℝ) : ℝ := -Real.log (Real.tanh (d / 2))
noncomputable def tR (R : ℝ) : ℝ := Real.tanh (R / 2)
/-- Green function of `ball 0 t`. -/
noncomputable def Gt (t : ℝ) (z w : ℂ) : ℝ :=
  Real.log (‖(t : ℂ) ^ 2 - (starRingEnd ℂ) w * z‖ / (t * ‖z - w‖))
/-- finite in the compact subsets of the disc -/
def LocFin (Λ : Set ℂ) : Prop := Λ ⊆ 𝔻 ∧ ∀ K ⊆ 𝔻, IsCompact K → (Λ ∩ K).Finite
/-- packing number -/
noncomputable def pack (δ R : ℝ) : ℝ := Real.sinh ((R + δ / 2) / 2) ^ 2 / Real.sinh (δ / 4) ^ 2
/-- weighted sup norm on a set -/
noncomputable def nrm (φ : ℂ → ℝ) (E : Set ℂ) (f : ℂ → ℂ) : ℝ≥0∞ := ⨆ z ∈ E, ‖wt φ f z‖ₑ

-- Part A
theorem A1 {d : ℝ} (hd : 0 < d) : hh d ≤ 2 / Real.sinh d := sorry
theorem A1_convex : ConvexOn ℝ (Ioi 0) hh ∧ ∀ d > 0, HasDerivAt hh (-(Real.sinh d)⁻¹) d := sorry
theorem A2 {R d η : ℝ} (hR : 0 < R) (hd : 1 / 2 < d) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    (1 + η / 2) * gR R d ≤ gR R (d - η) := sorry
theorem A3 {R d η : ℝ} (hR : 0 < R) (hd : 1 / 2 < d) (hη : 0 < η) (hη' : η ≤ 1) :
    gR R (d + η) ≤ (1 - η / 9) * gR R d := sorry
theorem A4 {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ 𝔻) :
    ∫ w, gR R (dd z w) ∂areaDisc = 4 * Real.pi * Real.log (Real.cosh (R / 2)) := sorry
theorem A4_kap {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ 𝔻) :
    4 * Real.pi * Real.log (Real.cosh (R / 2)) - 2 ≤ ∫ w, kap R z w ∂areaDisc ∧
      ∫ w, kap R z w ∂areaDisc ≤ 4 * Real.pi * Real.log (Real.cosh (R / 2)) := sorry
/-- A5, upper bounds: any measure. -/
theorem A5_upper {C : ℝ≥0} {μ : Measure ℂ} (h : μ ≤ C • areaDisc) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : z ∈ 𝔻) :
    discMass R μ z ≤ ENNReal.ofReal (C * R) ∧
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd z w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) ≤
        discMass R μ z + ENNReal.ofReal (C / Real.pi) ∧
      discMass (R + 1) μ z ≤ discMass R μ z + ENNReal.ofReal (2 * C) := sorry
/-- A5, lower bound: `μ` is bounded below only on the disc `D(z, R)`. -/
theorem A5_lower {c : ℝ≥0} {μ : Measure ℂ} {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : z ∈ 𝔻)
    (h : c • areaDisc.restrict {w | dd z w < R} ≤ μ) : ENNReal.ofReal (c * (R - 2)) ≤ discMass R μ z := sorry
theorem A5 {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {R : ℝ} (hR : 1 ≤ R) {z : ℂ}
    (hz : z ∈ 𝔻) :
    ENNReal.ofReal (c * (R - 2)) ≤ discMass R μ z ∧ discMass R μ z ≤ ENNReal.ofReal (C * R) ∧
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR R (dd z w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) ≤
        discMass R μ z + ENNReal.ofReal (C / Real.pi) ∧
      discMass (R + 1) μ z ≤ discMass R μ z + ENNReal.ofReal (2 * C) := by
  refine ⟨A5_lower hR hz (le_trans (Measure.le_iff'.2 fun s ↦ ?_) h.lower), A5_upper h.upper hR hz⟩
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  gcongr
  exact Measure.restrict_le_self
theorem A6 {δ R : ℝ} {Λ : Set ℂ} (hδ : 0 < δ) (hR : 0 < R) (hΛ : Sep δ Λ) {z : ℂ} (hz : z ∈ 𝔻) :
    (Λ ∩ {w | dd z w < R}).Finite ∧ ((Λ ∩ {w | dd z w < R}).ncard : ℝ) ≤ pack δ R := sorry
theorem Sep.locFin {δ : ℝ} {Λ : Set ℂ} (hδ : 0 < δ) (hΛ : Sep δ Λ) : LocFin Λ := sorry

-- Part B
theorem greenRep {C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : AnalysisToolkit.IsSubharmonicWeight 𝔻 φ μ) (hC : μ ≤ C • areaDisc) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 t) ∧ ∀ z ∈ ball (0 : ℂ) t,
      (H z).re = φ z + (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) t, Gt t z w ∂μ := sorry
theorem jensen_weight {C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ}
    (h : AnalysisToolkit.IsSubharmonicWeight 𝔻 φ μ) (hC : μ ≤ C • areaDisc) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Real.circleAverage φ 0 s - φ 0 =
      (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) s, Real.log (s / ‖w‖) ∂μ := sorry
theorem torsion {R : ℝ} (hR : 0 < R) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (tR R)) :
    ∫ w in ball (0 : ℂ) (tR R), Gt (tR R) ζ w ∂areaDisc =
        4 * Real.pi * Real.log (Real.cosh (R / 2) / Real.cosh (dd 0 ζ / 2)) ∧
      ∫ w in ball (0 : ℂ) (tR R), Gt (tR R) ζ w ∂areaDisc ≤ 2 * Real.pi * (R - dd 0 ζ) := sorry
theorem jensen_fun {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 s))
    (h0 : f 0 ≠ 0) (Z : Finset ℂ) (hZ : ∀ a ∈ Z, a ∈ ball (0 : ℂ) s ∧ f a = 0) :
    Real.log ‖f 0‖ + ∑ a ∈ Z, Real.log (s / ‖a‖) ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 s := sorry

-- invariance under the automorphisms of the disc
theorem isDW_comp {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {a : ℂ} (ha : a ∈ 𝔻) :
    IsDW c C (φ ∘ AnalysisToolkit.discInvolution a)
      ((μ.restrict 𝔻).map (AnalysisToolkit.discInvolution a)) := sorry

-- Part C
theorem C1 {R θ : ℝ} (hR : 2 ≤ R) (hθ : 0 < θ) (hθ' : θ ≤ 1) : ∃ q : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧
    (∀ x, 0 ≤ q x) ∧ (∀ x ≤ Real.tanh (1 / 8) ^ 2, q x = 0) ∧ (∀ x ≥ Real.tanh ((R + 1) / 2) ^ 2, q x = 0) ∧
    (∀ d ≥ 1 / 2, gR R d ≤ q (Real.tanh (d / 2) ^ 2) ∧ q (Real.tanh (d / 2) ^ 2) ≤ gR R d + 2 * θ) ∧
    ∀ d ∈ Icc (0 : ℝ) (1 / 2), q (Real.tanh (d / 2) ^ 2) ≤ 4 := sorry
/-- the kernel of C1 at the points `z, w` -/
noncomputable def qk (q : ℝ → ℝ) (z w : ℂ) : ℝ := q (Real.tanh (dd z w / 2) ^ 2)
theorem C2 (c C : ℝ≥0) (hc : 0 < c) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ R₀ ≥ (2 : ℝ), ∀ R ≥ R₀, ∃ θ ∈ Ioc (0 : ℝ) 1, ∀ q : ℝ → ℝ, Continuous q → (∀ x, 0 ≤ q x) →
      (∀ x ≥ Real.tanh ((R + 1) / 2) ^ 2, q x = 0) →
      (∀ d ≥ 1 / 2, gR R d ≤ q (Real.tanh (d / 2) ^ 2) ∧ q (Real.tanh (d / 2) ^ 2) ≤ gR R d + 2 * θ) →
      (∀ d ∈ Icc (0 : ℝ) (1 / 2), q (Real.tanh (d / 2) ^ 2) ≤ 4) →
      ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
        (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) →
        ∀ z ∈ 𝔻, ∑' l : Λ, ENNReal.ofReal (qk q z l) ≤ ENNReal.ofReal (1 - ε / 2) *
          ((∫⁻ w in 𝔻, ENNReal.ofReal (qk q z w) ∂μ) / ENNReal.ofReal (2 * Real.pi)) := sorry
/-- the profile of C3 -/
noncomputable def prof (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 1 then 4 * Real.pi * q x / ((1 - x) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) else 0
theorem C3 {q : ℝ → ℝ} {x₀ b : ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (h0 : ∀ x, 0 ≤ q x) (hx₀ : 0 < x₀)
    (hb : b ∈ Ioo x₀ 1) (h₁ : ∀ x ≤ x₀, q x = 0) (h₂ : ∀ x ≥ b, q x = 0) (hne : ∃ x, q x ≠ 0) :
    AnalysisToolkit.IsRadialProfile (prof q) b := sorry
theorem C4 {q : ℝ → ℝ} {b : ℝ} (hp : AnalysisToolkit.IsRadialProfile (prof q) b) (hb : b < 1) {w : ℂ}
    (hw : w ∈ 𝔻) {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ 𝔻) :
    ∫ z, AnalysisToolkit.radialPotential (prof q) b (AnalysisToolkit.discInvolution w z) *
        Laplacian.laplacian χ z =
      (∫ z in 𝔻, 4 * qk q z w / ((1 - ‖z‖ ^ 2) ^ 2 * ∫ w, q (‖w‖ ^ 2) ∂areaDisc) * χ z) - χ w := sorry
/-- the averaged potential of C5 -/
noncomputable def Vq (q : ℝ → ℝ) (b : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ w in 𝔻, AnalysisToolkit.radialPotential (prof q) b (AnalysisToolkit.discInvolution w z) ∂μ
theorem C5 {q : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hp : AnalysisToolkit.IsRadialProfile (prof q) (Real.tanh ((R + 1) / 2) ^ 2)) {c C : ℝ≥0}
    {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) :
    ContinuousOn (Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ) 𝔻 ∧ ∀ z ∈ 𝔻,
      0 ≤ Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ z ∧
      Vq q (Real.tanh ((R + 1) / 2) ^ 2) μ z ≤ 2 * C * Real.log (Real.cosh ((R + 1) / 2)) := sorry
theorem C6 (c C : ℝ≥0) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ C₆ > (0 : ℝ), ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      (∀ z ∈ 𝔻, discSum R Λ z ≤ ENNReal.ofReal (1 - ε) * discMass R μ z) →
      ∃ (F : ℂ → ℂ) (τ : ℂ → ℝ) (ω : Measure ℂ), IsDW (ε * c / 2) C τ ω ∧ DifferentiableOn ℂ F 𝔻 ∧
        (∀ z ∈ 𝔻, F z = 0 ↔ z ∈ Λ) ∧ (∀ z ∈ Λ, deriv F z ≠ 0) ∧
        (∀ z ∈ 𝔻, ‖F z‖ ≤ C₆ * Real.exp (φ z - τ z)) ∧
        ∀ z ∈ 𝔻, (∀ l ∈ Λ, δ / 8 ≤ dd z l) → C₆⁻¹ * Real.exp (φ z - τ z) ≤ ‖F z‖ := sorry
theorem C7 (C : ℝ≥0) (r : ℝ) : ∃ A : ℝ, ∀ c φ μ, IsDW c C φ μ → ∀ a ∈ 𝔻, ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H (𝔻 ∩ {z | dd z a < r}) ∧ ∀ z ∈ 𝔻, dd z a < r → |(H z).re - φ z| ≤ A := sorry
theorem C9 (c C : ℝ≥0) (hc : 0 < c) : ∃ K₁ : ℝ≥0, ∀ φ μ, IsDW c C φ μ →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ z ∈ 𝔻, ∃ f, MemP p φ f ∧
      f z = (Real.exp (φ z) * (1 - ‖z‖ ^ 2) ^ (-(p.toReal)⁻¹) : ℝ) ∧ eLpNorm (wt φ f) p dm1 ≤ K₁ := sorry

-- Part D
/-- D1, from I1 of M11 (`Norms.lean`). `Λ` is arbitrary. -/
theorem D1 {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (h : IsInterpolating 𝔻 φ Λ) :
    ∃ K, IsInterpSup φ Λ K := sorry
theorem D7 (C K : ℝ≥0) : ∃ δ > (0 : ℝ), ∀ c φ μ, IsDW c C φ μ → ∀ Λ ⊆ 𝔻, IsInterpSup φ Λ K → Sep δ Λ := sorry
/-- the dictionary of the norms at `p = ∞` -/
theorem eLpNorm_top_dm1 {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {f : ℂ → ℂ} (hf : ContinuousOn f 𝔻) :
    eLpNorm (wt φ f) ∞ dm1 = supNorm 𝔻 φ f := sorry
theorem eLpNorm_top_cnt1 {Λ : Set ℂ} (hΛ : Λ ⊆ 𝔻) (hc : Λ.Countable) (φ : ℂ → ℝ) (v : ℂ → ℂ) :
    eLpNorm (wt φ v) ∞ (cnt1 Λ) = supNorm Λ φ v := sorry
theorem isInterpWith_top_iff {φ : ℂ → ℝ} (hφ : ContinuousOn φ 𝔻) {Λ : Set ℂ} (hΛ : LocFin Λ) (K : ℝ≥0) :
    IsInterpWith ∞ φ Λ K ↔ IsInterpSup φ Λ K := sorry
/-- D2, value at a point; `f` is holomorphic only on `D(l, 1/2)`. For `p = ∞` the factor is `1`. -/
theorem D2_value (C : ℝ≥0) : ∃ C_D : ℝ≥0, ∀ c φ μ, IsDW c C φ μ → ∀ l ∈ 𝔻, ∀ p : ℝ≥0∞, 1 ≤ p →
    ∀ f, DifferentiableOn ℂ f (𝔻 ∩ {z | dd z l < 1 / 2}) →
      ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) * ‖wt φ f l‖ₑ ≤
        C_D * eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator (wt φ f)) p dm1 := sorry
/-- D2, oscillation with a local phase `H` (C7). -/
theorem D2_osc (A : ℝ) : ∃ C_D : ℝ≥0, ∀ φ : ℂ → ℝ, ∀ l ∈ 𝔻, ∀ H : ℂ → ℂ,
    DifferentiableOn ℂ H (𝔻 ∩ {z | dd z l < 1}) → (∀ z ∈ 𝔻, dd z l < 1 → |(H z).re - φ z| ≤ A) →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f, DifferentiableOn ℂ f (𝔻 ∩ {z | dd z l < 1 / 2}) → ∀ η ≤ (1 / 8 : ℝ), ∀ l' ∈ 𝔻, dd l' l ≤ η →
      ENNReal.ofReal ((1 - ‖l‖ ^ 2) ^ (p.toReal)⁻¹) * ‖f l' * exp (-H l') - f l * exp (-H l)‖ₑ ≤
        C_D * ENNReal.ofReal η * eLpNorm ((𝔻 ∩ {z | dd z l < 1 / 2}).indicator (wt φ f)) p dm1 := sorry
/-- D2, sum over a separated set; `f` is holomorphic only near the points of `Λ` (used by M11, `HasPP`). -/
theorem D2_sum (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ≥0, ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f, AEStronglyMeasurable f (volume.restrict 𝔻) →
      (∀ l ∈ Λ, DifferentiableOn ℂ f (𝔻 ∩ {z | dd z l < 1 / 2})) →
      eLpNorm (wt φ f) p (cnt1 Λ) ≤ K * eLpNorm ((𝔻 ∩ {z | ∃ l ∈ Λ, dd z l < 1 / 2}).indicator (wt φ f)) p dm1 := sorry
theorem D2_plancherel (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ≥0, ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f, MemP p φ f → eLpNorm (wt φ f) p (cnt1 Λ) ≤ K * eLpNorm (wt φ f) p dm1 := sorry
theorem D3 (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) : ∃ η₀ > (0 : ℝ), ∃ K' : ℝ≥0, η₀ ≤ δ / 4 ∧ η₀ ≤ 1 / 8 ∧
    ∀ c φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ → ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ K →
      ∀ Λ₁ ⊆ Λ, ∀ e : ℂ → ℂ, (∀ l ∈ Λ₁, e l ∈ 𝔻 ∧ dd (e l) l ≤ η₀) →
        InjOn e Λ₁ ∧ IsInterpWith p φ (e '' Λ₁) K' := sorry
theorem D4 (c C : ℝ≥0) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) (K : ℝ≥0) : ∃ K₂ : ℝ≥0,
    ∀ φ μ, IsDW c C φ μ → ∀ Λ', Sep δ Λ' → ∀ p : ℝ≥0∞, 1 ≤ p → IsInterpWith p φ Λ' K →
      ∀ z ∈ 𝔻, (∀ l ∈ Λ', 1 / 4 ≤ dd z l) → ∃ f, MemP p φ f ∧ (∀ l ∈ Λ', f l = 0) ∧
        f z = (Real.exp (φ z) * (1 - ‖z‖ ^ 2) ^ (-(p.toReal)⁻¹) : ℝ) ∧ eLpNorm (wt φ f) p dm1 ≤ K₂ := sorry
theorem D5 {c C : ℝ≥0} {φ : ℂ → ℝ} {μ : Measure ℂ} (h : IsDW c C φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemP p φ f) (h0 : f 0 = (Real.exp (φ 0) : ℝ)) {K₂ : ℝ≥0} (hK : 1 ≤ K₂)
    (hn : eLpNorm (wt φ f) p dm1 ≤ K₂) {Z : Set ℂ} (hZ : LocFin Z) (hz : ∀ a ∈ Z, f a = 0) {R : ℝ}
    (hR : 1 ≤ R) : ∑' a : Z, ENNReal.ofReal (gR R (dd 0 a)) ≤ ENNReal.ofReal (Real.log K₂) +
      (∫⁻ w in 𝔻, ENNReal.ofReal (gR (R + 1) (dd 0 w)) ∂μ) / ENNReal.ofReal (2 * Real.pi) := sorry

-- Part E
theorem lipschitz_wt (C : ℝ≥0) : ∃ C_L ≥ (1 : ℝ), ∀ c φ μ, IsDW c C φ μ → ∀ f, MemP ∞ φ f →
    ∀ z ∈ 𝔻, ∀ w ∈ 𝔻, |‖wt φ f z‖ - ‖wt φ f w‖| ≤ C_L * dd z w * (nrm φ 𝔻 f).toReal := sorry
def IsSampW (φ : ℂ → ℝ) (E : Set ℂ) (K : ℝ≥0) : Prop :=
  ∀ f, MemP ∞ φ f → nrm φ 𝔻 f ≤ K * nrm φ E f
theorem E2 (C : ℝ≥0) {K : ℝ≥0} (hK : 1 ≤ K) : ∃ δ > (0 : ℝ), ∀ c φ μ, IsDW c C φ μ → ∀ E ⊆ 𝔻, IsSampW φ E K →
    (∃ Λ ⊆ E, Sep δ Λ ∧ IsSampW φ Λ (2 * K)) ∧
    ∀ e : ℂ → ℂ, (∀ x ∈ E, e x ∈ 𝔻 ∧ dd (e x) x ≤ δ) → IsSampW φ (e '' E) (2 * K) := sorry
theorem cutoffDisc : ∃ C_X > (0 : ℝ), ∀ a ∈ 𝔻, ∀ L ≥ (1 : ℝ), ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
    (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ 𝔻 ∩ {z | dd z a ≤ L + 2} ∧ χ a = 1 ∧
    ∀ z ∈ 𝔻, (1 - ‖z‖ ^ 2) * ‖AnalysisToolkit.dbar (fun z ↦ (χ z : ℂ)) z‖ ≤ C_X / L := sorry
theorem E4 (c C : ℝ≥0) (hc : 0 < c) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ K : ℝ≥0,
    ∀ φ μ, IsDW c C φ μ → ∀ Λ, Sep δ Λ →
      (∀ z ∈ 𝔻, ENNReal.ofReal (1 + ε) * discMass R μ z ≤ discSum R Λ z) → IsSampW φ Λ K := sorry
theorem E5 (c C : ℝ≥0) (hc : 0 < c) (K : ℝ≥0) : ∃ m₀ : ℝ, ∀ φ μ, IsDW c C φ μ →
    ∀ Λ, LocFin Λ → IsSampW φ Λ K → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ ball (0 : ℂ) t \ Λ,
      (2 * Real.pi)⁻¹ * ∫ w in ball (0 : ℂ) t, Gt t ζ w ∂μ - ∑' l : ↥(Λ ∩ ball (0 : ℂ) t), Gt t ζ l ≤ m₀ := sorry
theorem E6 (c C : ℝ≥0) (hc : 0 < c) (K : ℝ≥0) : ∃ m₀ : ℝ, ∀ φ μ, IsDW c C φ μ →
    ∀ Λ, LocFin Λ → IsSampW φ Λ K → ∀ z ∈ 𝔻, ∀ R ≥ (1 : ℝ),
      discMass R μ z ≤ discSum R Λ z +
        ENNReal.ofReal (m₀ + 2 * (Λ ∩ {w | dd z w ≤ 1 / 2}).ncard) := sorry
theorem E7 (c C : ℝ≥0) (hc : 0 < c) (K : ℝ≥0) (hK : 1 ≤ K) : ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ B : ℝ,
    ∀ φ μ, IsDW c C φ μ → ∀ E ⊆ 𝔻, IsSampW φ E K → ∃ Λ ⊆ E, Sep δ Λ ∧ ∀ z ∈ 𝔻, ∀ R ≥ (1 : ℝ),
      discMass R μ z ≤ ENNReal.ofReal (1 - η / 9) * discSum R Λ z + ENNReal.ofReal B := sorry
```
