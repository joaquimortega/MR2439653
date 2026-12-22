# M10 Dbar: Theorem 6

Agent B, 2026-12-22. Proved in Lean (scratch): only the lemmas marked so in the section Norms.lean. [S] = the statement elaborates in `scratch/bpB_Skeleton.lean`.

## Purpose
Theorem 6: weighted sup estimate for `∂̄u = η` on `S`, and the packaging `IsGoodPair` which lets one apply Theorem 6, Prop. 7, Lemma 10 and Theorem 13 both to `S` and to the discs `D_i` ("the disks D_i are one particular instance", p. 884).

## Regularity
Data and solutions are **smooth (C^∞) on `S`**, the equation is classical, and the sup is a true sup. This is all that Prop. 7, Lemma 10, Theorem 13 and Theorem 9 need, because their data are `f ∂̄χ`, `f` holomorphic and `χ` smooth.
The paper does not specify the regularity of ω. A version for measurable data needs weak solutions on `S` and Lemma 3 for bounded measurable data (possible: `isWeakDbarSol_cauchyTransform`); it costs about 200 more lines (change of charts for weak solutions) and nothing uses it.
Recommendation: state Theorems 6 and 17 for smooth forms and say so in the notebook. For §4 (M16, L^p) the data are again `f ∂̄χ`.

## The exponent: the norm is a parameter
M16 asks for `p ∈ [1,∞]` from the start. **Done, with an abstract norm `N` in place of `p`.** The proof uses only the properties below. The sup norm satisfies them trivially, so Theorem 1 pays about 200 lines (and M13-D1 gets back about 150 of them), and does not wait for the `L^p` theory on `S`. What M13 also needs is in `Norms.lean`; the `L^p` instances on `S` are in `LpNorm.lean`.
With `eLpNorm … p` written directly in the proofs, Theorem 1 would need a reference measure on `S`, the passage from `essSup` to `sup`, and the core estimate N5 of M16: about 350 lines on the critical path.
A second reason: on `S` the natural norm is `‖f e^{-φ/p}‖_{L^p(A)}` and on `D_i` it is `‖f e^{-Φ_i}‖_{L^p(m₁)}`, with different weights *and* measures; for `N` this is one hypothesis (`CompareNorm`).
Attention: in this Mathlib `eLpNorm f p μ = ⊤` when `f` is not a.e. strongly measurable, so `mono` and `fatou` need the measurability of `f`; hence the class `MeasOn`.
```lean
-- in `Norms.lean` (see the section below): MeasOn, IsLatticeNorm, IsWeightedNorm, IsDataNorm, IsInterpN; in `LpNorm.lean` (D6): lpNorm, IsLocallyLebesgue
def Form01.lengthC (V) (η : Form01 X) (x : X) : ℂ := ((η.length V x).toReal : ℂ)
def HasDbarN (V) (N) (C : ℝ≥0) : Prop := ∀ η : Form01 X, η.IsSmoothOn V → N (η.lengthC V) < ⊤ →       -- Theorems 6 and 17
    ∃ u : X → ℂ, IsSmoothOn V u ∧ IsDbarSol V u η ∧ N u ≤ C * N (η.lengthC V)
def HasFiniteMultiplier (V) (N) : Prop := ∀ K ⊆ V, IsCompact K → ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ N f < ⊤ ∧ ∀ x ∈ K, f x ≠ 0
def CompareNorm (S) (i) (N) (N') : Prop       -- for t ∈ (inner_i,1) ∃ k, ∀ f supported in funnel i t: N'(f∘ψ_i⁻¹) ≤ k N f and N f ≤ k N'(f∘ψ_i⁻¹)
def CoreReduction (V) (N) : Prop              -- for K ⊆ V compact ∃ K' ⊆ V compact, C: η with support in K is ∂̄v + η', N v ≤ C N(length η), η' = 0 off K', length η' ≤ C N(length η) on V
```
All [S], in full in the skeleton. (`length < ∞` on `V`: `hypDensity > 0` by `HasFunction`, M03; so `toReal` loses nothing.)

## Imports
M01, M02, M07, M08, M09, `Norms.lean`, and M06 for `HasBlaschke`, the last field of `IsGoodPair`.

## Definitions [S]
```lean
-- `HasCompactDbar V` (Lemma 3) and `HasFunction A`: defined in M01; `HasBlaschke V` (Prop. 4, the part that is used): defined in M06
def HasDbarSup (V : Set X) (φ : X → ℝ) (C : ℝ) : Prop :=     -- Theorem 6
  ∀ η : Form01 X, η.IsSmoothOn V → ∀ B : ℝ, 0 ≤ B →
    (∀ x ∈ V, η.length V x ≤ ENNReal.ofReal (B * Real.exp (φ x))) →
    ∃ u : X → ℂ, IsSmoothOn V u ∧ IsDbarSol V u η ∧ ∀ x ∈ V, ‖u x‖ ≤ C * B * Real.exp (φ x)
structure IsGoodPair (S : FiniteSurface X) (φ : X → ℝ) (μ : Measure X) : Prop where
  isCompact_closure : IsCompact (closure S.carrier)
  hasFunction : HasFunction (closure S.carrier)      -- hypothesis of the theorems of M03, M04
  weight : IsWeight S.carrier φ μ
  bounded : HasBoundedLaplacian S.carrier μ
  compactDbar : HasCompactDbar S.carrier
  blaschke : HasBlaschke S.carrier
```
Names of M01: `Form01.change`, `Form01.length`, `IsSmoothOn V u`, `Form01.dbar`, and `IsDbarSol V u η`, which contains the real differentiability of `u` in the charts (it follows from `IsSmoothOn`, so the statements are not weaker or stronger). In the text `length η` is `η.length S`, `length_D` is the length in `D`, and `length ∂̄p` is `(Form01.dbar p).length S`.
(The letter `η` is kept for forms: `ω` is a token of `open scoped ContDiff`.)

## Norms.lean
A file that imports only `Defs`. Used by M10, M11 **and M13**. The `L^p` norms on a surface are not here but in `LpNorm.lean` (D6), which imports M13. All statements [S]; those marked (proved) are compiled without `sorry` in the skeleton.
```lean
def MeasOn (V : Set X) (f : X → ℂ) : Prop := Measurable (V.indicator f)          -- contains the functions continuous on V open
structure IsLatticeNorm (V : Set X) (P : (X → ℂ) → Prop) (N : (X → ℂ) → ℝ≥0∞) : Prop where
  mono : ∀ f g, P f → (∀ x ∈ V, ‖f x‖ ≤ ‖g x‖) → N f ≤ N g
  smul_le : ∀ (c : ℂ) f, P f → N (c • f) ≤ ‖c‖ₑ * N f
  add_le : ∀ f g, P f → P g → N (f + g) ≤ N f + N g
  fatou : ∀ (F : ℕ → X → ℂ) f, (∀ n, P (F n)) → P f → (∀ x ∈ V, Tendsto (F · x) atTop (𝓝 (f x))) → N f ≤ liminf (fun n ↦ N (F n)) atTop
structure IsWeightedNorm (V) (N) : Prop extends IsLatticeNorm V (MeasOn V) N where
  finite_of_isCompact : ∀ K ⊆ V, IsCompact K → N (K.indicator 1) < ⊤
  exists_le : ∀ W ⊆ V, IsOpen W → ∀ K ⊆ W, IsCompact K → ∃ C : ℝ≥0, ∀ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f W → ∀ x ∈ K, ‖f x‖ₑ ≤ C * N (W.indicator f)
structure IsDataNorm (Λ : Set X) (D : (X → ℂ) → ℝ≥0∞) : Prop extends IsLatticeNorm Λ (fun _ ↦ True) D where
  finite_single : ∀ l ∈ Λ, D (indicator {l} 1) < ⊤
  exists_le : ∀ l ∈ Λ, ∃ C : ℝ≥0, ∀ v, ‖v l‖ₑ ≤ C * D v
def IsInterpN (V) (N) (Λ) (D) : Prop := ∀ v : X → ℂ, D (Λ.indicator v) < ⊤ →
    ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ N (V.indicator f) < ⊤ ∧ ∀ l ∈ Λ, f l = v l

-- measurability of the data (proved); `α` any type with `[MeasurableSpace α] [MeasurableSingletonClass α]`
theorem aestronglyMeasurable_of_countable (hΛ : Λ.Countable) (hm : m Λᶜ = 0) (v : α → ℂ) : AEStronglyMeasurable v m
-- from `supNorm` to `eLpNorm` (both proved)
theorem eLpNorm_top_eq_supNorm_of_countable [MeasurableSingletonClass α] (hΛ : Λ.Countable) (hm : m Λᶜ = 0) (hpos : ∀ l ∈ Λ, m {l} ≠ 0) (v : α → ℂ) :
    eLpNorm (fun x ↦ v x * ((Real.exp (-φ x) : ℝ) : ℂ)) ∞ m = supNorm Λ φ v
theorem eLpNorm_top_eq_supNorm_of_isOpen [TopologicalSpace α] [OpensMeasurableSpace α] (hV : IsOpen V) (hφ : ContinuousOn φ V) (hm : m Vᶜ = 0)
    (hpos : ∀ U ⊆ V, IsOpen U → U.Nonempty → m U ≠ 0) {f : α → ℂ} (hf : ContinuousOn f V) :
    eLpNorm (fun x ↦ f x * ((Real.exp (-φ x) : ℝ) : ℂ)) ∞ m = supNorm V φ f
-- the sup norm
theorem isWeightedNorm_supNorm (hV : IsOpen V) (hφ : ContinuousOn φ V) : IsWeightedNorm V (supNorm V φ)
theorem isDataNorm_supNorm (Λ : Set X) (φ : X → ℝ) : IsDataNorm Λ (supNorm Λ φ)                      -- no hypothesis on Λ
theorem isInterpN_supNorm_iff (hΛ : Λ ⊆ V) : IsInterpN V (supNorm V φ) Λ (supNorm Λ φ) ↔ IsInterpolating V φ Λ
-- I1, the constant of interpolation (proof in M11)
theorem IsInterpN.exists_const [IsManifold 𝓘(ℂ) 1 X] [BorelSpace X] (hV : IsOpen V) (hN : IsWeightedNorm V N) (hD : IsDataNorm Λ₀ D) (h₀ : Λ ⊆ Λ₀) (hΛ : Λ ⊆ V) (h : IsInterpN V N Λ D) :
    ∃ K : ℝ≥0, ∀ v : X → ℂ, D (Λ.indicator v) < ⊤ → ∃ f, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ (∀ l ∈ Λ, f l = v l) ∧ N (V.indicator f) ≤ K * D (Λ.indicator v)
```
*Proofs.* `isDataNorm_supNorm`, `isWeightedNorm_supNorm`: pointwise; the constants are `e^{φ(l)}`, `sup_K e^φ`. I1: M11.
*For M13.* D1 there is only for `p = ∞`, and for **any** `Λ ⊆ 𝔻`: `N = supNorm 𝔻 φ`, `D = supNorm Λ φ`; nothing about `Λ` is needed, so rv3 F4 (the circle D1-D7) disappears, and `IsInterpSup φ Λ K` of M13 is the conclusion of I1. For `p < ∞` M13 assumes interpolation with a constant; the constant comes from I1 in M16 (P3), with `isWeightedNorm_lpNorm` and `isDataNorm_eLpNorm` of `LpNorm.lean`.
`eLpNorm_top_dm1` and `eLpNorm_top_cnt1` of M13 are cases of `eLpNorm_top_eq_supNorm_of_isOpen` and `…_of_countable`, as `wt φ f` is by definition the function in them.
Size of the file: definitions 35, the three proved lemmas 70, the sup norm 30, I1 170: **305 lines**.

## Theorem 6
**D1 [S].**
```lean
theorem theorem6N (hc : IsCompact (closure S.carrier)) (hf : HasFunction (closure S.carrier)) (hd : HasCompactDbar S.carrier)
    (hN : IsWeightedNorm S.carrier N) (hN' : ∀ i, IsWeightedNorm (ball 0 1) (N' i)) (hcmp : ∀ i, CompareNorm S i N (N' i))
    (hdisc : ∀ i, ∃ C, HasDbarN (ball 0 1) (N' i) C) (hcore : CoreReduction S.carrier N) (hm : HasFiniteMultiplier S.carrier N) :
    ∃ C, HasDbarN S.carrier N C
theorem theorem6 (h : IsGoodPair S φ μ) : ∃ C : ℝ, 0 < C ∧ HasDbarSup S.carrier φ C
```
*Proof of `theorem6N`* (the proof of the paper). `ψ_i` the collars, `inner_i < ρ₀ < ρ₁ < ρ₂ < ρ₃ < 1` (depending on `i`), `D = ball 0 1`. Fix smooth functions of `|ζ|²` (`smoothCutoff`): `κ_i = 0` for `|ζ| ≤ ρ₁`, `= 1` for `|ζ| ≥ ρ₂`; `χ_i = 0` for `|ζ| ≤ ρ₂`, `= 1` for `|ζ| ≥ ρ₃`.
Constants, maxima over `i`, chosen before η: `k` from N1 with `t = ρ₀`: `k⁻¹·2/(1-|ζ|²) ≤ hypDensity S ψ_i ≤ k·2/(1-|ζ|²)`; `k'` from `CompareNorm` with `t = ρ₀`; `C₁` from `hdisc`; `n = numEnds`. Let `η` be smooth on `S`, `B = N(length η) < ∞`.
1. *Transfer.* `w_i(ζ) = κ_i(ζ) · η.coeff ψ_i (ψ_i.symm ζ)` for `|ζ| > inner_i`, and 0 otherwise: smooth on `D`. The paper restricts η to the funnel sharply; a smooth `κ_i` keeps the data smooth. `|coeff| = length · hypDensity` (M01), so `length_D w_i = |w_i|(1-|ζ|²)/2 ≤ k (κ_i∘ψ_i · length η)∘ψ_i⁻¹`, and
 `N'_i(length_D w_i) ≤ k k' B` (`mono`, `CompareNorm`).
2. *Disc.* `u_i` smooth on `D`, `dbar u_i = w_i`, `N'_i(u_i) ≤ B₁ = C₁kk'B`.
3. *Cut off.* `ũ_i = (χ_i u_i)∘ψ_i` on `source_i ∩ S`, 0 elsewhere in `S`: smooth on `S`. `N(ũ_i) ≤ k'N'_i(u_i) ≤ k'B₁`.
4. *Remainder.* `η_k = η - Σ_i ∂̄ũ_i`. In the chart `ψ_i`: `coeff = (1-χ_i) coeff η - u_i dbar χ_i` (where `χ_i ≠ 0` one has `κ_i = 1`; different collars are disjoint). So `η_k = 0` where `|ψ_i| > ρ₃` for some `i`, i.e. off
`K = closure S \ ∪_i {x ∈ source_i : |ψ_i x| > ρ₃}`, compact and contained in `S` (N5). `length η_k ≤ length η + m₀Σ_i 1_{funnel i ρ₀}|u_i∘ψ_i|`, `m₀ = max_i sup|dbar χ_i| k/2`; `length η` is measurable on `S` (`Form01.IsSmoothOn.measurable_length`, M03; one chart is not enough, since `length` uses `chartAt ℂ x`: finitely many charts cover `closure S`), so `N(length η_k) ≤ B₂ = (1 + n m₀ k'C₁kk')B`.
(In the paper `sup⟨w_k⟩e^{-φ} ≤ sup⟨w⟩e^{-φ}`; the constant is missing.)
5. *Core.* `CoreReduction` for `K`: `K'`, `C_r`, `η_k = ∂̄v₁ + η'`, `N(v₁) ≤ C_rB₂`, `η' = 0` off `K'`, `length η' ≤ C_rB₂`. (Sup norm: `v₁ = 0`, `η' = η_k`, `K' = K`; nothing happens.)
 `f` from `HasFiniteMultiplier` for `K'`: `N f < ∞`, `|f| ≥ c₄ > 0` on `K'` by compactness. `f⁻¹ • η'` (0 off `K'`) is smooth on `S`: near a point of `K'`, `f ≠ 0`; off `K'`, closed, it is 0. Its length is `≤ C_rB₂/c₄`. Lemma 3 (`HasCompactDbar`) for `K'`, constant `C_K`: `v₀` smooth, `∂̄v₀ = f⁻¹η'`, `|v₀| ≤ C_KC_rB₂/c₄`.
 `v = f v₀`: `∂̄v = η'`, `N(v) ≤ C_KC_rB₂c₄⁻¹ N(f)`. This is (2.2). `K, K', f` are chosen before η.
6. `u = Σ_i ũ_i + v₁ + v`, `N(u) ≤ nk'B₁ + C_rB₂ + C_KC_rc₄⁻¹N(f)B₂ = C·B`. ∎ 230 lines.

*Proof of `theorem6`.* `N = supNorm S φ`, `N'_i = supNorm D φ_i` with the associated weights of M08. `isWeightedNorm_supNorm` [S] (`supNorm` is a supremum of `ofReal(|f(x)|e^{-φ(x)})`; `fatou`: pointwise; `exists_le`: `C = sup_K e^φ`); `coreReduction_supNorm` [S] (`K' = K`, `C = sup_K e^φ`);
`CompareNorm`: `e^{C₂}`, `abs_sub_le`; `hdisc`: `dbar_sup_disc`; `HasFiniteMultiplier`: `lemma5`. `HasDbarN S (supNorm S φ) C ↔ HasDbarSup S φ C` for `length < ∞`. ∎ 90 lines.

**D2 [S] (the form that is used).**
```lean
theorem HasDbarSup.exists_holomorphic {V : Set X} (hV : IsOpen V) {C : ℝ} (h : HasDbarSup V φ C) {p : X → ℂ}
    (hp : IsSmoothOn V p) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x ∈ V, (Form01.dbar p).length V x ≤ ENNReal.ofReal (B * Real.exp (φ x))) :
    ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ ∀ x ∈ V, ‖f x - p x‖ ≤ C * B * Real.exp (φ x)
```
*Proof.* `η = Form01.dbar p`; `u` from `h`; `f = p - u`, `∂̄f = 0`. ∎ 25 lines. The sign is automatic: in Prop. 7 and Thm. 13 the holomorphic function is `fχ - u`, not `u - fχ`.

**D3 (thick cut-offs).** `τ(ζ) = 2 artanh |ζ|`. For `t ∈ (inner_i,1)`, `s ≥ τ(t)`, `T ≥ 1`: `χ = χ_{i,s,T} : X → ℝ`, `χ = Θ((τ(ψ_i x) - s)/T)` in the funnel, 0 elsewhere in `S`, `Θ = Real.smoothTransition`. Then `χ` is smooth on `S`, `0 ≤ χ ≤ 1`, `χ = 1` for `τ ≥ s+T`, `χ = 0` for `τ ≤ s`,
and for `f` holomorphic on `funnel i t` with `|f| ≤ N e^φ` where `τ(ψ_i) ≥ s`: `length ∂̄(χf) ≤ (ℓ k/(2T)) N e^φ`, `ℓ = sup|Θ'|`, `k` from N1 for `t`.
*Proof.* `dbar(χf) = f dbar χ`. `|dbar τ| = ½|∇τ| = ½·2/(1-|ζ|²)`, so `|dbar χ| ≤ (ℓ/T)/(1-|ζ|²)`; divide by `κ_S ≥ k⁻¹·2/(1-|ζ|²)`. `τ` is smooth away from `ζ = 0`. `ℓ < ∞`: `Θ'` is continuous and vanishes off `[0,1]`. ∎ 70 lines.
Used in M11 and three times in M12.

**D4 [S] (the disc).** `theorem isGoodPair_unitDisc (hρ : ρ ∈ Ioo 0 1) (h : IsDiscWeight φ μ) : IsGoodPair (unitDisc ρ hρ) φ μ`.
*Proof.* Closure `closedBall 0 1`; `hasFunction_closedBall` (M01). Weight and bounds: M08, E7. `HasCompactDbar (ball 0 1)`: η with coefficient `g`, zero off `K ⊆ closedBall 0 r`, extended by 0 is smooth with compact support; `u = TauCeti.cauchyTransform g` (`AnalysisToolkit.dbar_cauchyTransform`, `HasCompactSupport.contDiff_cauchyTransform`);
`|g| ≤ 2B/(1-r²)`, so `|u| ≤ 2·(2B/(1-r²))·2` (`norm_cauchyTransform_le_of_support_subset` with `r, R ≤ 1`). `HasBlaschke`: `h = discInvolution z`, `|h(w)| = tanh β(z,w)`, `c = tanh(ε/2)` (N8). ∎ 80 lines.

**D5.** For `X` compact connected: `IsGoodPair S φ μ` for every weight with bounded Laplacian. *Proof.* `closure S ≠ univ` (M01/M02, `exists_notMem_closure`); `hasFunction_of_closure_ne_univ`, `hasCompactDbar` (M02), `hasBlaschke` (M06). ∎ 15 lines, here or in M15.

**D6 (`L^p`; file `LpNorm.lean`, not needed for Theorem 1).** The file imports M10, M11 and M13 (D2, for `HasPP`). `1 ≤ p ≤ ∞`, `w` continuous on `V` open, `σ` comparable to `dm` on compact subsets of the charts (true for `σ = A` on `S` and for `dm1` on `D`).
```lean
def IsLocallyLebesgue (V : Set X) (σ : Measure X) : Prop := ∀ e ∈ atlas ℂ X, ∀ L ⊆ e.target ∩ e.symm ⁻¹' V, IsCompact L → ∃ k : ℝ≥0, 1 ≤ k ∧
    k⁻¹ • volume.restrict L ≤ ((σ.restrict e.source).map e).restrict L ∧ ((σ.restrict e.source).map e).restrict L ≤ k • volume.restrict L
def lpNorm (V) (w : X → ℝ) (σ : Measure X) (p : ℝ≥0∞) (f : X → ℂ) : ℝ≥0∞ := eLpNorm (V.indicator fun x ↦ f x * (Real.exp (-w x) : ℝ)) p σ
theorem isWeightedNorm_lpNorm (hV : IsOpen V) (hw : ContinuousOn w V) (hσ : IsLocallyLebesgue V σ) (hp : 1 ≤ p) : IsWeightedNorm V (lpNorm V w σ p)
theorem isDataNorm_eLpNorm [MeasurableSingletonClass X] (hΛ : Λ.Countable) (hm : m Λᶜ = 0) (h0 : ∀ l ∈ Λ, m {l} ≠ 0 ∧ m {l} ≠ ⊤) (w : X → ℝ) (hp : 1 ≤ p) :
    IsDataNorm Λ fun v ↦ eLpNorm (fun x ↦ v x * ((Real.exp (-w x) : ℝ) : ℂ)) p m
theorem lpNorm_eq (hV : MeasurableSet V) (hσ : σ Vᶜ = 0) (p) (f) : lpNorm V w σ p f = eLpNorm (fun x ↦ f x * ((Real.exp (-w x) : ℝ) : ℂ)) p σ
theorem isLocallyLebesgue_dm1 : IsLocallyLebesgue Disc.𝔻 Disc.dm1
```
`isDataNorm_eLpNorm`: `aestronglyMeasurable_of_countable`, then `eLpNorm_mono_ae`, `eLpNorm_add_le`, `eLpNorm_lim_le_liminf_eLpNorm`; `‖v l‖ₑ e^{-w(l)} m{l}^{1/p} ≤ D v`; for `m = cnt1 Λ`, `h0` holds as `cnt1 Λ {l} = 1-|l|²`. `lpNorm_eq`: the two functions agree a.e.
`isLocallyLebesgue_dm1`: the density is between 1 and `1/(1-s²)` on `|z| ≤ s`; `atlas ℂ ℂ = {refl}`. Together 30 lines.
- (a) `isWeightedNorm_lpNorm` [S]. `mono`, `smul_le`, `add_le`: `eLpNorm_mono`, `eLpNorm_const_smul_le`, `eLpNorm_add_le`. `fatou`: `eLpNorm_lim_le_liminf_eLpNorm`. `finite_of_isCompact`: `σ K < ∞`, `w` bounded on `K`. `exists_le`: cover `K` by finitely many chart discs `B(a,r)` with `B̄(a,2r) ⊆ e(W)`;
 `enorm_le_max_mul_eLpNorm_ball` (toolkit; it asks `p ≠ ∞`) on `B(y,r)`; for `p = ∞` continuity and `σ(open) > 0`. 110 lines.
- (b) `coreReduction_lpNorm` [S]. **This replaces N5 of M16: no `L^p` bound of the operator of Lemma 3 is needed, and M02 stays as it is.** Given `K ⊆ V`, cover it by finitely many `{|h_j| < ρ}`, `h_j` = affine images of atlas charts, `closedBall 0 1 ⊆ h_j.target`, `h_j.symm(closedBall 0 1) ⊆ V`; `ρ < ρ' < 1`, `V'_j = {|h_j| < ρ'}`.
 1. *Cut-offs.* `exists_partition_of_isCompact` (M01; `X` need not be σ-compact) for `K` and `U_j = {|h_j| < ρ}`: `χ_j` smooth, `tsupport χ_j ⊆ U_j` (so compact), `Σχ_j = 1` on an open `O ⊇ K`.
 2. *Local solutions.* `g_j` = coefficient of η in `h_j`, smooth on `D`, bounded. D2' of M07 with `ψ = -log(1-|ζ|²)`, `Δψ = 4A`: `u_j` smooth on `D`, `dbar u_j = g_j`, and `‖u_j(1-|ζ|²)‖_{L^p(m₁)} ≤ C‖g_j(1-|ζ|²)²‖_{L^p(m₁)} ≤ C‖g_j‖_{L^p(D,dm)} ≤ C'N(length η)`, as `(1-|ζ|²)^{2p-1} ≤ 1`.
 So `N(1_{V'_j}u_j∘h_j) ≤ C''N(length η)`.
 3. `v = Σχ_j u_j∘h_j`, smooth, `N(v) ≤ mC''N(length η)`. `η' = η - ∂̄v = -Σ_j (u_j∘h_j)∂̄χ_j`, since `(Σχ_j)η = η` (`η = 0` off `K`). It is 0 off `K' = ∪{|h_j| ≤ ρ}`.
 4. *`η'` is bounded.* At `x ∈ O` some `χ_k(x) ≠ 0`, and `Σ∂̄χ_j = 0` near `x`, so `η' = -Σ_j(u_j∘h_j - u_k∘h_k)∂̄χ_j`; the differences are holomorphic on `V'_j∩V'_k`, and `exists_le` on the compact `tsupport χ_j ∩ tsupport χ_k` bounds them by `C N(length η)`. At `x ∉ O`: `u_j∘h_j` is holomorphic on `V'_j \ K`; `exists_le` on the compact
 `tsupport χ_j \ O`. Finally `length = |coeff|/hypDensity`, `hypDensity` bounded below on `K'` in finitely many charts (`exists_hypDensity_bounds`, M03; it needs `HasFunction`, a hypothesis of (b)). ∎ 135 lines.
- (c) *Disc.* `HasDbarN D (lpNorm D Φ m₁ p) C` for a disc weight `(Φ, m)`: D2' of M07, `length_D g = |g|(1-|ζ|²)/2`. 20 lines.
- (d) *Comparison (M16).* `N f = ‖f e^{-φ/p}‖_{L^p(A)}`, `N'_i f = ‖f e^{-Φ_i}‖_{L^p(m₁)}`, `|Φ_i - (φ∘ψ_i⁻¹ + log(1-|ζ|²))/p| ≤ C`: `e^{-pΦ_i}/(1-|ζ|²) ≃ e^{-φ}/(1-|ζ|²)²` and `push A ≃ A_D` (`area_collar`), so `CompareNorm`. 50 lines.
- (e) `HasFiniteMultiplier`: M09, G5.
**Theorem 17 = `theorem6N` with (a)-(e)**, for smooth forms, `1 ≤ p < ∞`. (For measurable forms one would need weak solutions on `S`; not done, nothing uses it.)

## Interface
`IsWeightedNorm`, `HasDbarN`, `theorem6N`, `IsGoodPair`, `theorem6`, `HasDbarSup.exists_holomorphic`, D6 (for M16), the cut-offs D3, `isGoodPair_unitDisc`.

## Needs
Those of M09; `HasBlaschke` and `hasBlaschke` (M06); and the interface of M01 for smooth forms (rv2 F4): `Form01.length_eq`, `Form01.isSmoothOn_dbar`, `Form01.isSmoothOn_of_locally`, `Form01.isSmoothOn_mulFun_of_locally`, `Form01.IsSmoothOn.{add, sub, sum, mulFun}`, `IsSmoothOn.isDbarSol`, `IsDbarSol.{add, sub, holo_mul}`, `isDbarSol_zero_iff` (step 6, D2), `exists_partition_of_isCompact`;
M03 (13): `Form01.IsSmoothOn.measurable_length`, `Form01.IsSmoothOn.exists_length_le`; M03: `exists_hypDensity_bounds`, `exists_uniform_comparison`; M02: `hasCompactDbar`.

## Size and risks
Definitions and `theorem6N` 245, `theorem6` 75, D2-D5 190: about **510 lines**. `Norms.lean`: **305 lines** (with I1, before counted in M11). D6: **345 lines** more (instances and (a) 140, (b)-(d) 205), in `LpNorm.lean`, only for M16. Risk: bookkeeping of forms in step 4 and in D6(b).

## Attack
- `K ⊆ S`: a point of `closure S \ S` is on the frontier, so `|ψ_i| = 1 > ρ₃` for some `i`: it is removed. `K` closed: the removed sets are open in `X`.
- Is `C` independent of η, B? Yes: `f`, `K`, `K'`, the cut-offs are fixed first.
- In D1 the data have only `N(length η) < ∞`; for `L^p` this is no pointwise bound near the circle. This is why D2' and not `dbar_sup_disc` is used for `L^p`.
- D6(b), `p = 1`: `(1-|ζ|²)^{2p-1} = 1-|ζ|² ≤ 1`; no Young inequality, no duality. `p = ∞` also works, but is not needed.
- The multiplier must be in the space (`N f < ∞`): for `p < ∞` this is not Lemma 5 for the weight itself, see M09 G5.
- The case where φ is not bounded below: never used; φ is continuous on compact subsets of `S` only.
- Circularity: Lemma 5 uses `HasCompactDbar` only, not Theorem 6. Good.
- Theorem 6 as printed is correct. Errata: missing constant (step 4); `∂ū` should be `∂̄u`. Proved on paper, given the Needs.
