# M10 Dbar: Theorem 6

Agent B, 2026-12-22. Nothing is proved in Lean. [S] = the statement elaborates in `scratch/bpB_Skeleton.lean`.

## Purpose
Theorem 6: weighted sup estimate for `∂̄u = η` on `S`, and the packaging `IsGoodPair` which lets one apply Theorem 6, Prop. 7, Lemma 10 and Theorem 13 both to `S` and to the discs `D_i` ("the disks D_i are one particular instance", p. 884).

## Regularity
Data and solutions are **smooth (C^∞) on `S`**, the equation is classical, and the sup is a true sup. This is all that Prop. 7, Lemma 10, Theorem 13 and Theorem 9 need, because their data are `f ∂̄χ`, `f` holomorphic and `χ` smooth.
The paper does not specify the regularity of ω. A version for measurable data needs weak solutions on `S` and Lemma 3 for bounded measurable data (possible: `isWeakDbarSol_cauchyTransform`); it costs about 200 more lines (change of charts for weak solutions) and nothing uses it.
Recommendation: state Theorem 6 for smooth forms and say so in the notebook. For §4 (M16, L^p) the data are again `f ∂̄χ`.

## Imports
M01, M02, M07, M08, M09, and M06 for the last field of `IsGoodPair`.

## Definitions [S]
```lean
def HasCompactDbar (V : Set X) : Prop :=      -- Lemma 3
  ∀ K ⊆ V, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ η : Form01 X, η.IsSmoothOn V →
    (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X, ∀ x ∈ e.source ∩ V, x ∉ K → η.coeff e x = 0) →
    ∀ B : ℝ, 0 ≤ B → (∀ x ∈ V, η.len V x ≤ ENNReal.ofReal B) →
    ∃ u : X → ℂ, IsSmoothOn V u ∧ SolvesDbar V u η ∧ ∀ x ∈ V, ‖u x‖ ≤ C * B
def HasBlaschke (V : Set X) : Prop :=         -- Proposition 4, the part that is used
  ∀ z ∈ V, ∃ h : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h V ∧ h z = 0 ∧ (∃ C : ℝ, ∀ x ∈ V, ‖h x‖ ≤ C) ∧
    ∀ ε > 0, ∃ c > 0, ∀ w ∈ V, ENNReal.ofReal ε ≤ hypEDist V z w → c ≤ ‖h w‖
def HasDbarSup (V : Set X) (φ : X → ℝ) (C : ℝ) : Prop :=     -- Theorem 6
  ∀ η : Form01 X, η.IsSmoothOn V → ∀ B : ℝ, 0 ≤ B →
    (∀ x ∈ V, η.len V x ≤ ENNReal.ofReal (B * Real.exp (φ x))) →
    ∃ u : X → ℂ, IsSmoothOn V u ∧ SolvesDbar V u η ∧ ∀ x ∈ V, ‖u x‖ ≤ C * B * Real.exp (φ x)
structure IsGoodPair (S : FiniteSurface X) (φ : X → ℝ) (μ : Measure X) : Prop where
  isCompact_closure : IsCompact (closure S.carrier)
  hasFunction : HasFunction (closure S.carrier)      -- M02; hypothesis of the theorems of M03, M04
  weight : IsWeight S.carrier φ μ
  bounded : HasBoundedLaplacian S.carrier μ
  compactDbar : HasCompactDbar S.carrier
  blaschke : HasBlaschke S.carrier
```
Here `Form01.len`, `SolvesDbar`, `dbarForm`, `IsSmoothOn V u` (= `ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ u V`) are the names of the skeleton; in M01 (posted later) they are `Form01.length`, `IsDbarSol`, `Form01.dbar` and smoothness in all charts. Use the names of M01. (The skeleton writes `η` because `ω` is a token of `open scoped ContDiff`.)

## Theorem 6
**D1 [S].** `theorem theorem6 (h : IsGoodPair S φ μ) : ∃ C : ℝ, 0 < C ∧ HasDbarSup S.carrier φ C`.
*Proof.* Notation: `ψ_i` the collars, `(φ_i, μ_i)` associated weights (M08), `inner_i < ρ₁ < ρ₂ < ρ₃ < 1` (depending on `i`), `D = ball 0 1`. Fix smooth functions of `|ζ|²` (`smoothCutoff`): `κ_i = 0` for `|ζ| ≤ ρ₁`, `= 1` for `|ζ| ≥ ρ₂`; `χ_i = 0` for `|ζ| ≤ ρ₂`, `= 1` for `|ζ| ≥ ρ₃`.
Constants: `k` from N1 with `t = ρ₁`: `k⁻¹·2/(1-|ζ|²) ≤ κ_S := hypDensity S ψ_i ≤ k·2/(1-|ζ|²)`; `C₂`: `|φ_i∘ψ_i - φ| ≤ C₂` on `funnel i ρ₁`; `C₁` from `dbar_sup_disc`. All are maxima over `i`, and none depends on η.
Let `η, B` be given.
1. *Transfer.* `w_i(ζ) = κ_i(ζ) · η.coeff ψ_i (ψ_i.symm ζ)` for `|ζ| > inner_i`, and 0 otherwise: smooth on `D`. The paper restricts η to the funnel sharply; a smooth `κ_i` keeps the data smooth. As `|coeff| = len · κ_S` (M01), `|w_i|(1-|ζ|²) ≤ B e^{φ}·2k ≤ 2k e^{C₂} B e^{φ_i}`.
2. *Disc.* `dbar_sup_disc`: `u_i` smooth on `D`, `dbar u_i = w_i`, `|u_i| ≤ B₁ e^{φ_i}`, `B₁ = 2k e^{C₂}C₁B`.
3. *Cut off.* `ũ_i = (χ_i u_i)∘ψ_i` on `source_i ∩ S`, 0 elsewhere in `S`: smooth on `S`. `|ũ_i| ≤ e^{C₂}B₁ e^φ`.
4. *Remainder.* `η_k = η - Σ_i ∂̄ũ_i`. In the chart `ψ_i`: `coeff = (1-χ_i) coeff η - u_i dbar χ_i` (where `χ_i ≠ 0` one has `κ_i = 1`; different collars are disjoint). So `η_k = 0` where `|ψ_i| > ρ₃` for some `i`, i.e. off
`K = closure S \ ∪_i {x ∈ source_i : |ψ_i x| > ρ₃}`, compact and contained in `S` (N5). Its length is `≤ B e^φ + e^{C₂}B₁e^φ · m₀`, `m₀ = sup |dbar χ_i|/κ_S ≤ k sup|dbar χ_i|/2`. So `len η_k ≤ B₂ e^φ`, `B₂ = C₃B`, `C₃ = 1 + 2k e^{2C₂}C₁m₀`.
(In the paper `sup⟨w_k⟩e^{-φ} ≤ sup⟨w⟩e^{-φ}`; the constant `C₃` is missing.)
5. *Core.* `f` from Lemma 5 for this `K`: `|f| ≤ C₄e^φ` on `S`, `f ≠ 0` on `K`; by compactness and continuity `|f| ≥ c₄ e^φ` on `K`. `f⁻¹ • η_k` (0 off `K`) is smooth on `S`: near a point of `K`, `f ≠ 0`; off `K`, closed, it is 0. Its length is `≤ B₂/c₄`. Lemma 3 for `K`, constant `C_K`:
`v₀` smooth, `∂̄v₀ = f⁻¹η_k`, `|v₀| ≤ C_K B₂/c₄`. Put `v = f v₀`: `∂̄v = η_k`, `|v| ≤ C₄C_KB₂/c₄ · e^φ`. This is (2.2). `K` and `f` are chosen before η.
6. `u = Σ_i ũ_i + v`; at each point at most one `ũ_i ≠ 0`. `|u| ≤ C B e^φ` with `C = 2k e^{2C₂}C₁ + C₄C_KC₃/c₄` (add 1 to have `0 < C`). ∎ 220 lines.

**D2 [S] (the form that is used).**
```lean
theorem HasDbarSup.exists_holomorphic {V : Set X} (hV : IsOpen V) {C : ℝ} (h : HasDbarSup V φ C) {p : X → ℂ}
    (hp : IsSmoothOn V p) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x ∈ V, dbarLen V p x ≤ ENNReal.ofReal (B * Real.exp (φ x))) :
    ∃ f : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ ∀ x ∈ V, ‖f x - p x‖ ≤ C * B * Real.exp (φ x)
```
*Proof.* `η = dbarForm p`; `u` from `h`; `f = p - u`, `∂̄f = 0`. ∎ 25 lines. The sign is automatic: in Prop. 7 and Thm. 13 the holomorphic function is `fχ - u`, not `u - fχ`.

**D3 (thick cut-offs).** `τ(ζ) = 2 artanh |ζ|`. For `t ∈ (inner_i,1)`, `s ≥ τ(t)`, `T ≥ 1`: `χ = χ_{i,s,T} : X → ℝ`, `χ = Θ((τ(ψ_i x) - s)/T)` in the funnel, 0 elsewhere in `S`, `Θ = Real.smoothTransition`. Then `χ` is smooth on `S`, `0 ≤ χ ≤ 1`, `χ = 1` for `τ ≥ s+T`, `χ = 0` for `τ ≤ s`,
and for `f` holomorphic on `funnel i t` with `|f| ≤ N e^φ` where `τ(ψ_i) ≥ s`: `dbarLen S (χf) ≤ (ℓ k/(2T)) N e^φ`, `ℓ = sup|Θ'|`, `k` from N1 for `t`.
*Proof.* `dbar(χf) = f dbar χ`. `|dbar τ| = ½|∇τ| = ½·2/(1-|ζ|²)`, so `|dbar χ| ≤ (ℓ/T)/(1-|ζ|²)`; divide by `κ_S ≥ k⁻¹·2/(1-|ζ|²)`. `τ` is smooth away from `ζ = 0`. `ℓ < ∞`: `Θ'` is continuous and vanishes off `[0,1]`. ∎ 70 lines.
Used in M11 and three times in M12.

**D4 [S] (the disc).** `theorem isGoodPair_unitDisc (hρ : ρ ∈ Ioo 0 1) (h : IsDiscWeight φ μ) : IsGoodPair (unitDisc ρ hρ) φ μ`.
*Proof.* Closure `closedBall 0 1`; `HasFunction`: `H = id`. Weight and bounds: M08, E7. `HasCompactDbar (ball 0 1)`: η with coefficient `g`, zero off `K ⊆ closedBall 0 r`, extended by 0 is smooth with compact support; `u = TauCeti.cauchyTransform g` (`AnalysisToolkit.dbar_cauchyTransform`, `HasCompactSupport.contDiff_cauchyTransform`);
`|g| ≤ 2B/(1-r²)`, so `|u| ≤ 2·(2B/(1-r²))·2` (`norm_cauchyTransform_le_of_support_subset` with `r, R ≤ 1`). `HasBlaschke`: `h = discInvolution z`, `|h(w)| = tanh β(z,w)`, `c = tanh(ε/2)` (N8). ∎ 80 lines.

**D5.** For `S` in a compact `X`: `HasCompactDbar S.carrier` from `exists_dbar_operator` (M02): given η smooth on `S` and zero off `K`, replace its coefficients by 0 off `S`: smooth on `univ` (`K` closed), `IsAdm K` (M01, 3); the second bound of M02 gives `C = 12 m`. With M06 this gives `IsGoodPair` for every
weight with bounded Laplacian. 40 lines, belongs here or in M15.

**D6 (all `p`, asked by M16).** M16 would like Theorem 6 with a parameter `p ∈ [1,∞]`. The proof is the same: step 2 gives one `u_i` for all `p` (M07, D2), steps 3, 4 and 6 are multiplications by bounded functions, step 5 needs the `L^p` bound of the operator of Lemma 3 on `K` (M16-N5, not in M02 now). Decide before writing
M10: if N5 is available, state `HasDbarSup` with an abstract norm; if not, write M10 as here.

## Interface
`IsGoodPair`, `theorem6`, `HasDbarSup.exists_holomorphic`, the cut-offs D3, `isGoodPair_unitDisc`.

## Needs
Those of M09, and: `len` does not depend on the chart and `ofReal |coeff e x| = len · hypDensity V e x` (M01); **M02 must be stated for `V = S.carrier` as `HasCompactDbar`** (a `C` depending on `K` only); **M06 as `HasBlaschke`**.

## Size and risks
About **490 lines**. Risk: bookkeeping of forms in step 4. No mathematical risk.

## Attack
- `K ⊆ S`: a point of `closure S \ S` is on the frontier, so `|ψ_i| = 1 > ρ₃` for some `i`: it is removed. `K` closed: the removed sets are open in `X`.
- Is `C` independent of η, B? Yes: `f`, `K`, the cut-offs are fixed first. `B = 0`: then `η = 0` and `u = 0` is allowed by the estimates.
- The case where φ is not bounded below: never used; φ is continuous on compact subsets of `S` only.
- Circularity: Lemma 5 uses `HasCompactDbar` only, not Theorem 6. Good.
- Theorem 6 as printed is correct. Errata: missing constant (step 4); `∂ū` should be `∂̄u`. Proved on paper, given the Needs.
