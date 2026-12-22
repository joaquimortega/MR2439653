# M01 Forms: (0,1)-forms on a Riemann surface and the equation dbar u = omega

File `FiniteRiemannSurfaces/Forms.lean`. Paper: §2 (length of a form, the equation in Lemma 3). Status of the proofs: **paper proofs, complete**; the statements marked [T] are type-checked in
`scratch/bpA_Interface.lean`; [C] = the lemma is compiled in `scratch/L3*.lean`.

## Notes on the statements
- The paper takes smooth forms in Lemma 3, but uses the solution in Theorem 6 for data of low regularity (products with weights that are only continuous). So there are two equations here: strong
  (`IsDbarSol`) and weak (`IsWeakSol`), and one class of data (`IsAdm`): measurable, locally bounded, zero off `K`.
- The real tangent bundle of a complex manifold is not used. A form is its family of coefficients in the charts of the maximal atlas, with the rule of change. `coeff e x` for `e` outside the maximal atlas, or
  `x ∉ e.source`, is junk; therefore **equality of forms is only useful as equality of these numbers for admissible `(e,x)`**. No lemma needs `ω = η` as structures.
- `charts X` is used instead of `atlas ℂ X` because the collars are only in the maximal atlas.

## Imports
`FiniteRiemannSurfaces.Defs`, `AnalysisToolkit.Complex.WeakDbar`, `AnalysisToolkit.Complex.Wirtinger.Basic`, `Mathlib.MeasureTheory.Function.Jacobian`,
`Mathlib.Geometry.Manifold.PartitionOfUnity`, `TauCeti.Geometry.Manifold.Complex.Analytic`.

## Interface  [T]
```lean
noncomputable abbrev charts : Set (OpenPartialHomeomorph X ℂ) := IsManifold.maximalAtlas 𝓘(ℂ) 1 X
@[ext] structure Form01 where
  coeff : OpenPartialHomeomorph X ℂ → X → ℂ
  change : ∀ e ∈ charts X, ∀ e' ∈ charts X, ∀ x ∈ e.source, x ∈ e'.source →
    coeff e x = coeff e' x * conj (deriv (e' ∘ e.symm) (e x))
instance : Zero (Form01 X);  instance : Add (Form01 X)              -- coefficientwise
def Form01.mulFun (a : X → ℂ) (ω : Form01 X) : Form01 X             -- a x * ω.coeff e x
def Form01.dbar [IsManifold 𝓘(ℂ) 1 X] (u : X → ℂ) : Form01 X         -- dbar (u ∘ e.symm) (e x)
def Form01.length (V : Set X) (ω : Form01 X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal ‖ω.coeff (chartAt ℂ x) x‖ / hypDensity V (chartAt ℂ x) x
def Form01.IsSmoothOn (ω : Form01 X) (U : Set X) : Prop :=
  ∀ e ∈ charts X, ContDiffOn ℝ (⊤ : ℕ∞) (ω.coeff e ∘ e.symm) (e.target ∩ e.symm ⁻¹' U)
structure Form01.IsAdm (K : Set X) (ω : Form01 X) : Prop where
  eq_zero : ∀ e ∈ charts X, ∀ x ∈ e.source, x ∉ K → ω.coeff e x = 0
  meas : ∀ e ∈ charts X, Measurable (e.target.indicator (ω.coeff e ∘ e.symm))
  bdd : ∀ e ∈ charts X, ∀ L ⊆ e.source, IsCompact L → ∃ M : ℝ, ∀ x ∈ L, ‖ω.coeff e x‖ ≤ M
def IsDbarSol (S : Set X) (u : X → ℂ) (ω : Form01 X) : Prop := ∀ e ∈ charts X, ∀ x ∈ e.source ∩ S,
  DifferentiableAt ℝ (u ∘ e.symm) (e x) ∧ AnalysisToolkit.dbar (u ∘ e.symm) (e x) = ω.coeff e x
def IsWeakSol (S : Set X) (u : X → ℂ) (ω : Form01 X) : Prop :=
  ∀ e ∈ charts X, IsWeakDbarSol (e.target ∩ e.symm ⁻¹' S) (u ∘ e.symm) (ω.coeff e ∘ e.symm)
```
and the lemmas 1-8.

**Names.** Agents B and C use in their skeletons `Form01.compat`, `Form01.len`, `SolvesDbar`, `IsSmoothOn V u` (`ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u V`). Fix one set of names before the implementation; my `change = compat`,
`length = len`, and `IsDbarSol S u ω` = `SolvesDbar S u ω` plus real differentiability in the charts (it follows from `IsSmoothOn S u`).

## Lemmas and proofs

**1. Transition maps.** For `e, e' ∈ charts X`, `x` in both sources, `z ↦ e' (e.symm z)` is `DifferentiableAt ℂ` at `e x` [C: `differentiableAt_transition`, L3Glue]; its derivative `δ(e,e',x)` is not `0` and
`δ(e',e,x) = δ(e,e',x)⁻¹`; for three charts `δ(e,e'',x) = δ(e',e'',x) δ(e,e',x)`.
*Proof.* Chain rule for `(e'' ∘ e'.symm) ∘ (e' ∘ e.symm)`, which is `e'' ∘ e.symm` near `e x` (`e'.left_inv` on the open set `e.symm ⁻¹' e'.source`; `Filter.EventuallyEq.deriv_eq`). With `e'' = e` the left side
is the derivative of the identity, `1`; so no factor is `0`. ∎ (25 lines)

**2. `dbar` is a form.** `change` for `Form01.dbar u`. *Proof.* If `u ∘ e'.symm` is real differentiable at `e' x`: `dbar_change` [C, L3Glue] (it is `AnalysisToolkit.dbar_comp_of_differentiableAt`). If not,
`u ∘ e.symm` is not real differentiable at `e x` either: otherwise `u ∘ e'.symm = (u ∘ e.symm) ∘ (e ∘ e'.symm)` near `e' x` would be, by Lemma 1. Then both `fderiv ℝ` are `0` (`fderiv_zero_of_not_differentiableAt`),
so both `dbar` are `0`. ∎ (25 lines)

**3. Algebra.** `(ω + η).coeff`, `(mulFun a ω).coeff` are `rfl` lemmas. `IsAdm K` is closed under `+` and under `mulFun a` when `a ∘ e.symm` is measurable and locally bounded on every chart target;
`IsAdm.mono (K ⊆ K')`. A form that is `IsSmoothOn univ` and zero off a **closed** `K` is `IsAdm K`.
*Proof of the last.* `meas`: the indicator on the open (so measurable) set `e.target` of a function continuous there: `ContinuousOn.measurable_piecewise` with the constant `0`. `bdd`: `L` compact in `e.source`, `e '' L` is compact in
`e.target`, and `ω.coeff e = (ω.coeff e ∘ e.symm) ∘ e` on `L`; use `IsCompact.exists_bound_of_continuousOn`. ∎ (40 lines)
`dbar` rules, at points where `u, v` are real differentiable in one chart (so in all): `dbar (u+v)`, `dbar (a·u)` for `a` holomorphic at the point `= a·dbar u` (`dbar_add`, `dbar_mul`,
`dbar_eq_zero_of_differentiableAt`). (20 lines)

**4. The length does not depend on the chart.** `∀ e ∈ charts X, x ∈ e.source → ω.length V x = ENNReal.ofReal ‖ω.coeff e x‖ / hypDensity V e x`.
*Proof.* M03 Lemma 3 (which needs only Defs and Lemma 1): `hypDensity V e x = hypDensity V e' x * ENNReal.ofReal ‖δ(e,e',x)‖`. By `change`, `‖coeff e x‖ = ‖coeff e' x‖ ‖δ‖` with `0 < ‖δ‖ < ∞`: cancel with
`ENNReal.mul_div_mul_right`. To keep M01 independent of M03, put M03 Lemma 3 in this file. ∎ (10 lines)
Also `length V (ω+η) ≤ length V ω + length V η` and `length V (mulFun a ω) x = ENNReal.ofReal ‖a x‖ * length V ω x` (10 lines).

**5. Upper bound of a coefficient by the length.** If `τ ∈ charts X`, `τ.source ⊆ V`, `x ∈ τ.source`, `0 < ρ`, `ball (τ x) ρ ⊆ τ.target`, then
`ENNReal.ofReal ‖ω.coeff τ x‖ ≤ ENNReal.ofReal (2/ρ) * ω.length V x`.
*Proof.* `hypDensity V τ x ≤ 2/ρ` by the disc `ζ ↦ τ.symm (τ x + ρ ζ)` [C: `isDisc_chart`, L3Glue]. By Lemma 4, `length = c/κ` with `κ ≤ 2/ρ`, `κ` finite. If `κ = 0` and `c > 0` the length is `∞` and the claim holds; if `c = 0`
trivial; if `0 < κ < ∞`, `c = κ · (c/κ)`. ∎ (15 lines)

**6. Weak equation on a union (glueing).** Let `Ω = ⋃ i, Ω i` be open sets in `ℂ`, `u` continuous on `Ω`, `g` locally integrable on `Ω`, and `IsWeakDbarSol (Ω i) u g` for all `i`. Then `IsWeakDbarSol Ω u g`.
*Proof.* The local integrability is given (`ContinuousOn.locallyIntegrableOn` for `u`). Let `α` be a test function, `L = tsupport α ⊆ Ω` compact. `SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_tsupport α) Ω`
gives smooth `β i`, locally finite, `tsupport (β i) ⊆ Ω i`, `Σ β i = 1` on `L`. By local finiteness and compactness only a finite set `J` of the `β i` is not zero on `L`
(`LocallyFinite.finite_nonempty_inter_compact`). Then `α = Σ_{i∈J} β i α` everywhere, each `β i α` is smooth with `tsupport ⊆ L ∩ Ω i`. Add the identities (`dbar_add`, `integral_finset_sum`; integrability: `u · dbar (β i α)` is continuous
with compact support after extension by `0`; `g · β i α` by `LocallyIntegrableOn` on the compact `L` and boundedness). ∎ (45 lines)

**7. Weak equation and change of variables.** Let `Ω, Ω' ⊆ ℂ` be open, `φ : OpenPartialHomeomorph ℂ ℂ` with source `Ω`, target `Ω'`, `φ` and `φ.symm` holomorphic. Let `v` be continuous on `Ω'`, `g` with
`Ω'.indicator g` measurable and `g` bounded on compact subsets of `Ω'`, and `IsWeakDbarSol Ω' v g`. Then `IsWeakDbarSol Ω (v ∘ φ) (fun z ↦ g (φ z) * conj (deriv φ z))`.
*Proof.* Local integrability: `v ∘ φ` is continuous; the second function is measurable on `Ω` and bounded on compacts. Let `α` be a test function in `Ω`, `ψ = φ.symm`, and
`β = Ω'.indicator (fun w ↦ α (ψ w) * deriv ψ w)`. `β` is smooth with compact support `⊆ φ '' tsupport α` (`contDiff_extend` [C]; `deriv ψ` is holomorphic). For `w ∈ Ω'`, by `dbar_comp_of_differentiableAt` and `dbar (deriv ψ) = 0`,
`dbar β w = dbar α (ψ w) · conj(ψ' w) · ψ' w = dbar α (ψ w) · |ψ' w|²`. The change of variables `z = ψ w` (`integral_image_eq_integral_abs_det_fderiv_smul`, with `|det_ℝ (fderiv ℝ ψ w)| = ‖ψ' w‖²`) gives
`∫_Ω v(φ z) dbar α z dz = ∫_{Ω'} v(w) dbar α(ψ w) |ψ' w|² dw = ∫ v dbar β = -∫ g β = -∫_{Ω'} g(w) α(ψ w) ψ'(w) dw`.
Again the change `w = φ z`: `= -∫_Ω g(φ z) α(z) ψ'(φ z) |φ' z|² dz`, and `ψ'(φ z) = 1/φ' z`, `|φ'|² = φ' conj φ'`, so it is `-∫_Ω g(φ z) conj(φ' z) α z dz`. All integrals over `ℂ` equal the integrals over `Ω` or `Ω'`, since the
test functions vanish outside. ∎ (80 lines; for the determinant look at the proof in `TauCeti/Analysis/Complex/Conformal/Area.lean`, not compiled in the store: copy the two lines, do not import)

**8. Weak and strong.** (a) If `IsDbarSol S u ω`, `u ∘ e.symm` is `C¹` on `e.target ∩ e.symm ⁻¹' S` for all `e`, then `IsWeakSol S u ω`: `isWeakDbarSol_of_contDiffOn`, and `IsWeakDbarSol.congr` on the open set. (b) If `IsWeakSol S u 0` and
`ContinuousOn u S`, `S` open, then `MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u S`: `IsWeakDbarSol.differentiableOn` (Weyl's lemma) in each `chartAt`. (c) `IsWeakSol` is additive, and `IsWeakSol S u ω`, `H` holomorphic on `S` imply
`IsWeakSol S (H·u) (mulFun H ω)`: `IsWeakDbarSol.add`, `.mul_of_differentiableOn`. (d) To check `IsWeakSol S u ω` (`u` continuous on `S`, `ω` admissible) it is enough to have an open cover `S = ⋃ V_j` and charts `τ_j` with
`V_j ⊆ τ_j.source` and the weak equation in `τ_j` on `τ_j(V_j)`: for another chart `e`, Lemma 7 on `V_j ∩ e.source` with `φ = τ_j ∘ e.symm` and `change`, then Lemma 6. ∎ (60 lines)

## Size and risks
330 lines. Risk: low. Lemma 7 is the only one with measure theory; instance problems with `Measurable (indicator …)` are the likely delay. No unproved step.
