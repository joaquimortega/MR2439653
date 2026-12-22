# M05 Green: the Perron family and the Green function of an open set

File `FiniteRiemannSurfaces/Green.lean` (split `Green/Subharmonic`, `Green/Perron`, `Green/Compare`, `Green/Weak`). Paper: definition of `g_r` in §1, properties used in Prop. 4 and p. 885.
[T] = statement type-checked in `scratch/bpA_Interface.lean` (also `green_le_circleAverage`, `green_weak`, `green_weak_eq`, `exists_green_le_log`, `exists_le_green`, `exists_integral_green_le`, that is G2-G5); [C] = compiled without `sorry` in `scratch/bpA_Core.lean`. Everything else: complete paper proofs, not compiled.

## Notes
- **G1-G6 of M14 are all true and proved here on paper**, in the form asked. G3 holds for every open `V ⊆ S`, with no regularity of `∂V` and for every radius (§12). G4 and G5 are uniform in `z` as asked.
- `STATE.md` says that Tau Ceti has no subharmonic functions and no Perron method. It has both, in Euclidean spaces (`TauCeti.SubharmonicOn`, `TauCeti.perronFamily`, `harmonicOnNhd_perronSolution`, `Analysis/PDE/Perron/Basic.lean`). They do not apply on a surface, and the steps we need are private there, but these tools can
  be used: `exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`, `harmonicOnNhd_iSup_of_monotone`, `eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen`, `harmonicOnNhd_update_limUnder_of_isBoundedUnder`. `MR2297888/UnavoidableBalls` is not needed.
- The definition `green V z w = ⨆ v : perronFamily V z, v.val w` is usable: for `w ≠ z` the family is bounded above when `V ≠ univ` and `V` carries a bounded nonconstant holomorphic function. At `w = z` the real supremum is not finite, so `green V z z = 0` (`green_self`): `green_nonneg` and `green_mono` hold for all `w`; the statements about size (`green_pos`, `green_le_of`, the logarithm) need `w ≠ z`. For `w ∉ V` the value is `0`.
- `V` need **not** be connected, nor its boundary regular. `green V z` is lower semicontinuous on `X \ {z}` and continuous on `V \ {z}`; continuity at `∂V` is false in general and not claimed.
- Symmetry is not proved; no module asks for it. The paper takes the bound away from the pole, uniform in `z`, from [4, Thm 5.5]; here it is proved (§8).

## Imports
Modules. M01 (`HasFunction`, `IsHarmonicOn`), M03 ((8), (8'), (9), (11)), and M04 (4: `hypEDist_collar`, `hypDisc_collar`; 8: `area_hypDisc`, `IsHypArea`) for 8, 9, 13. M04 does not use M05. `Green/Subharmonic`, `Green/Perron` need only M01.

## Hypotheses of all statements
`X : Type`, `[IsManifold 𝓘(ℂ) 1 X] [T2Space X] [PreconnectedSpace X]`; `V` open, `V ≠ univ`, `HasFunction V` (M01), `z ∈ V`; in 11 and 12 `HasFunction (closure V)`. For `V ⊆ S`, `S` a finite surface with `HasFunction (closure S.carrier)`, all this holds (`HasFunction` is monotone; `S ≠ univ`, as there are points with `‖ζ‖ = 1`). For `V ⊆ 𝔻`, `X = ℂ`: `H = id`.
Notation: `τ = chartAt ℂ z`, `F_V = perronFamily V z`, `g = green V z`, `ρ(·,·) = pseudoHyperbolicExpr`.

## Interface
```lean
-- `IsHarmonicOn` is defined in M01
theorem IsSubharmonicOn.le_of_compact {W} (hW : IsOpen W) (hne : W ≠ univ) (hΦ : IsSubharmonicOn Φ W)                                              -- [C] maximum principle
  (h : ∀ m' > m, ∃ K ⊆ W, IsCompact K ∧ ∀ x ∈ W \ K, Φ x ≤ m') {x} (hx : x ∈ W) : Φ x ≤ m
theorem IsSubharmonicOn.le_circleAverage (h : IsSubharmonicOn u U) (he : e ∈ charts X) (hr : 0 < r) (hb : closedBall c r ⊆ e.target ∩ e.symm ⁻¹' U) :
  u (e.symm c) ≤ Real.circleAverage (u ∘ e.symm) c r
theorem bddAbove_perronFamily … (hw : w ≠ z) : BddAbove (range fun v : perronFamily V z ↦ v.val w)                                                  -- [T]
theorem green_self (hz : z ∈ V) : green V z z = 0                          -- compiled in bpA_Interface, no other hypothesis
theorem green_nonneg … (hz : z ∈ V) (w : X) : 0 ≤ green V z w                                                                                               -- [T] G1
theorem green_eq_zero (hw : w ∉ V) : green V z w = 0                                                                                               -- [T] G1
theorem green_mono (h : V ⊆ V') (V' with the hypotheses) (hz : z ∈ V) (w : X) : green V z w ≤ green V' z w                                                  -- [T] G1
theorem isHarmonicOn_green : IsHarmonicOn (green V z) (V \ {z})                                                                                     -- [T] G2
theorem green_pos (hc : IsPreconnected V) (hw : w ∈ V) (hwz : w ≠ z) : 0 < green V z w                                                              -- [T]
theorem green_le_of (hΦ : IsHarmonicOn Φ (V \ {z})) (h0 : ∀ x ∈ V \ {z}, 0 ≤ Φ x) (hc : ∀ᶠ x in 𝓝[≠] z, c ≤ Φ x + Real.log ‖τ x - τ z‖) : ∀ x ∈ V \ {z}, green V z x ≤ Φ x        -- [T]
theorem exists_harmonic_green_add_log (k holomorphic on V, zero only at z, simple) : ∃ u, IsHarmonicOn u V ∧ ∀ w ∈ V, w ≠ z → u w = green V z w + Real.log ‖k w‖        -- [T]
theorem green_chart_disc (he : e ∈ charts X) (ha : ‖a‖ < 1) (hT : T ∈ Ioc 0 1) (hsub : D ⊆ e.target) (hne : e.symm '' D ≠ univ) (ζ ∈ D, ζ ≠ a) :     -- G6; M13 N3
  green (e.symm '' D) (e.symm a) (e.symm ζ) = Real.log (T / pseudoHyperbolicExpr ζ a)          -- D = {ζ | ‖ζ‖ < 1 ∧ pseudoHyperbolicExpr ζ a < T}; T = tanh (R/2) gives gR R
theorem green_le_circleAverage (he : e ∈ charts X) (hr : 0 < r) (hb : closedBall c r ⊆ e.target) (hz : z ∉ e.symm '' closedBall c r) :                -- G2, also across ∂V
  green V z (e.symm c) ≤ Real.circleAverage (green V z ∘ e.symm) c r
theorem measurable_green (he : e ∈ charts X) : Measurable ((e.target \ {e z}).indicator (green V z ∘ e.symm))      -- and LocallyIntegrableOn (green V z ∘ e.symm) e.target
theorem green_weak (he : e ∈ charts X) (hE : ContDiff ℝ (⊤ : ℕ∞) E) (hcs : HasCompactSupport E) (hs : tsupport E ⊆ e.target) (h0 : ∀ ζ, 0 ≤ E ζ) :     -- G3
  -∫ ζ, green V z (e.symm ζ) * Δ E ζ ≤ 2 * π * (if z ∈ e.source then E (e z) else 0)
theorem green_weak_eq (the same, hs : tsupport E ⊆ e.target ∩ e.symm ⁻¹' V, no sign of E) : equality                                                 -- G3
-- finite surfaces: `hc : IsCompact (closure S.carrier)`, `hH : HasFunction (closure S.carrier)`
theorem FiniteSurface.exists_green_le_log : ∃ C ≥ (0 : ℝ), ∀ V ⊆ S.carrier, IsOpen V → ∀ z ∈ V, ∀ w ∈ S.carrier, w ≠ z →
  green V z w ≤ max 0 (Real.log ((hypEDist S.carrier z w).toReal)⁻¹) + C
theorem FiniteSurface.exists_green_le (hε : 0 < ε) : ∃ C, ∀ V ⊆ S.carrier, IsOpen V → ∀ z ∈ V, ∀ w, ENNReal.ofReal ε ≤ hypEDist S.carrier z w → green V z w ≤ C        -- [T] G1
theorem FiniteSurface.green_hypDisc_collar (i) (hR : 0 < R) (hε : 0 < ε) : ∃ t ∈ Ioo (S.inner i) 1, ∀ x ∈ S.funnel i t, ∀ r ∈ Ioc 0 R, ∀ y ∈ S.funnel i (S.inner i), y ≠ x →   -- [T]
  0 ⊔ log (tanh (r / (2 * (1 + ε))) / ρ(y,x)) ≤ green (hypDisc S.carrier x r) x y ∧ green (hypDisc S.carrier x r) x y ≤ 0 ⊔ log (tanh ((1 + ε) * r / 2) / ρ(y,x))
theorem FiniteSurface.exists_integral_green_le (hA : IsHypArea S.carrier A) :                                                                         -- G4
  (∀ K ⊆ S.carrier, IsCompact K → ∃ C : ℝ≥0, ∀ z ∈ S.carrier, ∫⁻ w in K, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C) ∧
  ∀ a : ℝ, ∃ C : ℝ≥0, ∀ z ∈ S.carrier, ∫⁻ w in hypDisc S.carrier z a, ENNReal.ofReal (green S.carrier z w) ∂A ≤ C
theorem FiniteSurface.exists_le_green (hK : IsCompact K) (hKS : K ⊆ S.carrier) :                                                                     -- G5
  ∃ r₁ κ : ℝ, 0 < κ ∧ ∀ r ≥ r₁, ∀ z ∈ K, ∀ w ∈ K, w ≠ z → κ ≤ green (hypDisc S.carrier z r) z w
```

## Proofs

**1. Harmonic functions on the surface.** (a) If `u : ℂ → ℝ` is harmonic at `φ a` and `φ` is analytic at `a`, then `u ∘ φ` is harmonic at `a`. *Proof.* On a ball around `φ a`, `u = Re F`, `F` analytic (`InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq`), so `u ∘ φ = Re (F ∘ φ)` near `a`; `AnalyticAt.harmonicAt_re`, `harmonicAt_congr_nhds`. (Mathlib has no such lemma.)
(b) So `IsHarmonicOn u U` can be checked with one chart around each point. (c) If `k` is holomorphic and not zero on `U`, `log‖k‖` is harmonic (`AnalyticAt.harmonicAt_log_norm`). (d) `IsHarmonicOn u U` implies `IsSubharmonicOn u U` and `IsSubharmonicOn (-u) U` (`HarmonicOnNhd.circleAverage_eq`).
(e) `IsSubharmonicOn` is closed under `+`, `c·` (`c ≥ 0`), `max`: `Real.circleAverage_add`, `circleAverage_mono`; the functions are continuous on small circles, so circle integrable. (f) The behaviour at the pole may be read in any chart `e` at `z`: `log(‖τ x - τ z‖/‖e x - e z‖)` is bounded near `z` (derivative of the transition `≠ 0`). (100 lines)

**2. Maximum principle `le_of_compact`** [C]. *Proof.* If `Φ x > m`, take `m < m' < Φ x` and `K`. `Φ` has a maximum `M > m'` on `K`, which is its maximum on `W`. `A = {y ∈ K | Φ y = M}` is closed. It is open: for `y ∈ A` and small `r`, `M = Φ y ≤` the average of `Φ` on the circle of radius `r` in the chart, and `Φ ≤ M` there; by continuity `Φ = M` on the circle
(`eqOn_sphere_of_le_circleAverage` [C]); so `Φ = M` on a disc, which lies in `K` since `Φ ≤ m' < M` on `W \ K`. `X` is connected: `A = X`, against `W ≠ univ`. ∎ (compiled, 75 lines)
Use: "`Φ ≤ m` near the ideal boundary of `W`" is checked by exhibiting `K`.

**3. Poisson modification.** Let `e ∈ charts X`, `r > 0`, `closedBall c r ⊆ e.target`, `B = e.symm '' closedBall c r`, `B° = e.symm '' ball c r`. For `v` continuous on `B` let `h` be harmonic on `ball c r`, continuous on `closedBall c r`, `h = v ∘ e.symm` on the sphere (`exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`), and `P v = h ∘ e` on `B`, `v` elsewhere.
(a) *If `v` is subharmonic on an open set containing `B`, then `v ≤ P v`.* `Φ = v - h∘e` is subharmonic on `W = B°`; for `m' > 0`, `K = {x ∈ B | Φ x ≥ m'}` is compact and inside `B°`, as `Φ = 0` on the circle. `B° ≠ univ` (the circle is not empty). 2 gives `Φ ≤ 0`.
(b) *`IsSubharmonicOn.le_circleAverage`*: `u(e.symm c) ≤ h(c) =` average of `h` `=` average of `u ∘ e.symm` (`HarmonicContOnCl.circleAverage_eq`). So the inequality holds for *all* closed discs in *all* charts, although the definition uses only `chartAt` and small `r`.
(c) *`P` is monotone* (maximum principle for `h - h'`), and `P v` is harmonic on `B°`.
(d) *If `v ∈ F_V`, `B ⊆ V \ {z}`, then `P v ∈ F_V`.* Continuous: glue on `B` and the closure of its complement. Subharmonic: in `B°` harmonic; outside `B` it is `v` near the point; for `x` on the circle, `P v x = v x ≤` average of `v ≤` average of `P v`. Zero off the compact `K_v ∪ B`. Near `z` unchanged. ∎ (150 lines)

**4. First properties.** `0 ∈ F_V` (`log‖τ x - τ z‖ ≤ 0` near `z`; `K = ∅`). `v, v' ∈ F_V` ⇒ `max v v' ∈ F_V`. `green_eq_zero`: `w ∉ V` ⇒ `v w = 0` for all `v`, and the family is not empty. *Members are subharmonic on `X \ {z}`, not only on `V \ {z}`*: at a point not in `V`, `v = 0` near it, because `K_v` is closed. Hence `F_V ⊆ F_{V'}` for `V ⊆ V'`.
`green_nonneg`, `green_mono`, `w ≠ z`: `le_ciSup`, `ciSup_le` with 5; `w = z`: `green_self` (for `green_mono`, `z ∈ V ⊆ V'`).
*`green_self`* (compiled). For `c ≥ 0` let `v` be `c` at `z` and `0` elsewhere. `v ∈ F_V`: on `V \ {z}` it is `0`, so continuous, and `v x = 0 ≤` averages, as `v ≥ 0`; zero off the compact `{z}`; near `z`, `x ≠ z`, `v x + log‖τ x - τ z‖ ≤ 0`. So the values at `z` are not bounded above, and `Real.iSup_of_not_bddAbove` gives `0`. (70 lines in all)

**5. Comparison and finiteness.** *`green_le_of`.* Let `v ∈ F_V`, `v = 0` off `K_v`, `v + L ≤ C` near `z`, `L = log‖τ-τ z‖`; `η > 0`; `Ψ = v - (1+η)Φ`, subharmonic on `W = V \ {z}`. Near `z`: `Ψ ≤ C - L - (1+η)(c - L) = C - (1+η)c + ηL → -∞`; so there is an open `N ∋ z` with `Ψ ≤ 0` on `N \ {z}`. `K = K_v \ N` is compact in `W`; on `W \ K`: either in `N`, or `v = 0`
and `Ψ = -(1+η)Φ ≤ 0`. `W ≠ univ`. By 2, `v ≤ (1+η)Φ` on `W`; `η → 0`; sup over `v`. ∎ (50 lines)
*`bddAbove_perronFamily`.* `H, M` from `HasFunction V`, `M > 0`; `F = H - H z`, `|F| ≤ 2M` on `V`. **Claim: `v w ≤ log(2M/|F w|)` for `v ∈ F_V`, `w ∈ V`, `F w ≠ 0`.** `W = {x ∈ V | F x ≠ 0}` is open, `z ∉ W`. `Ψ = v - (1+η) log(2M/|F|)` is subharmonic on `W`. Off `K_v`: `Ψ ≤ 0`. Near `z`: `|F| ≤ C₁‖τ-τ z‖`, so
`Ψ ≤ C' - L + (1+η)L = C' + ηL ≤ 0` on some `N \ {z}`. On the compact `K_v \ N`, `v ≤ a` with `a ≥ 0`; where `0 < |F| ≤ δ := 2M e^{-a}`, `Ψ ≤ a - (1+η)a ≤ 0`. So with `K = {x ∈ K_v \ N | |F x| ≥ δ}`, compact in `W`, `Ψ ≤ 0` on `W \ K`. By 2 and `η → 0`, the claim.
If `w ∈ V`, `w ≠ z`, `F w = 0`: the zeros of `F` are isolated, so there is a closed disc in `V \ {z}` with centre `w` and `F ≠ 0` on its circle, and `v w ≤` its average there `≤ max_circle log(2M/|F|)` (3b), independent of `v`. If `w ∉ V`: `v w = 0`. ∎ (90 lines)
*Locally uniform form (with `HasFunction (closure V)`, `H` holomorphic on `W₀ ⊇ closure V`):* `g` is bounded on every compact `L ⊆ X \ {z}`. For `x ∈ L \ closure V`, `v = 0` near `x`. For `x ∈ L ∩ closure V` take a closed disc `B ⊆ W₀ \ {z}` with centre `x` and `F ≠ 0` on its circle: on the circle every `v ≤ max(0, log(2M/|F|))` (claim, or `v = 0` off `V`), and by 2 the same bound holds in `B`, since `v` is subharmonic on
`X \ {z}`. Finite cover. ∎ (30 lines)

**6. Harmonicity.** Let `x₀ ∈ V \ {z}`, `e = chartAt ℂ x₀`, `B = e.symm '' closedBall c r ⊆ V \ {z}`, `c = e x₀`. `exists_seq_tendsto_sSup` gives `v_n ∈ F_V`, `v_n x₀ → g x₀`; replace `v_n` by `max_{k≤n} v_k` (`partialSups`). `u_n = P v_n ∈ F_V` is increasing (3c), harmonic on `B°`, `v_n ≤ u_n ≤ g`. `U = ⨆ u_n` is harmonic on `B°` (`harmonicOnNhd_iSup_of_monotone`, bounded at `x₀`), `U ≤ g`, `U x₀ = g x₀`.
Claim `U = g` on `B°`. If `U x₁ < g x₁`, there is `v ∈ F_V` with `v x₁ > U x₁`. `u'_n = P (max v_n v)` is increasing, `≥ u_n`; `U' = ⨆ u'_n` is harmonic, `U ≤ U' ≤ g`, `U' x₀ = g x₀ = U x₀`. `U - U'` is harmonic, `≤ 0`, with value `0` at the interior point `x₀`: it is `0` on the ball (`eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen`). But `U' x₁ ≥ v x₁ > U x₁`. ∎ (130 lines)
Corollary: `g` is continuous on `V \ {z}`.

**7. The pole.** Let `r > 0`, `closedBall (τ z) r ⊆ τ(V)`, `B` its preimage.
*Below*: `b = max (log(r/‖τ-τ z‖)) 0` on `B`, `0` off `B`, belongs to `F_V`: inside, a `max` of harmonic functions; at the circle `b = 0 ≤` averages, as `b ≥ 0`; zero off `B`. So `g ≥ log(r/‖τ - τ z‖)` on `B° \ {z}`. (The same with any chart at `z`, by 1(f).)
*Above*: `m = max_{∂B} g`. For `v ∈ F_V`: `Ψ = v - m - (1+η) log(r/‖τ-τ z‖)` on `B° \ {z}` tends to `-∞` at `z` and is `≤ 0` on `∂B`; 2 gives `v ≤ m + (1+η) log(r/‖τ-τ z‖)`. So `g ≤ m + log(r/‖τ-τ z‖)`.
Hence `g + log‖τ-τ z‖` is bounded and harmonic on the punctured disc, and extends (`harmonicOnNhd_update_limUnder_of_isBoundedUnder`, `finrank ℝ ℂ = 2`).
*`exists_harmonic_green_add_log`*: `k ∘ τ.symm = (ζ - τ z) k₁`, `k₁ = dslope` holomorphic (`Complex.differentiableOn_dslope`), `k₁(τ z) ≠ 0` (the derivative). So `log‖k‖ - log‖τ-τ z‖` extends harmonically at `z`, and `u = g + log‖k‖` with the limit at `z` is harmonic on `V`.
*`green_pos`*: `Z = {w ∈ V \ {z} | g w = 0}` is open: `g ≥ 0` is harmonic with an interior minimum (strong maximum principle for `-g`). `V \ Z` is open: `g` is continuous on `V \ {z}`, and `g > 0` on `B° \ {z}`. `V` is preconnected and `z ∈ V \ Z`: `Z = ∅`. ∎ (180 lines)
*`green_chart_disc` (G6).* `L(ζ) = log(T/ρ(ζ,a))` is harmonic on `D \ {a}` (`ρ(·,a) = ‖φ_a‖`, `φ_a` holomorphic with the only zero `a`), `> 0`, and `L + log‖ζ - a‖` is bounded near `a`. `≤`: `green_le_of` with `Φ = L ∘ e`. `≥`: for `0 < T' < T`, `v = max(log(T'/ρ(e ·,a)), 0)` on `e.symm '' D`, `0` elsewhere, is in the family: zero off `e.symm '' {ρ(·,a) ≤ T'}`,
compact because it is the image of `closedBall 0 T'` (`T' < 1`) under the continuous `φ_a`. `T' → T`. ∎ (90 lines)

**8. Uniform upper bound `exists_green_le_log`.** By monotonicity take `V = S` (if `w ∈ S \ V` the value is `0`); `g_z = green S z`; `H, M` for `closure S`.
*(i) Core.* Let `z₀ ∈ S`. Claim: there are a neighbourhood `U` of `z₀` and `C` with the inequality for `z ∈ U`, `w ∈ S \ {z}`. `e = chartAt ℂ z₀`; `r > 0` with `B = e.symm '' closedBall (e z₀) r ⊆ S`, `H ≠ H z₀` on `B \ {z₀}`; `c = min_{∂B}|H - H z₀| > 0`; `U = {‖e z - e z₀‖ < r/2, |H z - H z₀| < c/2}`.
For `z ∈ U`, `x ∈ ∂B`: `|H x - H z| ≥ c/2`, so by the claim of 5 every `v ≤ C₁ := log(4M/c)` there (`C₁ ≥ 0`). On `S \ B`: `v ≤ C₁` by 2 with `K = {x ∈ K_v \ B° | v x ≥ m'}`, `m' > C₁`. On `B° \ {z}`, as in 7: `v ≤ C₁ + (1+η) log(2r/‖e x - e z‖)` (on `∂B` the logarithm is `≥ 0`: `‖e x - e z‖ ≤ 3r/2`).
So `g_z w ≤ C₁ + max 0 (log(2r/‖e w - e z‖))` on `B`, `≤ C₁` off `B`. With M03 (8) at `z₀` (`exists_local_comparison`: neighbourhood `U'`, constant `A`): for `z, w ∈ U'`, `d(z,w) ≤ A‖e w - e z‖`, so `log(1/‖e w - e z‖) ≤ log(1/d) + log A`; for `w ∈ B \ U'` and `z` in a smaller `U`, `‖e w - e z‖ ≥ c' > 0`. ∎
*(ii) Ends.* Fix `i`, `ρ_i < t₀ < t₀' < t₁ < 1`. Let `z ∈ E_i(t₁)`, `ζ₀ = ψ z`, `G₀(x) = -log ρ(ψ x, ζ₀) ≥ 0`. `m = max_{‖ζ‖=t₀} g_z`, `m' = max_{‖ζ‖=t₀'} g_z` (compact circles in `S \ {z}`).
 — *`m ≤ m'`*: `W = S \ {x ∈ source_i | t₀' ≤ ‖ζ_x‖ ≤ 1}` is open, `z ∉ W`. For `v ∈ F_S(z)`, `m'' > m'`: `K = {x ∈ K_v \ E_i(t₀') | v x ≥ m''}` is compact and misses the circle `‖ζ‖ = t₀'`, so `K ⊆ W`. By 2 `v ≤ m'` on `W`.
 — *On `E_i(t₀) \ {z}`*: `v ≤ (1+η)G₀ + m log‖ζ‖/log t₀`. The right side is harmonic off `z` and `≥ 0`; at `‖ζ‖ = t₀` it is `≥ m`; near `z` the difference tends to `-∞`; off `K_v`, `v = 0`. So `g_z ≤ G₀ + m log‖ζ‖/log t₀`.
 — *Conclusion*: at `‖ζ‖ = t₀'`: `m' ≤ G* + θm`, `θ = log t₀'/log t₀ ∈ (0,1)`, `G* = log((1 - t₀'t₁)/(t₁ - t₀'))` (`abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one`; `x ↦ (x - t₀')/(1 - t₀'x)` increases). So `m ≤ G*/(1-θ)`, **independent of `z ∈ E_i(t₁)`**. Off `E_i(t₀)`, `g_z ≤ m`; in it `g_z ≤ G₀ + m`.
 `G₀ ≤ log(1/d) + C`: M04 (4) with `R = 2`, `ε = 1`, `z ∈ E_i(t₂)`, `t₂ ≥ t₁`. If `β := hyperbolicDist ζ₀ ζ_w < 1`, `d ≤ 4β = 4 artanh ρ`, so `ρ ≥ tanh(d/4) ≥ d/8` (`d/4 ≤ 1`, `tanh x ≥ x/2` on `[0,1]`): `G₀ ≤ log(8/d)`. If `β ≥ 1`: `G₀ ≤ -log tanh 1`.
*(iii)* `S = core t₂ ∪ ⋃ E_i(t₂)`; finitely many `U` of (i) cover the compact `core t₂`; the largest constant. ∎ `exists_green_le`: `C(ε) = max 0 (log(1/ε)) + C`; `w ∉ S` gives `0`. (230 lines)

**9. `green_hypDisc_collar`.** M04 `hypDisc_collar` (with `t₀ = 0`): `ψ.symm '' D_𝔻(ζ_x, r/(1+ε)) ⊆ D_S(x,r) ⊆ ψ.symm '' D_𝔻(ζ_x,(1+ε)r)`, and `D_𝔻(a,r) = {ρ(·,a) < tanh(r/2)}`. By its last claim the outer disc `D = {ζ | 2β(ζ_x,ζ) < (1+ε)r}` satisfies `ρ_i < ‖ζ‖ < 1` on `D`, so `D ⊆ ψ.target` and `ψ.symm '' D ⊆ S ≠ univ`: the hypotheses of `green_chart_disc` hold for `D`, and for the inner disc. (The radius `(1+ε)r` may exceed `R`; this is why M04 takes `t` also for `R' = (1+ε)R`.)
Monotonicity (`green_mono`, for the inner disc, `D_S(x,r)`, the outer disc) and `green_chart_disc`. Outside the inner disc the lower bound is `0`; if `y ∉ D_S(x,r)` the value is `0`. ∎ (50 lines)

**10. `exists_le_green` (G5).** Fix `p ∈ S` and `R₀` with `K ⊆ V₀ := hypDisc S p R₀` (`d(p,·)` is continuous and finite on `K`). `V₀` is open and preconnected (M03). For `z ∈ K`, `r ≥ r₁ := 2R₀`: `V₀ ⊆ hypDisc S z r`. So it is enough that `inf_{z≠w∈K} green V₀ z w > 0`, and, `K` being compact, that each `z₀ ∈ K` has a neighbourhood `U` with `inf_{z∈U∩K, w∈K\{z}} green V₀ z w > 0`.
`e = chartAt ℂ z₀`, `e.symm '' closedBall (e z₀) (4r) ⊆ V₀`, `B = e.symm '' closedBall (e z₀) r`, `U = {‖e z - e z₀‖ < r}`. By 7 *below*, with centre `z` and radius `3r` in the chart `e`, `green V₀ z ≥ log(3r/‖e·-e z‖) ≥ log(3/2) =: c` on `B \ {z}`. Let `m = max_{∂B} green V₀ z₀ > 0`. For `v ∈ F_{V₀}(z₀)`, `Ψ = (c/m)v - green V₀ z` is subharmonic on
`W = V₀ \ B`; on `∂B` it is `≤ c - c = 0`, and `≤ 0` off `K_v`: by 2 (`K = {x ∈ K_v \ B° | Ψ ≥ m'}`, `m' > 0`) `Ψ ≤ 0`. So `green V₀ z ≥ (c/m) green V₀ z₀` on `V₀ \ B`, and on the compact `K \ B°` the function `green V₀ z₀` is continuous and positive (`green_pos`). ∎ (110 lines) If `K` has one point or none the claim is empty.

**11. Measurability, `green_le_circleAverage` (G2).** On `e.target \ {e z}`, `{g∘e.symm > q} = ⋃_v {v∘e.symm > q}` is open (each `v` is continuous on `X \ {z}`, by 4). So `g∘e.symm` is lower semicontinuous there, hence measurable. By 5 it is bounded on compacts of `e.target \ {e z}`, and by 7 `≤ m + log(r/|·-e z|)` near `e z`: locally integrable on `e.target`.
For `v ∈ F_V`, 3(b) on `X \ {z}`: `v(e.symm c) ≤` average of `v` `≤` average of `g` (bounded and measurable on the circle, so circle integrable). Sup over `v`. ∎ (50 lines) The inequality holds across `∂V` because the members vanish near the points off `V`.

**12. Weak equation (G3).** `a = e z` if `z ∈ e.source`.
*(i) Submean functions are weakly subharmonic.* Let `Ω ⊆ ℂ` be open, `M` continuous on `Ω` with `M b ≤ circleAverage M b s` for all `closedBall b s ⊆ Ω`; `E ∈ C_c^∞(Ω)`, `E ≥ 0`. Then `∫ M ΔE ≥ 0`. *Proof.* `L = tsupport E`, `0 < s < s₀ = dist(L, Ωᶜ)/2`, `A_sE(b) = circleAverage E b s`. By Fubini and translation (`M` replaced by `0` off the `s₀`-neighbourhood of `L`), `∫ M (A_sE - E) = ∫ (A_sM - M)E ≥ 0`.
And `4s^{-2}(A_sE - E) → ΔE` uniformly: Taylor of order 2 with remainder `≤ C s³`; the linear term has average `0`, and `½D²E(b)[se^{iθ},se^{iθ}]` has average `s²ΔE(b)/4`. All supports are in a fixed compact subset of `Ω`, where `M` is bounded: the limit passes. ∎ (110 lines)
 *Without Taylor:* mollify `M`; for smooth submean `M`, `ΔM ≥ 0`: if `ΔM(b) < 0`, then `-(M + ε|·-b|²)` has Laplacian `≥ 0` near `b` for small `ε`, and `le_setAverage_ball_of_laplacian_nonneg` (Tau Ceti) contradicts the submean inequality; then integrate by parts. Choose at the implementation.
*(ii) One member.* `v ∈ F_V`, `v ≥ 0` (replace by `max v 0`), `E ≥ 0`, `tsupport E ⊆ e.target`. If `z ∉ e.source`: (i) with `M = v∘e.symm`, `Ω = e.target`. If `z ∈ e.source`: `w = v∘e.symm + log|·-a|` satisfies `log|·-a| ≤ w ≤ C` near `a` (1(f)). For `δ, N > 0`, `M = max (w + δ log|·-a|) (-N)`: near `a` it is the constant `-N` (as `w ≤ C` and `δ log → -∞`), so with the value
`-N` at `a` it is continuous on `e.target`; it satisfies `IsSubharmonicOn` in `ℂ` (away from `a` a `max` of subharmonic functions, near `a` constant), and 3(b) with `X = ℂ` gives all closed discs. By (i) `∫ M ΔE ≥ 0`. On `tsupport E`, `|M| ≤ C + (1+δ)|log|·-a||`, integrable, uniformly in `N` and `δ ≤ 1`: dominated convergence, `N → ∞` and then `δ → 0`: `∫ w ΔE ≥ 0`.
`AnalysisToolkit.integral_log_norm_sub_mul_laplacian`: `∫ log|·-a| ΔE = 2πE(a)`. So `-∫ (v∘e.symm) ΔE ≤ 2πE(a)`. (90 lines)
*(iii) The supremum.* For each `q ∈ ℚ` countably many `v` give the same union `⋃_v {v∘e.symm > q}` in `ℂ` (`TopologicalSpace.isOpen_iUnion_countable`); so there are `v_n ∈ F_V` with `g∘e.symm = ⨆ v_n∘e.symm` on `e.target \ {a}`. Replace by `max(0,v_0,…,v_n)`: increasing, in `F_V`, `0 ≤ v_n ≤ g`, `v_n → g` pointwise off `a`. `g∘e.symm` is integrable on `tsupport E` (11): dominated convergence. ∎ (50 lines)
*(iv) Equality* when `tsupport E ⊆ e.target ∩ e.symm⁻¹'V`, any sign. If `z ∈ e.source`: `g∘e.symm = u - log|·-a|` off `a`, `u` harmonic on `e(V)` (7); `∫ uΔE = 0` (`integral_laplacian_smul_eq_zero_of_harmonicOnNhd`), and the log formula. If not, `g∘e.symm` itself is harmonic. ∎ (35 lines)

**13. `exists_integral_green_le` (G4).** By 8 and M04 (8), with `D_k = hypDisc S z e^{-k}`: `∫_{D_0} max(0, log(1/d(z,w))) dA ≤ Σ_{k≥0} (k+1) A(D_k) ≤ Σ (k+1) C e^{-2k} < ∞`, uniformly in `z`. Off `D_0`, `g_z ≤ C`; `A(K) < ∞` and `sup_z A(hypDisc S z a) < ∞`; `A(D_0)` is bounded too. The point `w = z` has area `0`. ∎ (45 lines)

## Attack
- *`W ≠ univ` in 2 is necessary* (constants on a compact `X`). For `V = X` compact the family is unbounded and `HasFunction V` fails.
- *The boundary of `V`.* `g` is never evaluated in the limit at `∂V`: 5, 7, 8, 10, 12 are done for members `v`, which vanish off a compact subset of `V`, and then the sup is taken. This is why irregular discs `D(z,r)` cause no trouble in G3.
- *G3, mass on `∂V`.* The inequality is strict in general: `Δg = -2πδ_z + (positive measure on ∂V)`. The positive measure has the good sign. Nothing is said about it.
- *`v → -∞` at `z`* is allowed by the definition; in 12 `max v 0` is used, so `w ≥ log|·-a|`.
- *Countable subfamily in 12(iii).* A countable set that attains the sup on a dense set would not be enough (`g` is only lower semicontinuous); the argument with rational levels gives it at every point.
- *Zero of `H - H z` of order `> 1`* in 5: the comparison function is larger; the inequality goes in the right direction.
- *G5 for all `z ∈ S`* would be false (the discs near the end shrink to the end); it is stated for `z ∈ K`, as M14 asks.

## Expected, not proved here
**G7 of M15** (Jensen inequality with weight and zeros, used only in the "way out" of M15) **[E]**: it needs a test of `log‖f‖ + φ - log|f|` against the members on all of `S`. Estimated 200 lines, no written proof.

## Size and risks
100+75+150+70+170+130+270+230+55+110+50+285+45 = **about 1740 lines** (100 compiled). Of these, 11-13 and G5 (490) are only for M14. Risks: 3(b) must come early, since `IsSubharmonicOn` is stated with `chartAt`; step 6 (`partialSups` of functions, instances); 12(i).
