# M17 The first sentence of Lemma 3: the equation has a solution for every form
Files `FiniteRiemannSurfaces/Lemma3/DiscSolvable.lean`, `FiniteRiemannSurfaces/Solvable.lean`; statements `FRS.Final.lemma3_solvable`, `lemma3_solvable_weak`, `lemma3_solvable_iff`. Depends on M01, M02 (`exists_dbar_operator`), the cut-offs near the ends and the compact core. Plan reviewed in `reviews/rv7_lemma3_solvable_plan.md`.

Paper, p. 878: "For any (0,1)-form ω, there is a solution u to the inhomogeneous Cauchy–Riemann equation ∂̄u = ω", with a reference to Scheinberg ([10, Prop. 7.1–7.4]) for open surfaces. For a finite surface neither that result nor Runge's theorem is needed. "Any form": smooth forms with smooth solutions; measurable, locally bounded
coefficients (`Form01.IsLocBddOn`) with continuous solutions in the sense of distributions; and local integrability of the coefficients is the exact condition for a solution in the sense of distributions.

**1. The disc** (`exists_isWeakDbarSol_ball`). `w` locally integrable in the unit disc. `r_n↑1`, `w_n=w·1_{|z|<r_{n+1}}`, `v_n` the Cauchy transform of `w_n`: locally integrable, `∂̄v_n=w_n` weakly, continuous if `w` is bounded on smaller discs. On `|z|<r_{n+1}` the difference `v_{n+1}-v_n` is a.e. a holomorphic function `h_n` (Weyl);
a Taylor polynomial `p_n` gives `|h_n-p_n|≤2^{-n}` on `|z|<r_n`. `v=v_0+∑(v_{n+1}-v_n-p_n)`: on `|z|<r_k`, `v-v_k` is a.e. a uniform limit of holomorphic functions, so `∂̄v=w` there.
**2. Product rule** (`isWeakDbarSol_mul_of_contDiffOn`). `∂̄(au)=a∂̄u+u∂̄a` weakly for `a` smooth: `∫au∂̄α=∫u∂̄(aα)-∫uα∂̄a`.
**3. The ends.** `ζ` the annular coordinate of the end `i`. Cut the coefficient of `ω` in `ζ` at `|ζ|>t₀`, extend it by `0` to the disc and solve there: `v_i`. `u_i=a_i·(v_i∘ζ)` with `a_i` a cut-off, `1` near the boundary curve and `0` near the inner side of the collar. `{t₀'≤|ζ|≤1}` is closed in `X`, so `u_i`, extended by `0`, solves
`∂̄u_i=a_iω+(v_i∘ζ)∂̄a_i` on `S`.
**4. The core.** `ω-∑∂̄u_i` vanishes off a compact set `K⊂S`. If the coefficients are bounded on compact sets it is admissible for `exists_dbar_operator`, which gives the last part of the solution.
**5. Smooth forms.** Let `u` be the continuous weak solution and `x∈S`; `χ` smooth with compact support in `S`, `1` near `x`. `exists_dbar_operator` applied to `χω` gives a smooth solution near `x`, and the difference with `u` is a continuous weak solution of `∂̄=0`, so holomorphic (Weyl). So `u` is smooth and solves the equation in the classical sense.
**6. Locally integrable forms.** Only 4 changes. A partition of unity on `K` subordinate to chart domains writes the remaining form as a finite sum of pieces with compact support in a chart. The Cauchy transform in the chart solves each piece and is holomorphic off its support (after a change on a null set); cut off, it leaves a smooth form with compact
support, for which 5 applies. Conversely, a weak solution has locally integrable data by definition.
