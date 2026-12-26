# Blueprint: overview (M01-M16 reviewed: reviews rv2, rv3, rv4; M17: rv7, rv8)

Rule of the owner: follow the argument of the paper, prove everything down to the axioms unless the quoted literature is very heavy. Deviations are listed at the end and in NOTEBOOK.md.
Paper: `literature/2008BLMS.pdf` (authoritative). Definitions: `FiniteRiemannSurfaces/Defs.lean`, reviewed in `reviews/rv1_defs.md`.

| Module | Content | Paper | Depends on | Source of the proof |
|---|---|---|---|---|
| M01 Forms | (0,1)-forms by coefficients in charts, length, the equation (strong and weak) | §2 | Defs | new |
| M02 Lemma3 | bounded linear solution for data with compact support | Lemma 3 | M01 (Cousin.lean: also M03) | scratch/lemma3_route.md (hard steps compiled) |
| M03 Metric | basic facts of the Kobayashi distance and density; the disc; Schwarz-Pick; measurability | §1, §2.1 | M01 | new |
| M04 Collar | near each end the metrics of S and of the disc D_i are comparable and their quotient tends to 1; distances | §2.1 | M03 | localization, instead of the collar theorem |
| M05 Green | Perron family: Green function, symmetry not needed, comparison, estimate away from the pole, disc | §1, Prop. 4 | M01, M03, M04 | new; ideas of MR2297888 |
| M06 Blaschke | functions h_z with abs(log abs h_z + g(z,.)) < C | Prop. 4 | M02, M04, M05 | paper |
| M07 DiscTools | multiplier and dbar in the disc, ported from MR1949832; separated zeros | [13], [8] | library, M04 (Disc/Dbar) | vendored, port to v4.37 |
| M08 Extension | the disc weights phi_i of (2.1) and Definition 8 | (2.1), Def. 8 | M01, M03, M04 | paper |
| M09 Multiplier | f with abs f comparable to e^phi away from a separated zero set, no zeros in K | Lemma 5 | M02, M07, M08 | paper (Cousin II) |
| M10 Dbar | weighted sup estimate on S | Thm. 6 | M02, M06-M09, Norms | paper |
| M11 Interpolation | from the funnels to S | Prop. 7 | M06, M10 | paper |
| M12 WeakLimits | uniqueness sets, weak limits, sampling | Lemma 10 (corrected), Thm. 13, Lemma 14, Thm. 9 | M08-M10 | paper, with a repair |
| M13 DiscDensity | density theorems in the disc, sup norm, both directions, all p | [1, 9], [14] | M03-M05, M07, Norms | written: strict inequalities by moving the points, no weak limits |
| M14 Densities | (1.1) on S against the disc densities, core of S included | p. 885 | M01, M03-M05, M08, M13 (Basic, Kernel) | gap of the paper: averaging and barriers |
| M15 Main | Theorem 1 | Thm. 1 | M01-M14 | paper |
| M16 Lp | Theorems 16 and 17 | §4 | M15, LpNorm (after M10, M11, M13) | paper "mutatis mutandis" |
| M17 Solvable | the equation has a solution for every form | Lemma 3, first sentence | M01, M02, cut-offs of M10, M11 | new; as in the proof of Thm. 6 |

## Known deviations and gaps
- N-01: factor 1/pi in (1.1). N-02: the core of S in the sup and inf.
- Lemma 10 is false as printed ("all" must be "at least one"), so the deduction of Theorem 9 needs a repair (M12).
- Lemma 3, first sentence (any form, no bound) is not used in the paper with that generality. Added later: [`M17_Solvable.md`](M17_Solvable.md), N-12.
- The disc density theorems are quoted by the paper; no finished project has them in sup norm. M13 proves them; no hypothesis from the literature is needed.
