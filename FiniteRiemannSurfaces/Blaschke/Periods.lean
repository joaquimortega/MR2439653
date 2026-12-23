/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FiniteRiemannSurfaces.Blaschke.Cover
public import FiniteRiemannSurfaces.Cousin

/-!
# Holomorphic functions without zeros with prescribed logarithm (blueprint M06, parts C to E)

For a harmonic function `u` on `S` there is a holomorphic function `f` without zeros with
`|log ‖f‖ - u|` bounded by a constant that does not depend on `u`. The local harmonic conjugates of
`u` differ by constants; these constants satisfy linear equations with integral coefficients, and
each integral solution is realised by a bounded Cousin problem.
-/

@[expose] public section

open Set Metric Filter Topology TauCeti
open scoped Manifold ComplexConjugate

namespace FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace CollarCover

variable {S : FiniteSurface X} (V : CollarCover S)

/-- The indices of the unknowns: the constants on the intersections of two balls, on the
intersections of a ball with a set around a boundary curve, and the coefficients of `log |ζ|`. -/
private abbrev Unknown : Type :=
  (Fin V.m × Fin V.m) ⊕ (Fin V.m × Fin S.numEnds) ⊕ Fin S.numEnds

/-- The members of the cover: the balls and the sets around the boundary curves. -/
private def U : Fin V.m ⊕ Fin S.numEnds → Set X := Sum.elim V.B fun i ↦ S.outer i V.t

/-- The linear equations satisfied by the constants; `k` are the integers by which the branches of
the logarithm differ. -/
private structure IsSol (k : Fin V.m → Fin V.m → Fin S.numEnds → ℤ) (y : V.Unknown → ℝ) :
    Prop where
  /-- The relation on triple intersections of balls. -/
  triple : ∀ a b d, (V.B a ∩ V.B b ∩ V.B d).Nonempty →
    y (.inl (a, b)) + y (.inl (b, d)) - y (.inl (a, d)) = 0
  /-- The relation on the intersections of two balls with a collar set. -/
  double : ∀ a b i, (V.B a ∩ V.B b ∩ S.outer i V.t).Nonempty →
    y (.inl (a, b)) - y (.inr (.inl (a, i))) + y (.inr (.inl (b, i)))
      - k a b i * y (.inr (.inr i)) = 0

/-- The cover and the frontier: two members do not meet on the boundary of `S`. -/
private theorem inter_frontier (a b : Fin V.m ⊕ Fin S.numEnds) (hab : a ≠ b) :
    V.U a ∩ V.U b ∩ frontier S.carrier = ∅ := by
  have hB : ∀ d, V.B d ∩ frontier S.carrier = ∅ := fun d ↦ by
    rw [S.isOpen_carrier.frontier_eq]
    exact eq_empty_of_forall_notMem fun x hx ↦ hx.2.2 (V.subset d hx.1)
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  rcases a with a | i
  · exact (hB a).subset ⟨hx.1.1, hx.2⟩
  rcases b with b | j
  · exact (hB b).subset ⟨hx.1.2, hx.2⟩
  exact (S.disjoint_collar fun h ↦ hab (congrArg _ h)).ne_of_mem hx.1.1.1 hx.1.2.1 rfl

/-- Two of the sets around the boundary curves meet only if they are equal. -/
private theorem eq_of_mem_outer {i j : Fin S.numEnds} {x : X} {t : ℝ} (hi : x ∈ S.outer i t)
    (hj : x ∈ S.outer j t) : i = j := by
  by_contra h
  exact (S.disjoint_collar h).ne_of_mem hi.1 hj.1 rfl

/-- The set `t < |ζ|` of a collar is open. -/
private theorem isOpen_outer (i : Fin S.numEnds) (t : ℝ) : IsOpen (S.outer i t) :=
  (S.collar i).continuousOn.norm.isOpen_inter_preimage (S.collar i).open_source isOpen_Ioi

/-- The members of the cover are open. -/
private theorem isOpen_U (a : Fin V.m ⊕ Fin S.numEnds) : IsOpen (V.U a) := by
  rcases a with a | i
  · exact (V.chartBall a).isOpen
  · exact isOpen_outer i _

/-- The radius of the sets around the boundary curves is positive. -/
private theorem t_pos : 0 < V.t :=
  (S.inner_mem ⟨0, S.numEnds_pos⟩).1.trans ((V.inner_lt _).trans V.t'_lt)

/-- A point of `S` near a boundary curve is in the annulus of that curve. -/
private theorem mem_funnel {i : Fin S.numEnds} {x : X} (hx : x ∈ S.outer i V.t)
    (hS : x ∈ S.carrier) : x ∈ S.funnel i V.t' :=
  ⟨hx.1, V.t'_lt.trans hx.2, (S.mem_carrier_iff i x hx.1).1 hS⟩

/-- The collar coordinate is holomorphic and does not vanish on the sets around the boundary. -/
private theorem mdifferentiableAt_collar {i : Fin S.numEnds} {x : X} (hx : x ∈ S.outer i V.t) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (S.collar i) x ∧ S.collar i x ≠ 0 :=
  ⟨((contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
    one_ne_zero).mdifferentiableAt ((S.collar i).open_source.mem_nhds hx.1),
    norm_pos_iff.1 (V.t_pos.trans hx.2)⟩

variable [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The members of the cover cover the closure of `S`. -/
private theorem closure_subset_iUnion : closure S.carrier ⊆ ⋃ a, V.U a := by
  refine V.cover.trans (union_subset (iUnion_subset fun a ↦ ?_) (iUnion_subset fun i ↦ ?_))
  · exact subset_iUnion V.U (.inl a)
  · exact subset_iUnion V.U (.inr i)

/-- The cocycle of an integral solution: constants on the intersections of two balls, and
`m log ζ` plus a constant on the intersections of a ball with a set around a boundary curve. -/
private noncomputable def cocycle (y : V.Unknown → ℤ) :
    Fin V.m ⊕ Fin S.numEnds → Fin V.m ⊕ Fin S.numEnds → X → ℂ
  | .inl a, .inl b => fun _ ↦ y (.inl (a, b)) * (2 * Real.pi * Complex.I)
  | .inl a, .inr i => fun x ↦
      y (.inr (.inr i)) * V.L a i x + y (.inr (.inl (a, i))) * (2 * Real.pi * Complex.I)
  | .inr i, .inl a => fun x ↦
      -(y (.inr (.inr i)) * V.L a i x + y (.inr (.inl (a, i))) * (2 * Real.pi * Complex.I))
  | .inr _, .inr _ => fun _ ↦ 0

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The cocycle of an integral solution is bounded. -/
private theorem exists_norm_cocycle_le (y : V.Unknown → ℤ) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ a b, ∀ x ∈ V.U a ∩ V.U b ∩ S.carrier, ‖V.cocycle y a b x‖ ≤ N := by
  set P : ℂ := 2 * Real.pi * Complex.I
  set g : Fin V.m → Fin S.numEnds → X → ℂ := fun a i x ↦
    y (.inr (.inr i)) * V.L a i x + y (.inr (.inl (a, i))) * P
  set N : ℝ := 1 + (∑ p : Fin V.m × Fin V.m, ‖(y (.inl p) : ℂ) * P‖)
    + ∑ p : Fin V.m × Fin S.numEnds,
      (‖(y (.inr (.inr p.2)) : ℂ)‖ * |V.M| + ‖(y (.inr (.inl p)) : ℂ) * P‖) with hN
  have hN1 : 1 ≤ N := by
    have h1 : 0 ≤ ∑ p : Fin V.m × Fin V.m, ‖(y (.inl p) : ℂ) * P‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∑ p : Fin V.m × Fin S.numEnds,
        (‖(y (.inr (.inr p.2)) : ℂ)‖ * |V.M| + ‖(y (.inr (.inl p)) : ℂ) * P‖) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [hN]
    linarith
  have hgN : ∀ a i, ∀ x ∈ V.B a ∩ S.outer i V.t, ‖g a i x‖ ≤ N := by
    intro a i x hx
    have h1 : ‖g a i x‖ ≤ ‖(y (.inr (.inr i)) : ℂ)‖ * |V.M|
        + ‖(y (.inr (.inl (a, i))) : ℂ) * P‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((V.norm_le a i ⟨x, hx⟩ x hx.1).trans (le_abs_self _)) (norm_nonneg _)
    have h2 := Finset.single_le_sum
      (f := fun p : Fin V.m × Fin S.numEnds ↦
        ‖(y (.inr (.inr p.2)) : ℂ)‖ * |V.M| + ‖(y (.inr (.inl p)) : ℂ) * P‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ (a, i))
    have h3 : 0 ≤ ∑ p : Fin V.m × Fin V.m, ‖(y (.inl p) : ℂ) * P‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [hN]
    linarith
  have hcN : ∀ a b, ∀ x ∈ V.U a ∩ V.U b ∩ S.carrier, ‖V.cocycle y a b x‖ ≤ N := by
    rintro (a | i) (b | j) x hx
    · have h2 := Finset.single_le_sum (f := fun p : Fin V.m × Fin V.m ↦ ‖(y (.inl p) : ℂ) * P‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (a, b))
      have h3 : 0 ≤ ∑ p : Fin V.m × Fin S.numEnds,
          (‖(y (.inr (.inr p.2)) : ℂ)‖ * |V.M| + ‖(y (.inr (.inl p)) : ℂ) * P‖) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      change ‖(y (.inl (a, b)) : ℂ) * P‖ ≤ N
      rw [hN]
      linarith
    · exact hgN a j x hx.1
    · change ‖-g b i x‖ ≤ N
      rw [norm_neg]
      exact hgN b i x ⟨hx.1.2, hx.1.1⟩
    · change ‖(0 : ℂ)‖ ≤ N
      rw [norm_zero]
      exact zero_le_one.trans hN1
  exact ⟨N, hN1, hcN⟩

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The cocycle of an integral solution is holomorphic. -/
private theorem mdifferentiableOn_cocycle (y : V.Unknown → ℤ) (a b : Fin V.m ⊕ Fin S.numEnds) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (V.cocycle y a b) (V.U a ∩ V.U b ∩ S.carrier) := by
  set P : ℂ := 2 * Real.pi * Complex.I
  set g : Fin V.m → Fin S.numEnds → X → ℂ := fun a i x ↦
    y (.inr (.inr i)) * V.L a i x + y (.inr (.inl (a, i))) * P
  have hghol : ∀ a i, ∀ x ∈ V.B a ∩ S.outer i V.t,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g a i) x := by
    intro a i x hx
    have hL := (V.holo a i ⟨x, hx⟩).mdifferentiableAt ((V.chartBall a).isOpen.mem_nhds hx.1)
    exact (mdifferentiableAt_const.mul hL).add mdifferentiableAt_const
  intro x hx
  rcases a with a | i <;> rcases b with b | j
  · exact mdifferentiableWithinAt_const
  · exact (hghol a j x hx.1).mdifferentiableWithinAt
  · exact (hghol b i x ⟨hx.1.2, hx.1.1⟩).neg.mdifferentiableWithinAt
  · exact mdifferentiableWithinAt_const

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The relations of an integral solution make its cocycle a cocycle. -/
private theorem cocycle_add (k : Fin V.m → Fin V.m → Fin S.numEnds → ℤ)
    (hk : ∀ a b i, (V.B a ∩ V.B b ∩ S.outer i V.t).Nonempty → ∀ x ∈ V.B a ∩ V.B b,
      V.L a i x - V.L b i x = k a b i * (2 * Real.pi * Complex.I))
    (y : V.Unknown → ℤ) (hy : V.IsSol k (fun i ↦ (y i : ℝ))) (a b d : Fin V.m ⊕ Fin S.numEnds)
    (x : X) (hx : x ∈ V.U a ∩ V.U b ∩ V.U d) :
    V.cocycle y a b x + V.cocycle y b d x = V.cocycle y a d x := by
  set P : ℂ := 2 * Real.pi * Complex.I
  set g : Fin V.m → Fin S.numEnds → X → ℂ := fun a i x ↦
    y (.inr (.inr i)) * V.L a i x + y (.inr (.inl (a, i))) * P with hg
  have hy3 : ∀ a b d x, x ∈ V.B a → x ∈ V.B b → x ∈ V.B d →
      (y (.inl (a, b)) : ℂ) + y (.inl (b, d)) - y (.inl (a, d)) = 0 := fun a b d x ha hb hd ↦ by
    exact_mod_cast hy.triple a b d ⟨x, ⟨ha, hb⟩, hd⟩
  have hy2 : ∀ a b i x, x ∈ V.B a → x ∈ V.B b → x ∈ S.outer i V.t →
      (y (.inl (a, b)) : ℂ) - y (.inr (.inl (a, i))) + y (.inr (.inl (b, i)))
        - k a b i * y (.inr (.inr i)) = 0 := fun a b i x ha hb hi ↦ by
    exact_mod_cast hy.double a b i ⟨x, ⟨ha, hb⟩, hi⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  rcases a with a | i <;> rcases b with b | j <;> rcases d with d | l
  · change (y (.inl (a, b)) : ℂ) * P + y (.inl (b, d)) * P = y (.inl (a, d)) * P
    linear_combination P * hy3 a b d x h1 h2 h3
  · change (y (.inl (a, b)) : ℂ) * P + g b l x = g a l x
    simp only [hg]
    linear_combination P * hy2 a b l x h1 h2 h3
      - (y (.inr (.inr l)) : ℂ) * hk a b l ⟨x, ⟨h1, h2⟩, h3⟩ x ⟨h1, h2⟩
  · change g a j x + -g d j x = y (.inl (a, d)) * P
    simp only [hg]
    linear_combination (y (.inr (.inr j)) : ℂ) * hk a d j ⟨x, ⟨h1, h3⟩, h2⟩ x ⟨h1, h3⟩
      - P * hy2 a d j x h1 h3 h2
  · obtain rfl := eq_of_mem_outer h2 h3
    change g a j x + 0 = g a j x
    rw [add_zero]
  · change -g b i x + y (.inl (b, d)) * P = -g d i x
    simp only [hg]
    linear_combination P * hy2 b d i x h2 h3 h1
      - (y (.inr (.inr i)) : ℂ) * hk b d i ⟨x, ⟨h2, h3⟩, h1⟩ x ⟨h2, h3⟩
  · obtain rfl := eq_of_mem_outer h1 h3
    change -g b i x + g b i x = 0
    rw [neg_add_cancel]
  · obtain rfl := eq_of_mem_outer h1 h2
    change 0 + -g d i x = -g d i x
    rw [zero_add]
  · change (0 : ℂ) + 0 = 0
    rw [add_zero]

/-- **The Cousin problem of an integral solution** (M06, part D): there are holomorphic functions
with bounded real parts on the members of the cover whose differences are given by the solution. -/
private theorem exists_cousin_solution (k : Fin V.m → Fin V.m → Fin S.numEnds → ℤ)
    (hk : ∀ a b i, (V.B a ∩ V.B b ∩ S.outer i V.t).Nonempty → ∀ x ∈ V.B a ∩ V.B b,
      V.L a i x - V.L b i x = k a b i * (2 * Real.pi * Complex.I))
    (y : V.Unknown → ℤ) (hy : V.IsSol k (fun i ↦ (y i : ℝ))) :
    ∃ (G : Fin V.m ⊕ Fin S.numEnds → X → ℂ) (C : ℝ),
      (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G a) (V.U a ∩ S.carrier)) ∧
      (∀ a, ∀ x ∈ V.U a ∩ S.carrier, |(G a x).re| ≤ C) ∧
      (∀ a b, ∀ x ∈ V.B a ∩ V.B b,
        G (.inl a) x - G (.inl b) x = y (.inl (a, b)) * (2 * Real.pi * Complex.I)) ∧
      (∀ a i, ∀ x ∈ V.B a ∩ S.outer i V.t, G (.inl a) x - G (.inr i) x
        = y (.inr (.inr i)) * V.L a i x
          + y (.inr (.inl (a, i))) * (2 * Real.pi * Complex.I)) := by
  have hne : closure S.carrier ≠ univ := by
    obtain ⟨p, hp⟩ := S.exists_notMem_closure
    exact fun h ↦ hp (h ▸ mem_univ p)
  obtain ⟨C₀, hC₀⟩ := exists_bounded_cousin S.isOpen_carrier isClosed_closure.isCompact
    (hasFunction_of_closure_ne_univ hne) (hasCompactDbar S.isOpen_carrier hne)
    V.isOpen_U V.closure_subset_iUnion
    V.inter_frontier
  set P : ℂ := 2 * Real.pi * Complex.I
  set c := V.cocycle y
  obtain ⟨N, hN1, hcN⟩ := V.exists_norm_cocycle_le y
  have hN0 : (N : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le hN1).ne'
  have hchol := V.mdifferentiableOn_cocycle y
  have hcoc : ∀ a b d, ∀ x ∈ V.U a ∩ V.U b ∩ V.U d ∩ S.carrier,
      c a b x + c b d x = c a d x := fun a b d x hx ↦ V.cocycle_add k hk y hy a b d x hx.1
  obtain ⟨G₀, hG₀, hG₀C, hG₀c⟩ := hC₀ (fun a b x ↦ c a b x / N)
    (fun a b x hx ↦ by
      simp only [div_eq_mul_inv]
      exact ((hchol a b x hx).mdifferentiableAt
        ((((V.isOpen_U a).inter (V.isOpen_U b)).inter S.isOpen_carrier).mem_nhds hx)
          |>.mul mdifferentiableAt_const).mdifferentiableWithinAt)
    (fun a b x hx ↦ by
      rw [norm_div, Complex.norm_of_nonneg (zero_le_one.trans hN1)]
      exact div_le_one_of_le₀ (hcN a b x hx) (zero_le_one.trans hN1))
    (fun a b d x hx ↦ by rw [← add_div, hcoc a b d x hx])
  set G : Fin V.m ⊕ Fin S.numEnds → X → ℂ := fun a x ↦ N * G₀ a x with hG
  have hGhol : ∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G a) (V.U a ∩ S.carrier) := fun a x hx ↦
    (mdifferentiableAt_const.mul ((hG₀ a).mdifferentiableAt
      (((V.isOpen_U a).inter S.isOpen_carrier).mem_nhds hx))).mdifferentiableWithinAt
  have hGc : ∀ a b, ∀ x ∈ V.U a ∩ V.U b ∩ S.carrier, G a x - G b x = c a b x := by
    intro a b x hx
    simp only [hG]
    rw [← mul_sub, hG₀c a b x hx, mul_div_cancel₀ _ hN0]
  have hGC : ∀ a, ∀ x ∈ V.U a ∩ S.carrier, |(G a x).re| ≤ N * C₀ := fun a x hx ↦ by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [hG]
    rw [norm_mul, Complex.norm_of_nonneg (zero_le_one.trans hN1)]
    exact mul_le_mul_of_nonneg_left (hG₀C a x hx) (zero_le_one.trans hN1)
  exact ⟨G, N * C₀, hGhol, hGC,
    fun a b x hx ↦ hGc (.inl a) (.inl b) x ⟨⟨hx.1, hx.2⟩, V.subset a hx.1⟩,
    fun a i x hx ↦ hGc (.inl a) (.inr i) x ⟨⟨hx.1, hx.2⟩, V.subset a hx.1⟩⟩

/-- **The functions without zeros** (M06, part D): every integral solution of the equations is
realised by a bounded holomorphic function without zeros. -/
private theorem exists_zeroFree (V : CollarCover S) :
    ∀ (k : Fin V.m → Fin V.m → Fin S.numEnds → ℤ),
      (∀ a b i, (V.B a ∩ V.B b ∩ S.outer i V.t).Nonempty → ∀ x ∈ V.B a ∩ V.B b,
        V.L a i x - V.L b i x = k a b i * (2 * Real.pi * Complex.I)) →
    ∀ y : V.Unknown → ℤ, V.IsSol k (fun i ↦ (y i : ℝ)) →
    ∃ (h : X → ℂ) (G : Fin V.m ⊕ Fin S.numEnds → X → ℂ) (C : ℝ),
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h S.carrier ∧ (∀ x ∈ S.carrier, h x ≠ 0) ∧
      (∀ x ∈ S.carrier, |Real.log ‖h x‖| ≤ C) ∧
      (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G a) (V.U a ∩ S.carrier)) ∧
      (∀ a, ∀ x ∈ V.B a, Real.log ‖h x‖ = (G (.inl a) x).re) ∧
      (∀ i, ∀ x ∈ S.outer i V.t ∩ S.carrier,
        Real.log ‖h x‖ = y (.inr (.inr i)) * Real.log ‖S.collar i x‖ + (G (.inr i) x).re) ∧
      (∀ a b, ∀ x ∈ V.B a ∩ V.B b,
        G (.inl a) x - G (.inl b) x = y (.inl (a, b)) * (2 * Real.pi * Complex.I)) ∧
      (∀ a i, ∀ x ∈ V.B a ∩ S.outer i V.t, G (.inl a) x - G (.inr i) x
        = y (.inr (.inr i)) * V.L a i x
          + y (.inr (.inl (a, i))) * (2 * Real.pi * Complex.I)) := by
  intro k hk y hy
  obtain ⟨G, C₀, hGhol, hGC, hGB', hGE'⟩ := V.exists_cousin_solution k hk y hy
  have hBS : ∀ a, ∀ x ∈ V.B a, x ∈ V.U (.inl a) ∩ S.carrier := fun a x hx ↦ ⟨hx, V.subset a hx⟩
  -- the function
  set f : Fin V.m ⊕ Fin S.numEnds → X → ℂ := fun a ↦
    match a with
    | .inl a => fun x ↦ Complex.exp (G (.inl a) x)
    | .inr i => fun x ↦ S.collar i x ^ y (.inr (.inr i)) * Complex.exp (G (.inr i) x)
  have hfhol : ∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f a) (V.U a ∩ S.carrier) := by
    intro a x hx
    have hGx := (hGhol a).mdifferentiableAt
      (((V.isOpen_U a).inter S.isOpen_carrier).mem_nhds hx)
    have hexp := Complex.differentiable_exp.differentiableAt.mdifferentiableAt.comp x hGx
    rcases a with a | i
    · exact hexp.mdifferentiableWithinAt
    · obtain ⟨h1, h2⟩ := V.mdifferentiableAt_collar hx.1
      have hz := (differentiableAt_zpow.2 (.inl h2) :
        DifferentiableAt ℂ (fun z : ℂ ↦ z ^ y (.inr (.inr i))) (S.collar i x))
      exact ((hz.mdifferentiableAt.comp x h1).mul hexp).mdifferentiableWithinAt
  have hfai : ∀ a i, ∀ x ∈ V.B a ∩ S.outer i V.t, f (.inl a) x = f (.inr i) x := by
    intro a i x hx
    have h1 := hGE' a i x hx
    change Complex.exp (G (.inl a) x)
      = S.collar i x ^ y (.inr (.inr i)) * Complex.exp (G (.inr i) x)
    rw [sub_eq_iff_eq_add.1 h1]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_intCast_mul, V.exp_eq a i ⟨x, hx⟩ x hx.1,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hfab : ∀ a b, ∀ x ∈ V.U a ∩ V.U b ∩ S.carrier, f a x = f b x := by
    rintro (a | i) (b | j) x hx
    · have h1 := hGB' a b x hx.1
      change Complex.exp (G (.inl a) x) = Complex.exp (G (.inl b) x)
      rw [sub_eq_iff_eq_add.1 h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    · exact hfai a j x hx.1
    · exact (hfai b i x ⟨hx.1.2, hx.1.1⟩).symm
    · obtain rfl := eq_of_mem_outer hx.1.1 hx.1.2
      rfl
  have hcovS : S.carrier ⊆ ⋃ a, V.U a := subset_closure.trans V.closure_subset_iUnion
  obtain ⟨h, hh, hhf⟩ := exists_mdifferentiableOn_glue V.isOpen_U hcovS hfhol hfab
    S.isOpen_carrier
  have hhB : ∀ a, ∀ x ∈ V.B a, h x = Complex.exp (G (.inl a) x) := fun a x hx ↦
    hhf (.inl a) x (hBS a x hx)
  have hhE : ∀ i, ∀ x ∈ S.outer i V.t ∩ S.carrier,
      h x = S.collar i x ^ y (.inr (.inr i)) * Complex.exp (G (.inr i) x) := fun i x hx ↦
    hhf (.inr i) x hx
  have hlogB : ∀ a, ∀ x ∈ V.B a, Real.log ‖h x‖ = (G (.inl a) x).re := fun a x hx ↦ by
    rw [hhB a x hx, Complex.norm_exp, Real.log_exp]
  have hlogE : ∀ i, ∀ x ∈ S.outer i V.t ∩ S.carrier,
      Real.log ‖h x‖ = y (.inr (.inr i)) * Real.log ‖S.collar i x‖ + (G (.inr i) x).re := by
    intro i x hx
    have h0 := (V.mdifferentiableAt_collar hx.1).2
    rw [hhE i x hx, norm_mul, norm_zpow, Complex.norm_exp,
      Real.log_mul (zpow_ne_zero _ (norm_ne_zero_iff.2 h0)) (Real.exp_ne_zero _),
      Real.log_zpow, Real.log_exp]
  set E : ℝ := ∑ i, |(y (.inr (.inr i)) : ℝ)| * -Real.log V.t
  have ht : Real.log V.t < 0 := Real.log_neg V.t_pos V.t_lt
  have hE0 : ∀ i : Fin S.numEnds, 0 ≤ |(y (.inr (.inr i)) : ℝ)| * -Real.log V.t := fun i ↦
    mul_nonneg (abs_nonneg _) (by linarith)
  refine ⟨h, G, C₀ + E, hh, fun x hx ↦ ?_, fun x hx ↦ ?_, hGhol, hlogB, hlogE, hGB', hGE'⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcovS hx)
    rcases a with a | i
    · rw [hhB a x ha]
      exact Complex.exp_ne_zero _
    · rw [hhE i x ⟨ha, hx⟩]
      exact mul_ne_zero (zpow_ne_zero _ (V.mdifferentiableAt_collar ha).2) (Complex.exp_ne_zero _)
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcovS hx)
    rcases a with a | i
    · rw [hlogB a x ha]
      exact (hGC _ x (hBS a x ha)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hE0 i))
    · rw [hlogE i x ⟨ha, hx⟩, add_comm C₀]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hGC _ x ⟨ha, hx⟩))
      have h1 := V.mem_funnel ha hx
      have h2 : Real.log V.t < Real.log ‖S.collar i x‖ := Real.log_lt_log V.t_pos ha.2
      have h3 : Real.log ‖S.collar i x‖ < 0 := Real.log_neg (V.t_pos.trans ha.2) h1.2.2
      rw [abs_mul, abs_of_neg h3]
      exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans
        (Finset.single_le_sum (fun i _ ↦ hE0 i) (Finset.mem_univ i))

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- A harmonic function on `S` is, on the annulus of each boundary curve, a multiple of
`log |ζ|` plus the real part of a holomorphic function. -/
private theorem exists_collar_conjugate (i : Fin S.numEnds) {u : X → ℝ}
    (hu : IsHarmonicOn u S.carrier) :
    ∃ (c : ℝ) (Fe : X → ℂ), MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Fe (S.funnel i V.t') ∧
      ∀ x ∈ S.funnel i V.t', u x = c * Real.log ‖S.collar i x‖ + (Fe x).re := by
  have ht'0 : 0 < V.t' := (S.inner_mem i).1.trans (V.inner_lt i)
  have hinv : 1 < (S.inner i)⁻¹ := (one_lt_inv₀ (S.inner_mem i).1).2 (S.inner_mem i).2
  have htar : ∀ ζ : ℂ, V.t' < ‖ζ‖ → ‖ζ‖ < 1 → ζ ∈ (S.collar i).target := fun ζ h1 h2 ↦ by
    rw [S.collar_target]
    exact ⟨(V.inner_lt i).trans h1, h2.trans hinv⟩
  have hw : InnerProductSpace.HarmonicOnNhd (u ∘ (S.collar i).symm)
      {ζ | V.t' < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
    intro ζ hζ
    have h1 := htar ζ hζ.1 hζ.2
    refine hu _ (S.collar_mem i) ζ ⟨h1, ?_⟩
    refine (S.mem_carrier_iff i _ ((S.collar i).map_target h1)).2 ?_
    rw [(S.collar i).right_inv h1]
    exact hζ.2
  obtain ⟨c, Fe, hFe, hFeu⟩ := exists_annulus_conjugate ht'0 (V.t'_lt.trans V.t_lt) hw
  refine ⟨c, Fe ∘ S.collar i, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (S.collar i) x :=
      ((contMDiffOn_of_mem_maximalAtlas (S.collar_mem i)).mdifferentiableOn
        one_ne_zero).mdifferentiableAt ((S.collar i).open_source.mem_nhds hx.1)
    have ho : IsOpen {ζ : ℂ | V.t' < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    exact ((hFe.differentiableAt (ho.mem_nhds hx.2)).mdifferentiableAt.comp x
      he).mdifferentiableWithinAt
  · have := hFeu (S.collar i x) hx.2.1 hx.2.2
    rwa [Function.comp_apply, (S.collar i).left_inv hx.1] at this

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- **The local conjugates** (M06, part C): harmonic conjugates of `u` on the balls and on the
annuli, whose differences solve the equations. -/
private theorem exists_local_conjugates (k : Fin V.m → Fin V.m → Fin S.numEnds → ℤ)
    (hk : ∀ a b i, (V.B a ∩ V.B b ∩ S.outer i V.t).Nonempty → ∀ x ∈ V.B a ∩ V.B b,
      V.L a i x - V.L b i x = k a b i * (2 * Real.pi * Complex.I))
    {u : X → ℝ} (hu : IsHarmonicOn u S.carrier) :
    ∃ (F : Fin V.m → X → ℂ) (Fe : Fin S.numEnds → X → ℂ) (Y : V.Unknown → ℝ), V.IsSol k Y ∧
      (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F a) (V.B a)) ∧
      (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (Fe i) (S.funnel i V.t')) ∧
      (∀ a, ∀ x ∈ V.B a, (F a x).re = u x) ∧
      (∀ i, ∀ x ∈ S.funnel i V.t',
        u x = Y (.inr (.inr i)) * Real.log ‖S.collar i x‖ + (Fe i x).re) ∧
      (∀ a b, ∀ x ∈ V.B a ∩ V.B b,
        F a x - F b x = Y (.inl (a, b)) * (2 * Real.pi * Complex.I)) ∧
      (∀ a i, ∀ x ∈ V.B a ∩ S.outer i V.t, F a x - Fe i x
        = Y (.inr (.inr i)) * V.L a i x
          + Y (.inr (.inl (a, i))) * (2 * Real.pi * Complex.I)) := by
  set P : ℂ := 2 * Real.pi * Complex.I with hP
  -- the local conjugates
  have hF : ∀ a, ∃ F : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (V.B a) ∧
      ∀ x ∈ V.B a, (F x).re = u x := fun a ↦ (V.chartBall a).exists_re_eq (V.subset a) hu
  choose F hF hFu using hF
  have hann := fun i ↦ V.exists_collar_conjugate i hu
  choose ce Fe hFe hFeu using hann
  -- the constants
  have hreal : ∀ q : ℝ, (q : ℂ) * Complex.I = (q / (2 * Real.pi) : ℝ) * P := fun q ↦ by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [hP]
    push_cast
    field_simp
  have hxB : ∀ a b, ∃ q : ℝ, ∀ x ∈ V.B a ∩ V.B b, F a x - F b x = q * P := by
    intro a b
    by_cases hab : (V.B a ∩ V.B b).Nonempty
    swap
    · exact ⟨0, fun x hx ↦ (hab ⟨x, hx⟩).elim⟩
    obtain ⟨D, hD, hDS, haD, hbD⟩ := V.star a b hab
    obtain ⟨FD, hFD, hFDu⟩ := hD.exists_re_eq hDS hu
    have hc : ∀ a, V.B a ⊆ D → ∃ q : ℝ, ∀ x ∈ V.B a, F a x - FD x = q * Complex.I := by
      intro a haD
      refine (V.chartBall a).exists_eq_mul_I ((hF a).sub (hFD.mono haD)) fun x hx ↦ ?_
      rw [Complex.sub_re, hFu a x hx, hFDu x (haD hx), sub_self]
    obtain ⟨q, hq⟩ := hc a haD
    obtain ⟨q', hq'⟩ := hc b hbD
    refine ⟨(q - q') / (2 * Real.pi), fun x hx ↦ ?_⟩
    rw [← hreal]
    push_cast
    linear_combination hq x hx.1 - hq' x hx.2
  choose xB hxB using hxB
  have hxE : ∀ a i, ∃ q : ℝ, ∀ x ∈ V.B a, (V.B a ∩ S.outer i V.t).Nonempty →
      F a x - ce i * V.L a i x - Fe i x = q * P := by
    intro a i
    by_cases h : (V.B a ∩ S.outer i V.t).Nonempty
    swap
    · exact ⟨0, fun _ _ h' ↦ (h h').elim⟩
    have hsub := V.subset_funnel a i h
    obtain ⟨q, hq⟩ := (V.chartBall a).exists_eq_mul_I
      (f := fun x ↦ F a x - ce i * V.L a i x - Fe i x)
      (fun x hx ↦ by
        have ho := (V.chartBall a).isOpen.mem_nhds hx
        have h1 := (hF a).mdifferentiableAt ho
        have h2 := (V.holo a i h).mdifferentiableAt ho
        have h3 := ((hFe i).mono hsub).mdifferentiableAt ho
        exact ((h1.sub (mdifferentiableAt_const.mul h2)).sub h3).mdifferentiableWithinAt)
      fun x hx ↦ by
        have hre : (V.L a i x).re = Real.log ‖S.collar i x‖ := by
          rw [← V.exp_eq a i h x hx, Complex.norm_exp, Real.log_exp]
        rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, hre, hFu a x hx,
          hFeu i x (hsub hx)]
        ring
    exact ⟨q / (2 * Real.pi), fun x hx _ ↦ (hq x hx).trans (hreal q)⟩
  choose xE hxE using hxE
  set Y : V.Unknown → ℝ := Sum.elim (fun p ↦ xB p.1 p.2) (Sum.elim (fun p ↦ xE p.1 p.2) ce)
  have hYsol : V.IsSol k Y := by
    have hPne : P ≠ 0 := by
      rw [hP]
      exact Complex.two_pi_I_ne_zero
    constructor
    · rintro a b d ⟨x, ⟨ha, hb⟩, hd⟩
      change xB a b + xB b d - xB a d = 0
      have h1 : ((xB a b + xB b d - xB a d : ℝ) : ℂ) * P = 0 := by
        push_cast
        linear_combination -hxB a b x ⟨ha, hb⟩ - hxB b d x ⟨hb, hd⟩ + hxB a d x ⟨ha, hd⟩
      exact_mod_cast (mul_eq_zero.1 h1).resolve_right hPne
    · rintro a b i ⟨x, ⟨ha, hb⟩, hi⟩
      change xB a b - xE a i + xE b i - k a b i * ce i = 0
      have h1 : ((xB a b - xE a i + xE b i - k a b i * ce i : ℝ) : ℂ) * P = 0 := by
        push_cast
        linear_combination -hxB a b x ⟨ha, hb⟩ + hxE a i x ha ⟨x, ha, hi⟩
          - hxE b i x hb ⟨x, hb, hi⟩ + (ce i : ℂ) * hk a b i ⟨x, ⟨ha, hb⟩, hi⟩ x ⟨ha, hb⟩
      exact_mod_cast (mul_eq_zero.1 h1).resolve_right hPne
  refine ⟨F, Fe, Y, hYsol, hF, hFe, hFu, hFeu, hxB, fun a i x hx ↦ ?_⟩
  have h2 := hxE a i x hx.1 ⟨x, hx⟩
  change F a x - Fe i x = ce i * V.L a i x + xE a i * P
  linear_combination h2

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- Finitely many integral solutions of the equations span all the real solutions. -/
private theorem exists_integral_solutions (k : Fin V.m → Fin V.m → Fin S.numEnds → ℤ) :
    ∃ (n : ℕ) (ν : Fin n → V.Unknown → ℤ), (∀ j, V.IsSol k (fun i ↦ (ν j i : ℝ))) ∧
      ∀ Y : V.Unknown → ℝ, V.IsSol k Y → ∃ τ : Fin n → ℝ, ∀ i, Y i = ∑ j, τ j * ν j i := by
  classical
  set E : Set (V.Unknown → ℤ) :=
    {v | ∀ z : V.Unknown → ℝ, V.IsSol k z → ∑ i, (v i : ℝ) * z i = 0}
  obtain ⟨n, ν, hνE, hspan⟩ := exists_integral_span E
  have hsingle : ∀ (z : V.Unknown → ℝ) (j : V.Unknown),
      ∑ i, ((Pi.single j 1 : V.Unknown → ℤ) i : ℝ) * z i = z j := by
    intro z j
    simp [Pi.single_apply]
  have hνsol : ∀ j, V.IsSol k (fun i ↦ (ν j i : ℝ)) := by
    intro j
    have key : ∀ v ∈ E, ∑ i, (v i : ℝ) * (ν j i : ℝ) = 0 := fun v hv ↦ by
      exact_mod_cast hνE j v hv
    constructor
    · intro a b d h
      have := key (Pi.single (.inl (a, b)) 1 + Pi.single (.inl (b, d)) 1
        - Pi.single (.inl (a, d)) 1) fun z hz ↦ by
          simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
            Finset.sum_sub_distrib, Finset.sum_add_distrib, hsingle]
          exact hz.triple a b d h
      simpa only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, hsingle (fun i ↦ (ν j i : ℝ))] using this
    · intro a b i h
      have hv : ∀ z : V.Unknown → ℝ, ∑ l, (((Pi.single (.inl (a, b)) 1
          - Pi.single (.inr (.inl (a, i))) 1 + Pi.single (.inr (.inl (b, i))) 1
          - k a b i • Pi.single (.inr (.inr i)) 1 : V.Unknown → ℤ) l : ℤ) : ℝ) * z l
          = z (.inl (a, b)) - z (.inr (.inl (a, i))) + z (.inr (.inl (b, i)))
            - k a b i * z (.inr (.inr i)) := by
        intro z
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
          Int.cast_add, Int.cast_mul, sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, hsingle]
      have := key _ fun z hz ↦ (hv z).trans (hz.double a b i h)
      exact (hv _).symm.trans this
  exact ⟨n, ν, hνsol, fun Y hY ↦ hspan Y fun v hv ↦ hv Y hY⟩

omit [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] in
/-- If the constants of `u` are a combination with coefficients `τ` of those of the functions
`h j`, then `u - ∑ τ_j log ‖h_j‖` is the real part of a holomorphic function on `S`. -/
private theorem exists_re_eq_sub_sum {n : ℕ}
    (ν : Fin n → V.Unknown → ℤ) (G : Fin n → Fin V.m ⊕ Fin S.numEnds → X → ℂ)
    (h : Fin n → X → ℂ) (τ : Fin n → ℝ) (Y : V.Unknown → ℝ)
    (hτ : ∀ i, Y i = ∑ j, τ j * ν j i) {u : X → ℝ} (F : Fin V.m → X → ℂ)
    (Fe : Fin S.numEnds → X → ℂ) (hF : ∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (F a) (V.B a))
    (hFe : ∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (Fe i) (S.funnel i V.t'))
    (hFu : ∀ a, ∀ x ∈ V.B a, (F a x).re = u x)
    (hFeu : ∀ i, ∀ x ∈ S.funnel i V.t',
      u x = Y (.inr (.inr i)) * Real.log ‖S.collar i x‖ + (Fe i x).re)
    (hFB : ∀ a b, ∀ x ∈ V.B a ∩ V.B b,
      F a x - F b x = Y (.inl (a, b)) * (2 * Real.pi * Complex.I))
    (hFE : ∀ a i, ∀ x ∈ V.B a ∩ S.outer i V.t, F a x - Fe i x
      = Y (.inr (.inr i)) * V.L a i x + Y (.inr (.inl (a, i))) * (2 * Real.pi * Complex.I))
    (hG : ∀ j a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G j a) (V.U a ∩ S.carrier))
    (hlogB : ∀ j a, ∀ x ∈ V.B a, Real.log ‖h j x‖ = (G j (.inl a) x).re)
    (hlogE : ∀ j i, ∀ x ∈ S.outer i V.t ∩ S.carrier,
      Real.log ‖h j x‖ = ν j (.inr (.inr i)) * Real.log ‖S.collar i x‖ + (G j (.inr i) x).re)
    (hGB : ∀ j a b, ∀ x ∈ V.B a ∩ V.B b,
      G j (.inl a) x - G j (.inl b) x = ν j (.inl (a, b)) * (2 * Real.pi * Complex.I))
    (hGE : ∀ j a i, ∀ x ∈ V.B a ∩ S.outer i V.t, G j (.inl a) x - G j (.inr i) x
      = ν j (.inr (.inr i)) * V.L a i x
        + ν j (.inr (.inl (a, i))) * (2 * Real.pi * Complex.I)) :
    ∃ q : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q S.carrier ∧
      ∀ x ∈ S.carrier, (q x).re = u x - ∑ j, τ j * Real.log ‖h j x‖ := by
  set P : ℂ := 2 * Real.pi * Complex.I
  set p : Fin V.m ⊕ Fin S.numEnds → X → ℂ := fun a x ↦
    Sum.elim (fun a ↦ F a x) (fun i ↦ Fe i x) a - ∑ j, (τ j : ℂ) * G j a x with hp
  have hcovS : S.carrier ⊆ ⋃ a, V.U a := subset_closure.trans V.closure_subset_iUnion
  have hphol : ∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (p a) (V.U a ∩ S.carrier) := by
    intro a x hx
    have ho := ((V.isOpen_U a).inter S.isOpen_carrier).mem_nhds hx
    have hsum : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ ∑ j, (τ j : ℂ) * G j a x) x := by
      have := MDifferentiableAt.sum (t := Finset.univ) (f := fun j x ↦ (τ j : ℂ) * G j a x)
        (z := x) (I := 𝓘(ℂ)) fun j _ ↦
        mdifferentiableAt_const.mul ((hG j a).mdifferentiableAt ho)
      simpa only [Finset.sum_fn] using this
    have h0 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun x ↦ Sum.elim (fun a ↦ F a x) (fun i ↦ Fe i x) a) x := by
      rcases a with a | i
      · exact (hF a).mdifferentiableAt ((V.chartBall a).isOpen.mem_nhds hx.1)
      · have hsub : V.U (.inr i) ∩ S.carrier ⊆ S.funnel i V.t' := fun y hy ↦
          V.mem_funnel hy.1 hy.2
        exact ((hFe i).mono hsub).mdifferentiableAt ho
    exact (h0.sub hsum).mdifferentiableWithinAt
  have hpai : ∀ a i, ∀ x ∈ V.B a ∩ S.outer i V.t, p (.inl a) x = p (.inr i) x := by
    intro a i x hx
    have h1 : F a x - Fe i x = ∑ j, (τ j : ℂ) * (G j (.inl a) x - G j (.inr i) x) := by
      have h3 : Y (.inr (.inr i)) = ∑ j, τ j * ν j (.inr (.inr i)) := hτ (.inr (.inr i))
      have h4 : Y (.inr (.inl (a, i))) = ∑ j, τ j * ν j (.inr (.inl (a, i))) :=
        hτ (.inr (.inl (a, i)))
      rw [hFE a i x hx, h3, h4]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hGE j a i x hx]
      ring
    simp only [mul_sub, Finset.sum_sub_distrib] at h1
    change F a x - _ = Fe i x - _
    linear_combination h1
  have hpab : ∀ a b, ∀ x ∈ V.U a ∩ V.U b ∩ S.carrier, p a x = p b x := by
    rintro (a | i) (b | j) x hx
    · have h1 : F a x - F b x = ∑ j, (τ j : ℂ) * (G j (.inl a) x - G j (.inl b) x) := by
        have h3 : Y (.inl (a, b)) = ∑ j, τ j * ν j (.inl (a, b)) := hτ (.inl (a, b))
        rw [hFB a b x hx.1, h3]
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hGB j a b x hx.1]
        ring
      simp only [mul_sub, Finset.sum_sub_distrib] at h1
      change F a x - _ = F b x - _
      linear_combination h1
    · exact hpai a j x hx.1
    · exact (hpai b i x ⟨hx.1.2, hx.1.1⟩).symm
    · obtain rfl := eq_of_mem_outer hx.1.1 hx.1.2
      rfl
  obtain ⟨q, hq, hqp⟩ := exists_mdifferentiableOn_glue V.isOpen_U hcovS hphol hpab
    S.isOpen_carrier
  have hre : ∀ x ∈ S.carrier, (q x).re = u x - ∑ j, τ j * Real.log ‖h j x‖ := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcovS hx)
    rw [hqp a x ⟨ha, hx⟩]
    simp only [hp, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul]
    rcases a with a | i
    · change (F a x).re - _ = _
      rw [hFu a x ha]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hlogB j a x ha]
    · change (Fe i x).re - _ = _
      have h3 : Y (.inr (.inr i)) = ∑ j, τ j * ν j (.inr (.inr i)) := hτ (.inr (.inr i))
      have h4 := hFeu i x (V.mem_funnel ha hx)
      have h5 : ∑ j, τ j * Real.log ‖h j x‖
          = Y (.inr (.inr i)) * Real.log ‖S.collar i x‖ + ∑ j, τ j * (G j (.inr i) x).re := by
        rw [h3, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hlogE j i x ⟨ha, hx⟩]
        ring
      linarith
  exact ⟨q, hq, hre⟩

end CollarCover

open CollarCover in
/-- For every harmonic `u` on `S` there is a holomorphic `f` without zeros such that
`log ‖f‖ - u` is bounded, uniformly in `u` (M06, part E). -/
theorem FiniteSurface.exists_bounded_log_norm_aux [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] (S : FiniteSurface X) :
    ∃ C : ℝ, ∀ u : X → ℝ, IsHarmonicOn u S.carrier → ∃ f : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S.carrier ∧ (∀ x ∈ S.carrier, f x ≠ 0) ∧
        ∀ x ∈ S.carrier, |Real.log ‖f x‖ - u x| ≤ C := by
  classical
  obtain ⟨V⟩ := nonempty_collarCover S
  set P : ℂ := 2 * Real.pi * Complex.I
  have hk : ∀ a b i, ∃ k : ℤ, (V.B a ∩ V.B b ∩ S.outer i V.t).Nonempty → ∀ x ∈ V.B a ∩ V.B b,
      V.L a i x - V.L b i x = k * P := by
    intro a b i
    by_cases h : (V.B a ∩ V.B b ∩ S.outer i V.t).Nonempty
    swap
    · exact ⟨0, fun h' ↦ (h h').elim⟩
    obtain ⟨x, ⟨ha, hb⟩, hi⟩ := h
    obtain ⟨k, hk⟩ := V.branch a b i ⟨x, ha, hi⟩ ⟨x, hb, hi⟩ ⟨x, ha, hb⟩
    exact ⟨k, fun _ ↦ hk⟩
  choose k hk using hk
  -- finitely many integral solutions, and their functions
  obtain ⟨n, ν, hνsol, hspan⟩ := V.exists_integral_solutions k
  have hzf := fun j ↦ V.exists_zeroFree k hk (ν j) (hνsol j)
  choose h G C hh hh0 hhC hG hlogB hlogE hGB hGE using hzf
  refine ⟨∑ j, C j, fun u hu ↦ ?_⟩
  obtain ⟨F, Fe, Y, hYsol, hF, hFe, hFu, hFeu, hFB, hFE⟩ := V.exists_local_conjugates k hk hu
  obtain ⟨τ, hτ⟩ := hspan Y hYsol
  -- the function without zeros with real part `u - ∑ τ_j log ‖h_j‖`
  obtain ⟨q, hq, hre⟩ := V.exists_re_eq_sub_sum ν G h τ Y hτ F Fe hF hFe hFu hFeu
    hFB hFE hG hlogB hlogE hGB hGE
  refine ⟨fun x ↦ Complex.exp (q x) * ∏ j, h j x ^ ⌊τ j⌋, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have ho := S.isOpen_carrier.mem_nhds hx
    have h1 := Complex.differentiable_exp.differentiableAt.mdifferentiableAt.comp x
      (hq.mdifferentiableAt ho)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ ∏ j, h j x ^ ⌊τ j⌋) x := by
      have := MDifferentiableAt.prod (t := Finset.univ) (f := fun j x ↦ h j x ^ ⌊τ j⌋)
        (z := x) (I := 𝓘(ℂ)) fun j _ ↦ by
        have hz := (differentiableAt_zpow.2 (.inl (hh0 j x hx)) :
          DifferentiableAt ℂ (fun z : ℂ ↦ z ^ ⌊τ j⌋) (h j x))
        exact hz.mdifferentiableAt.comp x ((hh j).mdifferentiableAt ho)
      simpa only [Finset.prod_fn] using this
    exact (h1.mul h2).mdifferentiableWithinAt
  · exact mul_ne_zero (Complex.exp_ne_zero _)
      (Finset.prod_ne_zero_iff.2 fun j _ ↦ zpow_ne_zero _ (hh0 j x hx))
  · have h1 : Real.log ‖Complex.exp (q x) * ∏ j, h j x ^ ⌊τ j⌋‖
        = (q x).re + ∑ j, ⌊τ j⌋ * Real.log ‖h j x‖ := by
      have h0 : ∀ j ∈ Finset.univ, ‖h j x‖ ^ ⌊τ j⌋ ≠ 0 := fun j _ ↦
        zpow_ne_zero _ (norm_ne_zero_iff.2 (hh0 j x hx))
      simp only [norm_mul, norm_prod, norm_zpow, Complex.norm_exp]
      rw [Real.log_mul (Real.exp_ne_zero _) (Finset.prod_ne_zero_iff.2 h0), Real.log_exp,
        Real.log_prod h0]
      simp only [Real.log_zpow]
    have h2 : Real.log ‖Complex.exp (q x) * ∏ j, h j x ^ ⌊τ j⌋‖ - u x
        = ∑ j, (⌊τ j⌋ - τ j) * Real.log ‖h j x‖ := by
      rw [h1, hre x hx]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hhC j x hx)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (τ j)]

end FRS
