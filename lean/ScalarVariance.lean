import ScalarSigns

/-! A finite law with one reversible signed coordinate per undirected cycle.
For a permutation the coordinate is zero when absent, and otherwise ±1
according to the direction relative to the chosen cyclic word. -/

noncomputable section
open Finset

namespace ThreeColor

structure Reversible (S I : Type*) [Fintype S] where
  prob : S → ℝ
  nonneg : ∀ s, 0 ≤ prob s
  total : ∑ s, prob s = 1
  fixed : S → ℝ
  tag : S → I → ℝ
  rev : I → Equiv.Perm S
  same_prob : ∀ i s, prob (rev i s) = prob s
  same_fixed : ∀ i s, fixed (rev i s) = fixed s
  reverse : ∀ i s, tag (rev i s) i = -tag s i
  other : ∀ i s j, j ≠ i → tag (rev i s) j = tag s j

namespace Reversible
variable {S I : Type*} [Fintype S] (P : Reversible S I)

def mean (f : S → ℝ) : ℝ := ∑ s, P.prob s * f s

def variance (f : S → ℝ) : ℝ := P.mean (fun s => f s ^ 2) - P.mean f ^ 2

def mass (i : I) : ℝ := ∑ s, P.prob s * P.tag s i ^ 2

theorem mass_nonneg (i : I) : 0 ≤ P.mass i := by
  unfold mass
  apply sum_nonneg
  intro s _
  exact mul_nonneg (P.nonneg s) (sq_nonneg _)

/-- Apply one cycle reversal to a sum, with no hypothesis of independent states. -/
theorem odd_sum (i : I) (f : S → ℝ) (hf : ∀ s, f (P.rev i s) = -f s) :
    P.mean f = 0 := by
  have h := Equiv.sum_comp (P.rev i) (fun s => P.prob s * f s)
  simp only [P.same_prob, hf, mul_neg, sum_neg_distrib] at h
  unfold mean
  linarith only [h]

variable [Fintype I]

def displacement (d : I → ℝ) (s : S) : ℝ := ∑ i, P.tag s i * d i

theorem displacement_mean (d : I → ℝ) : P.mean (P.displacement d) = 0 := by
  unfold mean displacement
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  refine P.odd_sum i (fun s => P.tag s i * d i) ?_
  intro s
  rw [P.reverse, neg_mul]

theorem displacement_reverse (d : I → ℝ) (i : I) (s : S) :
    P.displacement d (P.rev i s) = P.displacement d s - 2 * (P.tag s i * d i) := by
  suffices h : P.displacement d (P.rev i s) - P.displacement d s =
      -(2 * (P.tag s i * d i)) by linarith only [h]
  unfold displacement
  rw [← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ i)]
  · rw [P.reverse]
    ring
  · intro j _ hj
    rw [P.other i s j hj, sub_self]

/-- After extracting coordinate i, the rest and every fixed-point term
are invariant under reversing i. Their products with i have zero mean. -/
theorem coordinate_pair (d : I → ℝ) (i : I) (f : S → ℝ)
    (hf : ∀ s, f (P.rev i s) = f s) :
    P.mean (fun s => P.tag s i * d i * (P.displacement d s + f s)) =
      P.mass i * d i ^ 2 := by
  have h := P.odd_sum i (fun s => P.tag s i * d i *
      (P.displacement d s + f s - P.tag s i * d i)) (by
    intro s
    rw [P.reverse, P.displacement_reverse, hf]
    ring)
  apply sub_eq_zero.mp
  unfold mean mass
  rw [sum_mul, ← sum_sub_distrib, ← h]
  unfold mean
  apply sum_congr rfl
  intro s _
  ring

theorem second_moment (d : I → ℝ) (f : S → ℝ)
    (hf : ∀ i s, f (P.rev i s) = f s) :
    P.mean (fun s => P.displacement d s * (P.displacement d s + f s)) =
      ∑ i, P.mass i * d i ^ 2 := by
  calc
    _ = ∑ s, ∑ i, P.prob s * (P.tag s i * d i * (P.displacement d s + f s)) := by
      unfold mean
      apply sum_congr rfl
      intro s _
      rw [← mul_sum, ← sum_mul, displacement]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact P.coordinate_pair d i f (hf i)

theorem exc_mean (n : ℝ) (d : I → ℝ) (e : S → ℝ)
    (he : ∀ s, 2 * e s = n - P.fixed s + P.displacement d s) :
    2 * P.mean e = n - P.mean P.fixed := by
  calc
    _ = (∑ s, P.prob s) * n - P.mean P.fixed + P.mean (P.displacement d) := by
      unfold mean
      rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro s _
      have h := congrArg (fun x => P.prob s * x) (he s)
      linarith only [h]
    _ = _ := by rw [P.total, P.displacement_mean, one_mul, add_zero]

theorem variance_identity (n : ℝ) (d : I → ℝ) (e : S → ℝ)
    (he : ∀ s, 2 * e s = n - P.fixed s + P.displacement d s) :
    4 * P.variance e - P.variance P.fixed = ∑ i, P.mass i * d i ^ 2 := by
  have h₂ : 4 * P.mean (fun s => e s ^ 2) - P.mean (fun s => P.fixed s ^ 2) =
      n ^ 2 - 2 * n * P.mean P.fixed + ∑ i, P.mass i * d i ^ 2 := by
    rw [← P.second_moment d (fun s => 2 * (n - P.fixed s))
      (by intro i s; rw [P.same_fixed])]
    have hn : n ^ 2 = (∑ s, P.prob s) * n ^ 2 := by rw [P.total, one_mul]
    unfold mean
    rw [hn, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    have h := congrArg (fun x => P.prob s * x ^ 2) (he s)
    linarith only [h]
  have h₁ := congrArg (fun x : ℝ => x ^ 2) (P.exc_mean n d e he)
  unfold variance
  linarith only [h₁, h₂]

variable {V : Type*} [Fintype V]

/-- The variance version for any such finite law. The arc identity is the
only connection required between excedance counts and cycle traversals. -/
theorem scalar_variance (adj : V → V → Prop)
    (hcol : ∃ c : V → Color, ∀ u v, adj u v → c u ≠ c v)
    (C : I → Cycle V) (hedge : ∀ i j, adj ((C i).vertex j)
      ((C i).vertex (finRotate (C i).len j)))
    (n : ℝ) (exc : LinearOrder V → S → ℝ)
    (he : ∀ L s, 2 * exc L s = n - P.fixed s +
      P.displacement (fun i => circulation L (C i).vertex) s) :
    ∃ L, (∀ M, P.variance (exc L) ≤ P.variance (exc M)) ∧
      18 * (4 * P.variance (exc L) - P.variance P.fixed) ≤ B C P.mass + 9 * O C P.mass := by
  have hid (L : LinearOrder V) :
      4 * P.variance (exc L) - P.variance P.fixed = cost C P.mass L :=
    P.variance_identity n _ _ (he L)
  let L := (exists_min_cost C P.mass).choose
  refine ⟨L, ?_, ?_⟩
  · intro M
    have hm : cost C P.mass L ≤ cost C P.mass M := q_le_cost C P.mass M
    linarith only [hid L, hid M, hm]
  · rw [hid L]
    exact scalar_three_colorable adj hcol C hedge P.mass P.mass_nonneg

end Reversible
end ThreeColor
