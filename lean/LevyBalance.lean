import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace LevyWeights

open Set Filter Real
open scoped Topology

open Finset

variable {ι : Type*} [Fintype ι]

/-- Majorization in the doubly stochastic formulation. The more
concentrated array is the first argument. -/
structure Mixing (a b : ι → ℝ) where
  m : ι → ι → ℝ
  nonneg : ∀ i j, 0 ≤ m i j
  row : ∀ i, ∑ j, m i j = 1
  col : ∀ j, ∑ i, m i j = 1
  image : ∀ i, b i = ∑ j, m i j * a j

def Weights (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def entropy (w : ι → ℝ) : ℝ := -(∑ i, w i * log (w i))

/-- Jump intensity above x for a weighted sum, in terms of its inverted tail. -/
def intensity (h : ℝ → ℝ) (w : ι → ℝ) (x : ℝ) : ℝ := ∑ i, h (w i / x)

structure Shape (p n : ℝ → ℝ) : Prop where
  positive : ConcaveOn ℝ (Ici 0) p
  negative : ConvexOn ℝ (Ici 0) n
  p_zero : p 0 = 0
  n_zero : n 0 = 0
  n_nn : ∀ x, 0 ≤ x → 0 ≤ n x
  order : ∀ x, 0 ≤ x → n x ≤ p x

variable {a b : ι → ℝ} {p n : ℝ → ℝ}

theorem Weights.le_one (ha : Weights a) (i : ι) : a i ≤ 1 := by
  rw [← ha.2]
  exact single_le_sum (fun j _ => ha.1 j) (mem_univ i)

theorem Mixing.image_weights (M : Mixing a b) (ha : Weights a) : Weights b := by
  constructor
  · intro i
    rw [M.image i]
    exact sum_nonneg (fun j _ => mul_nonneg (M.nonneg i j) (ha.1 j))
  · simp_rw [M.image]
    rw [sum_comm]
    simp_rw [← sum_mul, M.col, one_mul]
    exact ha.2

theorem Mixing.convex_sum (M : Mixing a b) (ha : Weights a) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ici 0) f) :
    (∑ i, f (b i)) ≤ ∑ i, f (a i) := by
  calc
    _ ≤ ∑ i, ∑ j, M.m i j * f (a j) := by
      apply sum_le_sum
      intro i _
      rw [M.image]
      simpa only [smul_eq_mul] using hf.map_sum_le (t := univ) (w := M.m i) (p := a)
        (fun j _ => M.nonneg i j) (M.row i) (fun j _ => ha.1 j)
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, M.col, one_mul]

theorem Mixing.entropy_le (M : Mixing a b) (ha : Weights a) :
    entropy a ≤ entropy b := by
  exact neg_le_neg (M.convex_sum ha convexOn_mul_log)

theorem Mixing.tails (M : Mixing a b) (ha : Weights a) (h : Shape p n)
    {x : ℝ} (hx : 0 < x) :
    intensity p a x ≤ intensity p b x ∧ intensity n b x ≤ intensity n a x := by
  have step {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) :
      ConvexOn ℝ (Ici 0) (fun y => f (y/x)) := by
    refine ⟨convex_Ici _, ?_⟩
    intro y hy z hz c d hc hd hcd
    simp only [smul_eq_mul, add_div, mul_div_assoc]
    exact hf.2 (div_nonneg hy hx.le) (div_nonneg hz hx.le) hc hd hcd
  refine ⟨?_, M.convex_sum ha (step h.negative)⟩
  have k := M.convex_sum ha (step h.positive.neg)
  simpa only [Pi.neg_apply, sum_neg_distrib, neg_le_neg_iff, intensity] using k

end LevyWeights

#print axioms LevyWeights.Mixing
#print axioms LevyWeights.Weights
#print axioms LevyWeights.entropy
#print axioms LevyWeights.intensity
#print axioms LevyWeights.Shape
#print axioms LevyWeights.Weights.le_one
#print axioms LevyWeights.Mixing.image_weights
#print axioms LevyWeights.Mixing.convex_sum
#print axioms LevyWeights.Mixing.entropy_le
#print axioms LevyWeights.Mixing.tails
