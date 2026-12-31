import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace DescentSplit

def w (a b : ℤ → ℝ) (k i : ℤ) : ℝ := a i * b (k - i)


def total (a b : ℤ → ℝ) (S : Finset ℤ) (k : ℤ) : ℝ :=
  ∑ i ∈ S, w a b k i


def cdf (a b : ℤ → ℝ) (S : Finset ℤ) (k t : ℤ) : ℝ :=
  ∑ i ∈ S with i ≤ t, w a b k i


lemma w_cross {a b : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hdet : ∀ i j : ℤ, i ≤ j → b i * b (j + 1) ≤ b (i + 1) * b j)
    (k : ℤ) {i j : ℤ} (hij : i ≤ j) :
    w a b (k + 1) i * w a b k j ≤ w a b k i * w a b (k + 1) j := by
  unfold w
  rw [add_sub_right_comm k 1 i, add_sub_right_comm k 1 j,
    mul_mul_mul_comm (a i) (b (k - i + 1)) (a j) (b (k - j)),
    mul_mul_mul_comm (a i) (b (k - i)) (a j) (b (k - j + 1))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha i) (ha j))
  rw [mul_comm (b (k - i + 1)), mul_comm (b (k - i))]
  exact hdet (k - j) (k - i) (sub_le_sub_left hij k)


theorem cdf_cross {a b : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (_hb : ∀ i, 0 ≤ b i)
    (hdet : ∀ i j : ℤ, i ≤ j → b i * b (j + 1) ≤ b (i + 1) * b j)
    (S : Finset ℤ) (k t : ℤ) :
    cdf a b S (k + 1) t * total a b S k ≤ cdf a b S k t * total a b S (k + 1) := by
  unfold total cdf
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i ≤ t) (w a b k),
    ← Finset.sum_filter_add_sum_filter_not S (fun i => i ≤ t) (w a b (k + 1)),
    mul_add, mul_add]
  refine add_le_add (le_of_eq (mul_comm _ _)) ?_
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  have hit : i ≤ t := (Finset.mem_filter.mp hi).2
  have htj : t < j := lt_of_not_ge (Finset.mem_filter.mp hj).2
  exact w_cross ha hdet k (hit.trans htj.le)


end DescentSplit
