import GridWeights
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Add n earlier cells with the law of the diagonal permutation. -/
namespace GridScale
open Finset

def diagonal (n : ℕ) (v : ℕ → ℕ) : ℕ := ∑ i ∈ range n, v (2*i)

def tail (p : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ := u (p+i)

def score (n a b : ℕ) (v : ℕ → ℕ) : ℕ :=
  2*b*diagonal n v + amount a b (base (tail (2*n) v)) (exampleLaw (tail (2*n) v))

/-- A grid test rejects the law with n extra cells and mixing coefficient a/b. -/
def Excludes (n m a b : ℕ) : Prop :=
  ∃ u v, Test (n+6) m u v ∧ 2*b*(2*total ((n+6)*m) u) < m*score n a b v

theorem block_bound {n m i : ℕ} {u v : ℕ → ℕ} (hv : Test (n+6) m u v) (hi : i < n) :
    m * v (2*i) ≤ 2 * total m (fun r => u (i*m+r)) := by
  have hr (r : ℕ) (h : r < m) :
      v (2*i) ≤ u (i*m+r) + u (i*m+(m-1-r)) := by
    have he := Nat.mul_le_mul_right m (show i+1 ≤ n+6 by omega)
    rw [Nat.add_mul, Nat.one_mul] at he
    apply hv.2.2
    · omega
    · omega
    · omega
    · rw [show (2*i+1)*m = 2*(i*m)+m by ring]
      omega
  have hs := from_below hr
  rw [sum_add_distrib, sum_range_reflect (fun r => u (i*m+r)), ← two_mul] at hs
  exact hs

theorem diagonal_bound {n m : ℕ} {u v : ℕ → ℕ} (hv : Test (n+6) m u v) :
    m * diagonal n v ≤ 2 * total (n*m) u := by
  unfold diagonal
  rw [split_blocks, Finset.mul_sum, Finset.mul_sum]
  exact sum_le_sum fun _ hi => block_bound hv (mem_range.mp hi)

theorem tail_bound {n m a b : ℕ} {u v : ℕ → ℕ} (hv : Test (n+6) m u v)
    (ha : a ≤ b) (hcut : m*a ≤ 4*b) :
    m * amount a b (base (tail (2*n) v)) (exampleLaw (tail (2*n) v)) ≤
    2*b*(2*total (6*m) (tail (n*m) u)) := by
  have hs : Steps (tail (n*m) u) := fun i => hv.2.1 (n*m+i)
  have ht : ∀ i j t : ℕ, i < 6*m → j < 6*m → t+1 < 2*6 →
      i+j+1 = (t+1)*m → tail (2*n) v t ≤ tail (n*m) u i + tail (n*m) u j := by
    intro i j t hi hj ht he
    unfold tail
    apply hv.2.2
    · rw [Nat.add_mul]; omega
    · rw [Nat.add_mul]; omega
    · omega
    · rw [show (2*n+t+1)*m = 2*(n*m)+(t+1)*m by ring]
      omega
  exact weight_bound ha hcut (layer_bounds hs ht).1 (layer_bounds hs ht).2

theorem necessary {n m a b : ℕ} (ha : a ≤ b) (h : Excludes n m a b) : 4*b < m*a := by
  obtain ⟨u,v,hv,hl⟩ := h
  by_contra! hcut
  apply Nat.not_le_of_gt hl
  unfold score
  rw [Nat.mul_add, Nat.mul_left_comm m (2*b), Nat.add_mul n 6, total_add,
    Nat.mul_add 2 (total _ _), Nat.mul_add (2*b)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (diagonal_bound hv)) (tail_bound hv ha hcut)

end GridScale

#print axioms GridScale.diagonal
#print axioms GridScale.tail
#print axioms GridScale.score
#print axioms GridScale.Excludes
#print axioms GridScale.block_bound
#print axioms GridScale.diagonal_bound
#print axioms GridScale.tail_bound
#print axioms GridScale.necessary
