import GridPair
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Sum the two-pair certificates on all residue layers, including grids with fewer than four. -/
namespace GridScale
open Finset

def total (n : ℕ) (u : ℕ → ℕ) : ℕ := ∑ i ∈ range n, u i

theorem total_add (n m : ℕ) (u : ℕ → ℕ) :
    total (n+m) u = total n u + total m (fun i => u (n+i)) :=
  sum_range_add u n m

theorem split_blocks (n m : ℕ) (u : ℕ → ℕ) :
    total (n*m) u = ∑ i ∈ range n, total m (fun r => u (i*m+r)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_mul, total_add, ih, sum_range_succ]

theorem six_total (m : ℕ) (u : ℕ → ℕ) :
    (∑ r ∈ range m, six (layer m u r)) = total (6*m) u := by
  rw [split_blocks]
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp [sum_range_succ, six, layer]

theorem pair_total (m : ℕ) (u : ℕ → ℕ) :
    (∑ r ∈ range m, pairCost m u r) = 2 * total (6*m) u := by
  unfold pairCost
  rw [sum_add_distrib, sum_range_reflect (fun r => six (layer m u r)), six_total, two_mul]

theorem reflect_cost {m r : ℕ} (hr : r < m) (u : ℕ → ℕ) :
    pairCost m u (m-1-r) = pairCost m u r := by
  unfold pairCost
  rw [show m - 1 - (m - 1 - r) = r by omega, Nat.add_comm]

theorem from_below {f : ℕ → ℕ} {a n : ℕ} (hl : ∀ i, i < n → a ≤ f i) :
    n*a ≤ ∑ i ∈ range n, f i := by
  calc
    _ = ∑ _i ∈ range n, a := by
      clear hl
      induction n with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, sum_range_succ]; omega
    _ ≤ _ := sum_le_sum fun i hi => hl i (mem_range.mp hi)

theorem outer_four (d : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (d+4), f i) =
    (∑ i ∈ range d, f (2+i)) + f 0 + f 1 + f (d+2) + f (d+3) := by
  rw [sum_range_succ, sum_range_succ, show d+2 = 2+d by omega, sum_range_add]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [Nat.add_comm 2 d]
  ac_rfl

theorem outside_bound {m a b : ℕ} (f : ℕ → ℕ)
    (hs : ∀ r, r < m → f (m-1-r) = f r)
    (ha : ∀ r, r < m → a ≤ f r)
    (hb : ∀ r, r < m → b ≤ f 0 + f r) :
    m*a ≤ (∑ i ∈ range m, f i) ∧
    ((m ≤ 3 ∧ m*b ≤ 2*(∑ i ∈ range m, f i)) ∨
    (4 ≤ m ∧ 2*b + (m-4)*a ≤ ∑ i ∈ range m, f i)) := by
  refine ⟨from_below ha, ?_⟩
  by_cases h : m ≤ 3
  · left
    refine ⟨h, ?_⟩
    rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl|rfl
    · simp
    · have h0 := hb 0 (by decide)
      simp
      omega
    · have h1 := hb 1 (by decide)
      simp [sum_range_succ]
      omega
    · have h0 := hb 0 (by decide)
      have h1 := hb 1 (by decide)
      have h2 : f 2 = f 0 := hs 0 (by decide)
      simp [sum_range_succ]
      omega
  · right
    obtain ⟨d,rfl⟩ : ∃ d, m = d + 4 := ⟨m-4, by omega⟩
    refine ⟨by omega, ?_⟩
    have h0 : f (d+3) = f 0 := by simpa using hs 0 (by omega)
    have h1 : f (d+2) = f 1 := by simpa using hs 1 (by omega)
    have h01 := hb 1 (by omega)
    have hc : d*a ≤ ∑ i ∈ range d, f (2+i) :=
      from_below (f := fun i => f (2+i)) fun i hi => ha _ (by omega)
    rw [outer_four, Nat.add_sub_cancel]
    omega

theorem layer_bounds {m : ℕ} {u v : ℕ → ℕ}
    (hs : Steps u)
    (ht : ∀ i j t : ℕ, i < 6*m → j < 6*m → t+1 < 2*6 →
      i+j+1 = (t+1)*m → v t ≤ u i + u j) :
    m * base v ≤ 2 * total (6*m) u ∧
    ((m ≤ 3 ∧ m * exampleLaw v ≤ 2*(2 * total (6*m) u)) ∨
    (4 ≤ m ∧ 2 * exampleLaw v + (m-4)*base v ≤ 2 * total (6*m) u)) := by
  rw [← pair_total]
  apply outside_bound
  · intro r hr
    exact reflect_cost hr u
  · intro r hr
    exact permutation_bound (pair_bound ht hr)
  · intro r hr
    exact two_pairs hr hs (pair_bound ht (show 0 < m by omega)) (pair_bound ht hr)

end GridScale

#print axioms GridScale.total
#print axioms GridScale.total_add
#print axioms GridScale.split_blocks
#print axioms GridScale.six_total
#print axioms GridScale.pair_total
#print axioms GridScale.reflect_cost
#print axioms GridScale.from_below
#print axioms GridScale.outer_four
#print axioms GridScale.outside_bound
#print axioms GridScale.layer_bounds
