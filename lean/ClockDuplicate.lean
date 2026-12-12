import ClockReflect

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset

/-- Add each entry to its right neighbor, repeating the operation k times. -/
def binSum (k : ℕ) (f : ℕ → ℚ) (i : ℕ) : ℚ :=
  match k with
  | 0 => f i
  | k+1 => binSum k f i + binSum k f (i+1)

private theorem bin_step (n k i : ℕ) :
    binSum k (raw (n+1)) (i+1) - binSum k (raw (n+1)) i = binSum k (raw n) i := by
  induction k generalizing i with
  | zero => exact raw_step n i
  | succ k ih =>
    simp only [binSum]
    linarith [ih i, ih (i+1)]

/-- Add the two half-interval subdivisions with their dyadic denominators cleared. -/
private def doubled (n i : ℕ) : ℚ :=
  2^(n-i) * binSum i (raw n) 0 + 2^i * binSum (n-i) (raw n) i

private theorem double_step (n : ℕ) {i : ℕ} (h : i ≤ n) :
    doubled (n+1) (i+1) - doubled (n+1) i = doubled n i := by
  unfold doubled
  rw [Nat.add_sub_add_right, show n+1-i = n-i+1 by omega]
  simp only [binSum, pow_succ]
  rw [← bin_step n i 0, ← bin_step n (n-i) i]
  ring

private theorem double_endpoint {n : ℕ} (hn : 2 ≤ n) : doubled n n = doubled n 0 := by
  simp only [doubled, Nat.sub_self, Nat.sub_zero, pow_zero, binSum, raw_end hn]
  ring

private theorem double_zero_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n+1), doubled n i = 0 := by
  calc
    _ = ∑ i ∈ range (n+1), (doubled (n+1) (i+1) - doubled (n+1) i) := by
      refine sum_congr rfl (fun i hi => (double_step n ?_).symm)
      exact Nat.le_of_lt_succ (mem_range.mp hi)
    _ = 0 := by
      rw [sum_range_sub, double_endpoint (by omega), sub_self]

private theorem double_value (n : ℕ) {i : ℕ} (hi : i ≤ n) : doubled n i = 2 * raw n i := by
  induction n generalizing i with
  | zero => norm_num [Nat.eq_zero_of_le_zero hi, doubled, binSum, raw]
  | succ n ih =>
    refine row_eq_of_step (f := doubled (n+1)) (g := fun j => 2 * raw (n+1) j) ?_ ?_ hi
    · intro j hj
      rw [double_step n (by omega), ← mul_sub, raw_step, ih (i := j) (by omega)]
    · rw [double_zero_sum (by omega), ← Finset.mul_sum, raw_sum (by omega : 1 ≤ n+1), mul_zero]

theorem bin_mirror (f : ℕ → ℚ) (k i j : ℕ) (e : ∀ u v, u+v=k+i+j → f u = f v) :
    binSum k f i = binSum k f j := by
  induction k generalizing i j with
  | zero => exact e i j (by omega)
  | succ k ih =>
    rw [binSum, binSum, add_comm (binSum k f j)]
    exact congrArg₂ (· + ·) (ih i (j+1) (fun u v h => e u v (by omega)))
      (ih (i+1) j (fun u v h => e u v (by omega)))

theorem raw_duplication (h : ℕ) :
    2^h * binSum h (raw (2*h)) 0 = raw (2*h) h := by
  have hr : binSum h (raw (2*h)) h = binSum h (raw (2*h)) 0 := by
    apply bin_mirror
    intro u v huv
    rw [show u = 2*h-v by omega, even_reflection h (by omega)]
  have he := double_value (2*h) (i:=h) (by omega)
  rw [doubled, show 2*h-h=h by omega, hr] at he
  linarith

#print axioms binSum
#print axioms bin_mirror
#print axioms raw_duplication
end BernoulliClock
