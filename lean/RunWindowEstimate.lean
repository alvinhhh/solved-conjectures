import RunWindows

/-! A quadratic bound on the number of square windows. -/
namespace RunLength
open Finset

def windowCap (n : ℕ) : ℕ := 20 * ((n-3)+(n-9)) + (n-8)^2

private theorem rootMin_tail (j : ℕ) : 7 + 5*j ≤ rootMin (j+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h : 5 ≤ rootMin (j+1) := rootMin_mono (show 1 ≤ j+1 by omega)
    change 7 + 5*(j+1) ≤ rootMin (j+1) + rootMin (j+2)
    omega

private theorem square_step (t : ℕ) : 20*(t-5) + (t-10)^2 ≤ t^2 := by
  by_cases ht : t < 10
  · have small : ∀ i : Fin 10, 20*(i.val-5) + (i.val-10)^2 ≤ i.val^2 := by decide
    exact small ⟨t, ht⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ht)
  rw [show 10+u-5 = 5+u by omega, Nat.add_sub_cancel_left, Nat.pow_two, Nat.pow_two,
    Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm u 10]
  omega

/-- Each successive rank spends at most the decrease in the remaining square. -/
private theorem tail_bound (n k : ℕ) :
    20 * (∑ j ∈ range k, (n+1-2*rootMin (j+2))) + (n-8-10*k)^2 ≤ (n-8)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr := rootMin_tail k
    have step := square_step (n-8-10*k)
    have e : n-8-10*(k+1) = n-8-10*k-10 := by omega
    rw [sum_range_succ, Nat.mul_add, e]
    omega

theorem window_estimate (n : ℕ) : 20 * windowsBound n ≤ windowCap n := by
  obtain _ | _ | k := n
  · decide
  · decide
  rw [windowsBound, sum_range_succ', sum_range_succ', windowCap]
  have := tail_bound (k+2) k
  have h₀ : rootMin 0 = 2 := rfl
  have h₁ : rootMin (0+1) = 5 := rfl
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

end RunLength
