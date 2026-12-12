import PivotDefs

namespace GLT
open Finset

def ramp (l : ℕ) (t : ℤ) : ℚ :=
  if 0 ≤ t then (Nat.choose (t.toNat+l) l : ℚ) else 0

def baseStep (m l : ℕ) (t : ℤ) : ℚ :=
  ramp l t / (Nat.choose (m-1+l) l : ℚ) / (m+l : ℚ)

/-- Regularized recurrence for the weighted cycle coefficients. The
regularization cancels for all t below the sum of the marked weights. -/
def cycle : List ℕ → ℕ → ℕ → ℤ → ℚ
  | [], m, l, t => -(∑ i ∈ range l, baseStep m i t)
  | a::b, m, l, t => cycle b m l t - cycle b m (l+1) t + cycle b m (l+1) (t-a)

lemma cycle_cons (a : ℕ) (b : List ℕ) (m l : ℕ) (t : ℤ) :
    cycle (a::b) m l t = cycle b m l t - cycle b m (l+1) t + cycle b m (l+1) (t-a) := by
  rw [cycle]

lemma cycle_nil_step (m l : ℕ) (t : ℤ) :
    cycle [] m l t - cycle [] m (l+1) t = baseStep m l t := by
  simp only [cycle, sum_range_succ]
  ring

theorem cycle_nil_sub (m l : ℕ) (t : ℤ) :
    cycle [] m l t - cycle [] m (l+1) t =
    (if 0 ≤ t then (Nat.choose (t.toNat+l) l : ℚ) /
      (Nat.choose (m-1+l) l : ℚ) else 0) / (m+l : ℚ) := by
  rw [cycle_nil_step]
  unfold baseStep ramp
  split <;> simp

theorem cycle_nil_neg (m l : ℕ) (t : ℤ) (h : t<0) : cycle [] m l t = 0 := by
  simp [cycle,baseStep,ramp,not_le.mpr h]

end GLT
