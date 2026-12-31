import RecordTaylor

/-! A finite change-of-variables formula. Difference cancels every
off-diagonal term when the exponential parameter equals the row. -/
noncomputable section
open Finset
namespace ForestPeak

def theta (f : Seq) : Seq := fun n => (n : ℝ)*f n

def unroll (g : Seq) : Seq := fun n => prodSeq g (et (n : ℝ)) n

theorem et_transfer (a : ℝ) {i n : ℕ} (hi : i ≤ n) :
    (((n+1 : ℕ) : ℝ) - i) * et a (n+1-i) = a*et a (n-i) := by
  have he : ((n+1 : ℕ) : ℝ) - i = ((n-i : ℕ) : ℝ)+1 := by
    rw [Nat.cast_succ, Nat.cast_sub hi]
    ring
  rw [he, show n+1-i = n-i+1 by omega, et_next]

theorem warp_diag (f : Seq) (n : ℕ) : diff (warp (n : ℝ) f) n = f n := by
  cases n with
  | zero => rw [diff, warp_zero]
  | succ n =>
    rw [diff, warp, sum_range_succ, Nat.sub_self, et_zero, one_mul, warp]
    have e : (∑ i ∈ range (n+1), et (((n+1 : ℕ) : ℝ) - i) (n+1-i)*f i) =
        ∑ i ∈ range (n+1), et (((n+1 : ℕ) : ℝ)-i) (n-i)*f i := by
      refine sum_congr rfl fun i hi => ?_
      have hh := mem_range.mp hi
      have hp : 0 < ((n+1 : ℕ) : ℝ) - i := sub_pos.mpr (by exact_mod_cast hh)
      have hh' := mul_left_cancel₀ hp.ne' (et_transfer (((n+1 : ℕ) : ℝ)-i) (Nat.le_of_lt_succ hh))
      rw [hh']
    rw [e, add_sub_cancel_left]

theorem theta_warp (f : Seq) : theta (warp 0 f) = diff (warp 0 (theta f)) := by
  funext n
  cases n with
  | zero => simp [theta, diff, warp_zero]
  | succ n =>
    change ((n+1 : ℕ) : ℝ)*warp 0 f (n+1) =
      warp 0 (theta f) (n+1) - warp 0 (theta f) n
    rw [warp, warp, warp, sum_range_succ, sum_range_succ (f :=
        fun i => et (0-(i : ℝ)) (n+1-i)*theta f i) (n+1)]
    rw [mul_add, mul_sum, add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have he := et_transfer (0-i) (Nat.le_of_lt_succ (mem_range.mp hi))
      unfold theta
      linarith only [congrArg (fun x : ℝ => x*f i) he]
    unfold theta
    ring

theorem unroll_warp (f : Seq) : unroll (theta (warp 0 f)) = theta f := by
  funext n
  rw [theta_warp, unroll, prodSeq, conv_diff_left, ← prodSeq, prod_warp, zero_add]
  cases n with
  | zero => rw [conv_zero, sub_zero, warp_zero]
  | succ n =>
    rw [← prodSeq, prod_warp, zero_add]
    exact warp_diag (theta f) (n+1)

theorem unroll_injective : Function.Injective unroll := by
  intro f g h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrFun h n
    simp only [unroll, prod_sum, sum_range_succ, Nat.sub_self, et_zero, mul_one] at he
    have hx : (∑ i ∈ range n, f i*et n (n-i)) = ∑ i ∈ range n, g i*et n (n-i) :=
      sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]
    rw [hx] at he
    exact add_left_cancel he

end ForestPeak
