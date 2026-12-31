import RecordColumn
import RecordCount

/-! Identify the transformed columns and recover one record count
by a diagonal sum. -/
noncomputable section
open Finset
namespace ForestPeak

theorem reduced_low {k n : ℕ} (hn : n < k) : reduced k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero => exact reduced_zero k
    | succ n =>
      have he := reduced_law k n
      have hz : diff (reduced k) n = 0 := by
        cases n with
        | zero => exact ih (by omega)
        | succ i => rw [diff, ih (by omega), ih (by omega), sub_zero]
      rw [hz, ih (by omega), mul_zero, add_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (by positivity)

theorem reduced_column (k m : ℕ) : reduced k (k+m) = column m k := by
  induction k generalizing m with
  | zero => rw [zero_add, reduced_base, column_head]; rfl
  | succ k ih =>
    have hd : diff (reduced k) (k+m) = column m k - columnPrev m k := by
      cases m with
      | zero =>
        rw [columnPrev, sub_zero, ← ih, Nat.add_zero]
        cases k with
        | zero => rfl
        | succ i => rw [diff, reduced_low (by omega : i < i+1), sub_zero]
      | succ m => rw [Nat.add_succ, diff, Nat.add_assoc k m 1, ih, ih, columnPrev]
    have he := reduced_law k (k+m)
    rw [hd, ih, Nat.cast_add, show k+m+1 = k+1+m by omega] at he
    apply mul_left_cancel₀ (show (k : ℝ)+1+(m : ℝ) ≠ 0 by positivity)
    linarith only [he, column_next m k]

def blend (a : ℝ) (m : ℕ) (f : ℕ → Seq) : Seq :=
  fun k => ∑ i ∈ range (m+1), f i k * et a (m-i)

theorem blend_conv (a : ℝ) (m : ℕ) (f : ℕ → Seq) (g : Seq) (k : ℕ) :
    blend a m (fun i => conv g (f i)) k = conv g (blend a m f) k := by
  unfold blend conv
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem recovered (k m : ℕ) :
    ((k+m : ℕ) : ℝ)*normalized k (k+m) =
      conv (fun _ => 1) (blend (k+m : ℕ) m column) k -
      conv (fun _ => 1) (blend (k+m : ℕ) m columnPrev) k := by
  have e := congrFun (unroll_warp (normalized k)) (k+m)
  change prodSeq (theta (reduced k)) (et ((k+m : ℕ) : ℝ)) (k+m) =
    ((k+m : ℕ) : ℝ)*normalized k (k+m) at e
  rw [← e, prod_sum, show k+m+1 = k+(m+1) by omega, sum_range_add]
  have hz : (∑ i ∈ range k, theta (reduced k) i * et (k+m : ℕ) (k+m-i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [theta, reduced_low (mem_range.mp hi), mul_zero, zero_mul]
  rw [hz, zero_add, ← blend_conv, ← blend_conv, blend, blend, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [theta, reduced_column, Nat.cast_add k i, column_euler, sub_mul, Nat.add_sub_add_left]

end ForestPeak
