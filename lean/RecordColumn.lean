import RecordAlgebra

/-! Coefficients of the columns (1 - x)⁻¹ (-D)^m / m!. -/
noncomputable section
open Finset
namespace ForestPeak

def column : ℕ → Seq
  | 0 => fun _ => 1
  | m+1 => fun i => -(conv d (column m) i) / ((m : ℝ)+1)

def columnPrev : ℕ → Seq
  | 0 => fun _ => 0
  | m+1 => column m

theorem column_head (m : ℕ) : column m 0 = if m = 0 then 1 else 0 := by
  cases m <;> simp [column]

theorem column_mul (m k : ℕ) :
    (m : ℝ) * column m k = -conv d (columnPrev m) k := by
  cases m with
  | zero => simp [columnPrev, conv]
  | succ m =>
    rw [Nat.cast_succ, columnPrev, mul_comm]
    exact (eq_div_iff (show (m : ℝ)+1 ≠ 0 by positivity)).mp (by rw [column])

theorem column_exchange (f : Seq) (m k : ℕ) :
    conv d (conv f (columnPrev m)) k = -((m : ℝ) * conv f (column m) k) := by
  have h : conv d (columnPrev m) = fun i => -(m : ℝ) * column m i := by
    funext i
    rw [neg_mul, column_mul, neg_neg]
  rw [conv_exchange, h, conv_swap, conv_scale, conv_swap (column m) f, neg_mul]

theorem column_conv_sub (f g : Seq) (k : ℕ) :
    conv d (fun i => f i - g i) k = conv d f k - conv d g k := by
  rw [conv_swap, conv_sub, conv_swap f d, conv_swap g d]

theorem column_deriv (m k : ℕ) :
    (k : ℝ) * column m k =
      conv (fun _ => 1) (column m) k - conv phi (columnPrev m) k := by
  induction m generalizing k with
  | zero => simp [column, columnPrev, conv]
  | succ m ih =>
    have he := euler_conv (column m) k
    have hd : (fun i : ℕ => (i : ℝ) * column m i) =
        (fun i => conv (fun _ => 1) (column m) i - conv phi (columnPrev m) i) :=
      funext ih
    have hc := column_exchange (fun _ => 1) (m+1) k
    have hm := column_mul (m+1) k
    rw [Nat.cast_succ, columnPrev] at hc hm
    rw [hd, column_conv_sub, hc, column_exchange phi] at he
    rw [columnPrev]
    apply mul_left_cancel₀ (show (m : ℝ)+1 ≠ 0 by positivity)
    linarith only [he, congrArg (fun r : ℝ => (k : ℝ) * r) hm]

theorem column_euler (m k : ℕ) :
    ((k : ℝ)+(m : ℝ))*column m k =
      conv (fun _ => 1) (column m) k - conv (fun _ => 1) (columnPrev m) k := by
  have h : (fun i => phi i + d i) = (fun _ : ℕ => (1 : ℝ)) := by
    funext i
    unfold phi
    ring
  have hc := conv_add phi d (columnPrev m) k
  rw [h] at hc
  rw [add_mul, column_deriv, column_mul, hc]
  ring

theorem column_next (m k : ℕ) :
    ((k : ℝ)+1+(m : ℝ))*column m (k+1) =
      ((k : ℝ)+1+(m : ℝ))*column m k - columnPrev m k := by
  have h := column_euler m (k+1)
  rw [Nat.cast_succ, conv_succ, conv_succ (fun _ => 1) (columnPrev m)] at h
  linarith only [h, column_euler m k]

end ForestPeak
