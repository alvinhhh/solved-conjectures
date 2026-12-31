import RecordAlgebra
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum

/-! A finite triangular change of variables. The n-th output of warp a
is the coefficient of v^n in exp(a v) f(v exp(-v)). -/
noncomputable section
open Finset
namespace ForestPeak

def et (a : ℝ) (n : ℕ) : ℝ := a^n / (n.factorial : ℝ)
def prodSeq (f g : Seq) (n : ℕ) : ℝ := conv f g (n+1)
def warp (a : ℝ) (f : Seq) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), et (a-i) (n-i) * f i
def tailSeq (f : Seq) : Seq := fun i => f (i+1)

theorem et_zero (a : ℝ) : et a 0 = 1 := by simp [et]
theorem et_next (a : ℝ) (i : ℕ) : ((i : ℝ)+1)*et a (i+1) = a*et a i := by
  have h : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [et, et, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

theorem prod_sum (f g : Seq) (n : ℕ) :
    prodSeq f g n = ∑ i ∈ range (n+1), f i * g (n-i) := by
  rw [prodSeq, conv, Nat.add_sub_cancel]

theorem prod_et (a b : ℝ) (n : ℕ) : prodSeq (et a) (et b) n = et (a+b) n := by
  rw [prod_sum, et, add_pow, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hei := Nat.le_of_lt_succ (mem_range.mp hi)
  have h : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have h₁ : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have h₂ : ((n-i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [et, et, Nat.cast_choose ℝ hei]
  field_simp

theorem prod_head (f g : Seq) (n : ℕ) :
    prodSeq f g n = f 0*g n + conv (tailSeq f) g n := conv_succ f g n

theorem prod_swap (f g : Seq) (n : ℕ) : prodSeq f g n = prodSeq g f n := conv_swap f g _

theorem warp_zero (a : ℝ) (f : Seq) : warp a f 0 = f 0 := by simp [warp, et_zero]

theorem warp_next (a : ℝ) (f : Seq) (n : ℕ) :
    warp a f (n+1) = f 0*et a (n+1) + warp (a-1) (tailSeq f) n := by
  rw [warp, sum_range_succ', add_comm, warp]
  simp only [Nat.cast_zero, Nat.sub_zero, sub_zero, Nat.add_sub_add_right, Nat.cast_succ]
  rw [mul_comm (f 0)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show a-((i : ℝ)+1) = a-1-i by ring]
  rfl

theorem warp_sum (a : ℝ) (f g : Seq) (n : ℕ) :
    warp a (fun i => f i+g i) n = warp a f n + warp a g n := by
  simp only [warp, mul_add, sum_add_distrib]

theorem warp_scale (a c : ℝ) (f : Seq) (n : ℕ) :
    warp a (fun i => c*f i) n = c*warp a f n := by
  simp only [warp, mul_sum, mul_left_comm c]

theorem warp_conv (a : ℝ) (f g : Seq) (n : ℕ) :
    warp a (conv f g) (n+1) = warp (a-1) (prodSeq f g) n := by
  rw [warp_next, conv_zero, zero_mul, zero_add]
  rfl

theorem prod_warp (a b : ℝ) (f : Seq) (n : ℕ) :
    prodSeq (warp a f) (et b) n = warp (a+b) f n := by
  induction n generalizing a f with
  | zero => simp [prod_head, warp_zero, et_zero]
  | succ n ih =>
    have step := ih (a-1) (tailSeq f)
    rw [prodSeq] at step
    have etail : tailSeq (warp a f) =
        fun i => f 0 * tailSeq (et a) i + warp (a-1) (tailSeq f) i := funext (warp_next a f)
    have ex := prod_et a b (n+1)
    rw [prod_head, et_zero] at ex
    rw [prod_head, warp_zero, etail, conv_add, conv_scale, step,
      warp_next (a+b), ← ex, show a+b-1 = a-1+b by ring]
    ring

theorem warp_product (a b : ℝ) (f g : Seq) (n : ℕ) :
    prodSeq (warp a f) (warp b g) n = warp (a+b) (prodSeq f g) n := by
  induction n generalizing a f with
  | zero => simp [prod_head, warp_zero]
  | succ n ih =>
    have step := ih (a-1) (tailSeq f)
    rw [prodSeq] at step
    have etail : tailSeq (warp a f) =
        fun i => f 0 * tailSeq (et a) i + warp (a-1) (tailSeq f) i := funext (warp_next a f)
    have ex := prod_warp b a g (n+1)
    rw [prod_swap, prod_head, et_zero, one_mul, add_comm b] at ex
    have ey : prodSeq f g = fun i => f 0*g i + conv (tailSeq f) g i := funext (prod_head f g)
    rw [prod_head, warp_zero, etail, conv_add, conv_scale,
      step, ey, warp_sum, warp_scale, warp_conv,
      ← ex, show a+b-1 = a-1+b by ring]
    ring

end ForestPeak
