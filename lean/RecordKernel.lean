import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite coefficient calculus for the rooted forest peak problem.
The first input to conv is indexed starting at degree one. -/
noncomputable section
open Finset
namespace ForestPeak

abbrev Seq := ℕ → ℝ

def conv (f g : Seq) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, f i * g (j-1-i)

def diff (f : Seq) : Seq
  | 0 => f 0
  | i+1 => f (i+1) - f i

def accum (f : Seq) (i : ℕ) : ℝ := ∑ j ∈ range (i+1), f j

def d (i : ℕ) : ℝ := 1 / ((i : ℝ)+2)

def harm (k : ℕ) : ℝ := ∑ i ∈ range k, d i

theorem d_pos (i : ℕ) : 0 < d i := by unfold d; positivity
theorem d_decr : Antitone d := by
  intro i j h
  unfold d
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)
theorem d_half (i : ℕ) : d i ≤ 1/2 := by
  simpa [d] using d_decr (Nat.zero_le i)

theorem harm_nonneg (k : ℕ) : 0 ≤ harm k :=
  sum_nonneg fun i _ => (d_pos i).le

theorem harm_mono : Monotone harm := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) fun k _ _ => (d_pos k).le

theorem harm_half (k : ℕ) : harm k ≤ (k : ℝ)/2 := by
  calc
    _ ≤ ∑ _i ∈ range k, (1/2 : ℝ) := sum_le_sum fun i _ => d_half i
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

@[simp] theorem conv_zero (f g : Seq) : conv f g 0 = 0 := by simp [conv]

theorem conv_swap (f g : Seq) (j : ℕ) : conv f g j = conv g f j := by
  unfold conv
  rw [← sum_range_reflect (fun i => f i * g (j-1-i)) j]
  refine sum_congr rfl fun i h => ?_
  rw [show j-1-(j-1-i) = i from by have := mem_range.mp h; omega, mul_comm]

theorem conv_sub (f g u : Seq) (j : ℕ) :
    conv (fun i => f i - g i) u j = conv f u j - conv g u j := by
  simp only [conv, sub_mul, sum_sub_distrib]

theorem conv_diff (f g : Seq) (j : ℕ) :
    conv f (diff g) (j+1) = conv f g (j+1) - conv f g j := by
  unfold conv
  rw [sum_range_succ, sum_range_succ (f := fun i => f i * g (j+1-1-i))]
  simp only [Nat.add_sub_cancel, Nat.sub_self, show diff g 0 = g 0 from rfl]
  rw [add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show j-i = j-1-i+1 by omega]
  exact mul_sub (f i) (g (j-1-i+1)) (g (j-1-i))

theorem conv_diff_left (f g : Seq) (j : ℕ) :
    conv (diff f) g (j+1) = conv f g (j+1) - conv f g j := by
  rw [conv_swap, conv_diff, conv_swap g f, conv_swap g f]

theorem conv_nonneg {f g : Seq} {j : ℕ}
    (hf : ∀ i < j, 0 ≤ f i) (hg : ∀ i < j, 0 ≤ g i) : 0 ≤ conv f g j := by
  apply sum_nonneg
  intro i h
  have := mem_range.mp h
  exact mul_nonneg (hf i this) (hg _ (by omega))

theorem conv_bound {f g : Seq} {j : ℕ} {t : ℝ}
    (hf : ∀ i < j, 0 ≤ f i) (hg : ∀ i < j, g i ≤ t) :
    conv f g j ≤ (∑ i ∈ range j, f i) * t := by
  rw [sum_mul]
  apply sum_le_sum
  intro i h
  have := mem_range.mp h
  exact mul_le_mul_of_nonneg_left (hg _ (by omega)) (hf i this)

theorem conv_harm {g : Seq} {j : ℕ} {t : ℝ} (hg : ∀ i < j, g i ≤ t) :
    conv d g j ≤ harm j * t :=
  conv_bound (fun i _ => (d_pos i).le) hg

theorem conv_order {f u g : Seq} {j : ℕ}
    (hf : ∀ i < j, f i ≤ u i) (hg : ∀ i < j, 0 ≤ g i) :
    conv f g j ≤ conv u g j := by
  refine sum_le_sum fun i h => ?_
  have := mem_range.mp h
  exact mul_le_mul_of_nonneg_right (hf _ this) (hg _ (by omega))

theorem diff_accum (f : Seq) : diff (accum f) = f := by
  funext i
  cases i with
  | zero => simp [accum, diff]
  | succ i => rw [diff, accum, accum, sum_range_succ, add_sub_cancel_left]

theorem accum_step (f : Seq) (j : ℕ) : accum f (j+1) = accum f j + f (j+1) :=
  sum_range_succ f (j+1)

theorem conv_reverse {f b : Seq} {j : ℕ} (hf : Antitone f)
    (hb : ∀ p q, p ≤ q → q < j → b q ≤ b p) :
    (j : ℝ) * conv f b j ≤ (∑ i ∈ range j, f i) * ∑ i ∈ range j, b i := by
  have ht : AntivaryOn (fun i => b (j-1-i)) f (↑(range j) : Set ℕ) := by
    intro i hi l hl h
    have hi' := mem_range.mp hi
    have hli : l < i := lt_of_not_ge fun ho => (not_lt_of_ge (hf ho)) h
    exact hb _ _ (by omega) (by omega)
  have he := ht.card_mul_sum_le_sum_mul_sum
  rw [card_range, sum_range_reflect b j, mul_comm (∑ i ∈ range j, b i)] at he
  simpa only [conv, mul_comm] using he

end ForestPeak
