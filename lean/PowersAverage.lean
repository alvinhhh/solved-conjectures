import PowersCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false
set_option warningAsError true

namespace PowerLaw

open Finset

private theorem window_partition {a b h : ℝ} (hab : a < b) (hh : 0 < h) :
    ∃ n : ℕ, (range n).Nonempty ∧
      (∀ i ∈ range n, a ≤ a + i*h ∧ a + i*h ≤ b) ∧
      b-a ≤ n*h ∧ n*h ≤ b-a+h := by
  let k := ⌊(b-a)/h⌋₊
  have hk : (k : ℝ)*h ≤ b-a :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab.le) hh.le))
  refine ⟨k + 1, ⟨0, mem_range.mpr (Nat.succ_pos k)⟩, ?_, ?_, ?_⟩
  · intro i hi
    have hik : (i : ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hh.le),
      by linarith [(mul_le_mul_of_nonneg_right hik hh.le).trans hk]⟩
  · exact ((div_lt_iff₀ hh).mp (Nat.lt_succ_floor ((b-a)/h))).le
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add_left hk h

private theorem sum_windows (H : ℝ → ℝ) (a h : ℝ) (n : ℕ) :
    ∑ i ∈ range n, window H h (a + i*h) = H (a + n*h) - H a := by
  simpa only [window, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_mul, one_mul,
    zero_mul, add_zero, add_assoc] using sum_range_sub (fun i : ℕ => H (a + i*h)) n

theorem substantial_window {H : ℝ → ℝ} (hm : Monotone H) {a b : ℝ} (hab : a < b)
    (hab' : H a < H b) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ c*h ≤ window H h t := by
  let c := (H b - H a)/(b-a+1)
  have hd : 0 < b-a+1 := by linarith
  have hc : 0 < c := div_pos (sub_pos.mpr hab') hd
  refine ⟨c, hc, ?_⟩
  intro h hh h1
  obtain ⟨n, hn, starts, reaches, bound⟩ := window_partition hab hh
  have total : (∑ _i ∈ range n, c*h) ≤ ∑ i ∈ range n, window H h (a + i*h) := by
    rw [sum_const, card_range, nsmul_eq_mul, sum_windows]
    calc
      (n : ℝ) * (c*h) = c * (n*h) := mul_left_comm _ _ _
      _ ≤ c * (b-a+1) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = H b - H a := div_mul_cancel₀ _ hd.ne'
      _ ≤ H (a + n*h) - H a := sub_le_sub (hm (by linarith)) le_rfl
  obtain ⟨i, hi, hw⟩ := exists_le_of_sum_le hn total
  exact ⟨a + i*h, (starts i hi).1, (starts i hi).2, hw⟩

theorem small_window {H : ℝ → ℝ} (hl : ∀ x, 0 ≤ H x) (hu : ∀ x, H x ≤ 1)
    {a b : ℝ} (hab : a < b) {h : ℝ} (hh : 0 < h) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ window H h t ≤ h/(b-a) := by
  obtain ⟨n, hn, starts, reaches, _⟩ := window_partition hab hh
  have total : (∑ i ∈ range n, window H h (a + i*h)) ≤ ∑ _i ∈ range n, h/(b-a) := by
    rw [sum_windows, sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc]
    exact (sub_le_self _ (hl a)).trans ((hu _).trans
      ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by rwa [one_mul])))
  obtain ⟨i, hi, hw⟩ := exists_le_of_sum_le hn total
  exact ⟨a + i*h, (starts i hi).1, (starts i hi).2, hw⟩

end PowerLaw
