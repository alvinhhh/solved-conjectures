import RecordNeighbors

/-! A truncated first moment controls the error in replacing AD by the
harmonic sum times the last coefficient of A. -/
noncomputable section
open Finset
namespace ForestPeak

def moment (b : Seq) : Seq := accum (fun j : ℕ => (j : ℝ)*b j)

theorem moment_step (b : Seq) (j : ℕ) :
    moment b (j+1) = moment b j + ((j+1 : ℕ) : ℝ)*b (j+1) :=
  accum_step (fun i : ℕ => (i : ℝ)*b i) j

theorem moment_identity (b : Seq) (k : ℕ) :
    moment b k = (k : ℝ)*accum b k - ∑ i ∈ range k, accum b i := by
  induction k with
  | zero => simp [moment, accum]
  | succ k ih =>
    rw [moment_step, ih, accum_step, sum_range_succ, Nat.cast_succ]
    ring

theorem tail_sum (b : Seq) (k : ℕ) :
    (∑ i ∈ range k, (accum b k - accum b (k-1-i))) = moment b k := by
  rw [sum_sub_distrib, sum_range_reflect (accum b) k, sum_const, card_range,
    nsmul_eq_mul, moment_identity]

theorem tail_moment {b : Seq} {i k : ℕ} (hi : i ≤ k) (hb : ∀ j ≤ k, 0 ≤ b j) :
    (i : ℝ)*(accum b k - accum b i) ≤ moment b k := by
  induction k, hi using Nat.le_induction with
  | base =>
    rw [sub_self, mul_zero]
    exact sum_nonneg fun j hj =>
      mul_nonneg (Nat.cast_nonneg _) (hb j (Nat.le_of_lt_succ (mem_range.mp hj)))
  | succ k hi ih =>
    have hp := ih (fun j hj => hb j (by omega))
    have hc : (i : ℝ) ≤ ↑(k+1) := by exact_mod_cast (by omega : i ≤ k+1)
    rw [accum_step, moment_step]
    linarith only [hp, mul_le_mul_of_nonneg_right hc (hb (k+1) le_rfl)]

theorem accum_db (b : Seq) (k : ℕ) : v b k = accum (conv d b) k := by
  induction k with
  | zero => simp [v, accum]
  | succ i ih =>
    rw [accum_step]
    linarith only [v_step b i, ih]

namespace Kernel

variable {p t : ℝ} {k : ℕ} {g b : Seq}

theorem euler_top (H : Kernel p t k g b) (j : ℕ) (hj : j ≤ k) :
    (j : ℝ)*b j - conv d b j ≤ ((k : ℝ)+1)*p * (∑ i ∈ range j, b i) := by
  rw [← H.rec_b, ← conv_sub, conv_swap, mul_comm (((k : ℝ)+1)*p)]
  apply conv_bound (fun i hi => H.nn _ (hi.le.trans hj))
  intro i _
  linarith [H.q_upper i]

theorem moment_upper (H : Kernel p t k g b) :
    moment b k ≤ (harm k + (k : ℝ)*((k : ℝ)+1)*p)*accum b k := by
  have h₁ : moment b k - v b k ≤
      (k : ℝ)*(((k : ℝ)+1)*p*accum b k) := by
    rw [accum_db b, moment, accum, accum, ← sum_sub_distrib, sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, conv_zero, sub_self, add_zero]
    have e : (k : ℝ)*(((k : ℝ)+1)*p*accum b k) =
        ∑ _i ∈ range k, (((k : ℝ)+1)*p*accum b k) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [e]
    refine sum_le_sum fun i hi => ?_
    have he := mem_range.mp hi
    exact (H.euler_top (i+1) he).trans
      (mul_le_mul_of_nonneg_left (H.acc_mono he.le le_rfl)
        (mul_nonneg (by positivity) H.hp))
  have h₂ := (H.v_bound k le_rfl).trans (mul_le_mul_of_nonneg_left
    (H.acc_mono (by omega : k-1 ≤ k) le_rfl) (harm_nonneg k))
  linarith only [h₁, h₂]

theorem harmonic_error (H : Kernel p t k g b) :
    (k : ℝ)*(harm k*accum b k - v b k) ≤
    (1+harm k)*(harm k+(k : ℝ)*((k : ℝ)+1)*p)*accum b k := by
  calc
    _ = ∑ i ∈ range k, (k : ℝ)*(d i*(accum b k-accum b (k-1-i))) := by
      simp only [v, conv, harm, mul_sub, sum_sub_distrib, sum_mul, mul_sum]
    _ ≤ ∑ i ∈ range k, ((accum b k-accum b (k-1-i)) + d i*moment b k) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have h₁ := tail_moment (by omega : k-1-i ≤ k) H.nn
      have h₂ := sub_nonneg.mpr (H.acc_mono (by omega : k-1-i ≤ k) le_rfl)
      have e : ((i : ℝ)+2)*d i = 1 := by unfold d; field_simp
      have e₁ : (k : ℝ) = ↑(k-1-i)+((i : ℝ)+1) := by
        exact_mod_cast (by omega : k = k-1-i+(i+1))
      rw [e₁]
      linarith only [mul_le_mul_of_nonneg_left h₁ (d_pos i).le,
        mul_nonneg (d_pos i).le h₂,
        congrArg (fun r : ℝ => r*(accum b k-accum b (k-1-i))) e]
    _ = (1+harm k)*moment b k := by
      rw [sum_add_distrib, tail_sum, ← sum_mul, add_mul, one_mul, harm]
    _ ≤ _ := by
      rw [mul_assoc (1+harm k)]
      exact mul_le_mul_of_nonneg_left H.moment_upper (add_nonneg (by norm_num) (harm_nonneg _))

end Kernel
end ForestPeak
