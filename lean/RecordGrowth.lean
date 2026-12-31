import RecordTransfer

/-! Decreasing coefficients give bounds for both endpoint weights. -/
noncomputable section
open Finset
namespace ForestPeak
namespace Kernel

variable {p t : ℝ} {k : ℕ} {g b : Seq}

theorem rec_b (H : Kernel p t k g b) (j : ℕ) :
    conv (q t g) b j = (j : ℝ) * b j := (H.law j).symm

theorem nn (H : Kernel p t k g b) (j : ℕ) (hj : j ≤ k) : 0 ≤ b j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hz : j = 0
    · rw [hz, H.head]; norm_num
    have ht : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply nonneg_of_mul_nonneg_right _ ht
    rw [← H.rec_b]
    apply conv_nonneg
    · exact fun i hi => (d_pos i).le.trans (H.q_lower i (hi.trans_le hj))
    exact fun i hi => ih i hi (hi.le.trans hj)

theorem prev (H : Kernel p t k g b) (j : ℕ) (hj : j < k) :
    b (j+1) ≤ b j := by
  have e : conv (q t g) b (j+1) =
      (∑ i ∈ range j, q t g (i+1) * b (j-1-i)) + q t g 0 * b j := by
    rw [conv, sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show j-(i+1) = j-1-i by omega]
  have h₁ : (∑ i ∈ range j, q t g (i+1) * b (j-1-i)) ≤ conv (q t g) b j :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (H.q_decr (Nat.le_succ i)) (H.nn _ (by omega))
  have h₂ : q t g 0 * b j ≤ 1 * b j :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg H.ht (H.g_nonneg 0))) (H.nn _ hj.le)
  have he := e.trans_le (add_le_add h₁ h₂)
  rw [H.rec_b, H.rec_b, Nat.cast_succ] at he
  exact le_of_mul_le_mul_left
    (show ((j : ℝ)+1) * b (j+1) ≤ ((j : ℝ)+1) * b j by linarith) (by positivity)

theorem decrease (H : Kernel p t k g b) {i j : ℕ} (h : i ≤ j) (hj : j ≤ k) :
    b j ≤ b i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (H.prev j (by omega)).trans (ih (by omega))

theorem acc_mono (H : Kernel p t k g b) {i j : ℕ} (h : i ≤ j) (hj : j ≤ k) :
    accum b i ≤ accum b j := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
  intro l hl _
  have := mem_range.mp hl
  exact H.nn _ (by omega)

theorem acc_pos (H : Kernel p t k g b) (i : ℕ) (hi : i ≤ k) : 0 < accum b i := by
  have e := H.acc_mono (Nat.zero_le i) hi
  exact lt_of_lt_of_le (show 0 < accum b 0 by simp [accum, H.head]) e

theorem average (H : Kernel p t k g b) {f : Seq} (hf : Antitone f)
    (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ k) :
    (j : ℝ)*conv f b j ≤ (∑ i ∈ range j, f i)*accum b (j-1) := by
  rw [accum, Nat.sub_add_cancel hj]
  exact conv_reverse hf fun _ _ he hl => H.decrease he (hl.le.trans hk)

theorem db (H : Kernel p t k g b) (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ k) :
    (j : ℝ)*conv d b j ≤ harm k * accum b (k-1) :=
  (H.average d_decr j hj hk).trans
    (mul_le_mul (harm_mono hk) (H.acc_mono (by omega) (by omega))
      (H.acc_pos _ (by omega)).le (harm_nonneg _))

theorem b_upper (H : Kernel p t k g b) (hk : 1 ≤ k) :
    (k : ℝ)^2 * b k ≤ (harm k + (k : ℝ)*((k : ℝ)+1)*p) * accum b (k-1) := by
  have z := H.average H.q_decr k hk le_rfl
  have h : (∑ i ∈ range k, q t g i) ≤ harm k + (k : ℝ)*((k : ℝ)+1)*p := by
    apply (sum_le_sum (s := range k) (fun i _ => H.q_upper i)).trans
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_assoc, harm]
  rw [H.rec_b, ← mul_assoc, ← sq] at z
  exact z.trans (mul_le_mul_of_nonneg_right h (H.acc_pos _ (by omega)).le)

theorem db_lower (H : Kernel p t k g b) (j : ℕ) (hj : j ≤ k) :
    conv d b j ≤ (j : ℝ)*b j := by
  rw [← H.rec_b]
  exact conv_order (fun i hi => H.q_lower i (hi.trans_le hj))
    (fun i hi => H.nn _ (hi.le.trans hj))

theorem remainder (H : Kernel p t k g b) (hk : 1 ≤ k) :
    (k : ℝ) * (((k : ℝ)*b k - conv d b k) -
        (((k-1 : ℕ) : ℝ)*b (k-1) - conv d b (k-1))) ≤
      ((k : ℝ)+1)*p * accum b (k-1) := by
  let r := fun i => q t g i - d i
  have e : conv (diff r) b k = ((k : ℝ)*b k - conv d b k) -
        (((k-1 : ℕ) : ℝ)*b (k-1) - conv d b (k-1)) := by
    have ht := conv_diff_left r b (k-1)
    rw [Nat.sub_add_cancel hk] at ht
    unfold r at ht ⊢
    rwa [conv_sub, conv_sub, H.rec_b, H.rec_b] at ht
  rw [← e]
  have h₁ := conv_order (j := k) (fun i _ => H.q_drop i)
    (fun i hi => H.nn _ hi.le)
  have h₂ : conv (fun i => ((k : ℝ)+1)*p * diff phi i) b k =
      ((k : ℝ)+1)*p * conv (diff phi) b k := by
    simp only [conv, mul_sum, mul_assoc]
  rw [h₂] at h₁
  apply (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) H.hp)
  apply (H.average phi_diff_decr k hk le_rfl).trans
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right (phi_diff_sum k) (H.acc_pos (k-1) (by omega)).le)

end Kernel
end ForestPeak
