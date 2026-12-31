import RecordGrowth

/-! Bounds for AD, AD² and AD/(1-pD) at and below the middle index. -/
noncomputable section
open Finset
namespace ForestPeak

def v (b : Seq) : Seq := conv d (accum b)
def w (b : Seq) : Seq := conv d (v b)

theorem v_step (b : Seq) (i : ℕ) :
    v b (i+1) - v b i = conv d b (i+1) := by
  have h := conv_diff d (accum b) i
  rw [diff_accum] at h
  exact h.symm

theorem conv_rorder {f g : Seq} {j : ℕ} (hu : ∀ i < j, f i ≤ g i) :
    conv d f j ≤ conv d g j := by
  rw [conv_swap, conv_swap d g]
  exact conv_order hu (fun i _ => (d_pos i).le)

namespace Kernel

variable {p t : ℝ} {k : ℕ} {g b : Seq}

theorem v_nn (H : Kernel p t k g b) (j : ℕ) (hj : j ≤ k) :
    0 ≤ v b j :=
  conv_nonneg (fun i _ => (d_pos i).le) (fun i hi => (H.acc_pos i (hi.le.trans hj)).le)

theorem v_mono (H : Kernel p t k g b) {i j : ℕ} (h : i ≤ j) (hj : j ≤ k) :
    v b i ≤ v b j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply (ih (by omega)).trans
    rw [← sub_nonneg, v_step]
    exact conv_nonneg (fun i _ => (d_pos i).le) (fun i hi => H.nn i (hi.le.trans hj))

theorem v_bound (H : Kernel p t k g b) (j : ℕ) (hj : j ≤ k) :
    v b j ≤ harm j * accum b (j-1) :=
  conv_harm fun i hi => H.acc_mono (by omega) (by omega)

theorem v_max (H : Kernel p t k g b) (j : ℕ) (hj : j ≤ k) :
    v b j ≤ harm k * accum b (k-1) :=
  (H.v_mono hj le_rfl).trans (H.v_bound k le_rfl)

theorem w_nn (H : Kernel p t k g b) (j : ℕ) (hj : j ≤ k) :
    0 ≤ w b j :=
  conv_nonneg (fun i _ => (d_pos i).le) (fun i hi => H.v_nn i (hi.le.trans hj))

theorem w_bound (H : Kernel p t k g b) (j : ℕ) (hj : j ≤ k) :
    w b j ≤ harm j * v b j :=
  conv_harm fun _ hi => H.v_mono hi.le hj

theorem w_step (H : Kernel p t k g b) (j : ℕ) (hj : j < k) :
    w b j ≤ w b (j+1) := by
  rw [← sub_nonneg]
  unfold w
  rw [← conv_diff]
  apply conv_nonneg (fun i _ => (d_pos i).le)
  intro i hi
  cases i with
  | zero => exact H.v_nn _ (by omega)
  | succ i => rw [diff, sub_nonneg]; exact H.v_mono (by omega) (by omega)

theorem w_top (H : Kernel p t k g b) :
    w b k ≤ (harm k)^2 * accum b (k-1) := by
  rw [sq, mul_assoc]
  exact (H.w_bound k le_rfl).trans
    (mul_le_mul_of_nonneg_left (H.v_bound k le_rfl) (harm_nonneg _))

theorem next_bound (H : Kernel p t k g b) {u : Seq}
    (hu : ∀ i, u i = v b i + p * conv d u i) :
    v b k + p * w b k ≤ u k := by
  have hv : ∀ i, i ≤ k → v b i ≤ u i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rw [hu i]
      refine le_add_of_nonneg_right (mul_nonneg H.hp (conv_nonneg
        (fun j _ => (d_pos j).le) ?_))
      intro j hj
      exact (H.v_nn j (by omega)).trans (ih j hj (by omega))
  rw [hu k]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (conv_rorder (fun i hi => hv i hi.le)) H.hp)

end Kernel
end ForestPeak
