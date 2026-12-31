import RecordMoment
import RecordAlgebra

/-! Bound the correction terms in the exact first difference. -/
noncomputable section
open Finset
namespace ForestPeak

theorem conv_const (c : ℝ) (b : Seq) {k : ℕ} (hk : 1 ≤ k) :
    conv (fun _ => c) b k = c * accum b (k-1) := by
  rw [conv_swap, conv, accum, Nat.sub_add_cancel hk, ← sum_mul, mul_comm]

theorem conv_rscale (c : ℝ) (f b : Seq) (i : ℕ) :
    conv f (fun j => c*b j) i = c*conv f b i := by
  rw [conv_swap, conv_scale, conv_swap b f]

namespace Kernel

variable {p t : ℝ} {k : ℕ} {g b u : Seq}

theorem q_correction (H : Kernel p t k g b) (i : ℕ) (hi : i < k) :
    ((k : ℝ)+1)*p - (q t g i - d i) ≤
      ((k : ℝ)+1)*p*d i + p*harm k := by
  have h₁ : t * conv d g i ≤ harm k := by
    rw [← conv_rscale]
    have he : ∀ j < i, t*g j ≤ 1 := by
      intro j hj
      have hm := H.q_lower j (by omega)
      unfold q at hm
      linarith [d_pos j]
    exact (conv_harm he).trans (by simpa using harm_mono hi.le)
  unfold q
  rw [H.geom i]
  unfold phi
  linarith only [mul_le_mul_of_nonneg_left h₁ H.hp, H.mass,
    congrArg (fun r : ℝ => r*d i) H.mass]

theorem euler_correction (H : Kernel p t k g b) (hk : 1 ≤ k) :
    ((k : ℝ)+1)*p*accum b (k-1) - ((k : ℝ)*b k - conv d b k) ≤
      ((k : ℝ)+1)*p*conv d b k + p*harm k*accum b (k-1) := by
  have h := conv_order H.q_correction (fun i hi => H.nn i hi.le)
  rw [conv_sub, conv_const _ b hk, conv_sub, H.rec_b, conv_add,
    conv_scale, conv_const _ b hk] at h
  exact h

theorem b_mass (H : Kernel p t k g b) (hk : 1 ≤ k) :
    (k : ℝ)*b k ≤ accum b (k-1) := by
  rw [← H.rec_b]
  have h : ∀ i < k, q t g i ≤ 1 :=
    fun i _ => sub_le_self _ (mul_nonneg H.ht (H.g_nonneg i))
  exact (conv_order h (fun i hi => H.nn i hi.le)).trans
    (by rw [conv_const _ b hk, one_mul])

theorem q_sharp (H : Kernel p t k g b) (i : ℕ) (hi : i < k) :
    q t g i - d i ≤ (k : ℝ)*p := by
  have hm : 1 ≤ ((k : ℝ)+1)*d i := by
    have ht : (i : ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k from hi)
    unfold d
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have h₁ := mul_le_mul_of_nonneg_left (H.phi_g i) H.ht
  unfold q
  unfold phi at h₁
  linarith only [H.mass, h₁, congrArg (fun r : ℝ => r*d i) H.mass,
    mul_le_mul_of_nonneg_left hm H.hp]

theorem euler_error (H : Kernel p t k g b) (hk : 1 ≤ k) :
    0 ≤ (k : ℝ)*p*accum b k - ((k : ℝ)*b k - conv d b k) ∧
    (k : ℝ)*p*accum b k - ((k : ℝ)*b k - conv d b k) ≤
      p*(2+3*harm k)*accum b k := by
  have ha := H.acc_mono (by omega : k-1 ≤ k) le_rfl
  have he := conv_order H.q_sharp (fun i hi => H.nn i hi.le)
  rw [conv_sub, H.rec_b, conv_const _ b hk] at he
  constructor
  · exact sub_nonneg.mpr (he.trans (mul_le_mul_of_nonneg_left ha
      (mul_nonneg (Nat.cast_nonneg _) H.hp)))
  have hb : ((k : ℝ)+1)*b k ≤ accum b k := by
    rw [acc_prev b k hk]
    linarith only [H.b_mass hk]
  have hz : ((k : ℝ)+1)*conv d b k ≤ 2*harm k*accum b (k-1) := by
    have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hn := conv_nonneg (f := d) (g := b) (j := k)
      (fun i _ => (d_pos i).le) (fun i hi => H.nn i hi.le)
    linarith only [mul_le_mul_of_nonneg_right hp hn, H.db k hk le_rfl]
  have hx : p*(((k : ℝ)+1)*accum b k - ((k : ℝ)+1)*accum b (k-1)) ≤
      p*accum b k := by
    apply mul_le_mul_of_nonneg_left _ H.hp
    rw [← mul_sub, acc_prev b k hk, add_sub_cancel_left]
    rwa [← acc_prev b k hk]
  linarith only [H.euler_correction hk, hx, mul_le_mul_of_nonneg_left hz H.hp,
    mul_le_mul_of_nonneg_left ha (mul_nonneg H.hp (harm_nonneg k)),
    mul_nonneg H.hp (H.acc_pos k le_rfl).le]

theorem transfer_top (H : Kernel p t k g b)
    (hu : ∀ i, u i = v b i + p*conv d u i) (i : ℕ) (hi : i ≤ k) :
    t*u i ≤ v b i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he : t*conv d u i ≤ harm k*v b i := by
      rw [← conv_rscale]
      apply (conv_harm (t := v b i) (fun j hj =>
        (ih j hj (by omega)).trans (H.v_mono hj.le hi))).trans
      exact mul_le_mul_of_nonneg_right (harm_mono hi) (H.v_nn _ hi)
    have e : t+p*harm k ≤ 1 := by
      linarith [H.mass, H.hp, mul_le_mul_of_nonneg_left (harm_half k) H.hp,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) H.hp]
    rw [hu i]
    linarith only [mul_le_mul_of_nonneg_left he H.hp,
      mul_le_mul_of_nonneg_right e (H.v_nn i hi)]

theorem transfer_error (H : Kernel p t k g b)
    (hu : ∀ i, u i = v b i + p*conv d u i) :
    0 ≤ (1-(k : ℝ)*p)*t*(u k-v b k) ∧
    (1-(k : ℝ)*p)*t*(u k-v b k) ≤ p*(harm k)^2*accum b k := by
  have he : 0 ≤ 1-(k : ℝ)*p := by linarith [H.hp, H.mass, H.ht]
  have hn : 0 ≤ u k-v b k := by
    linarith only [H.next_bound hu, mul_nonneg H.hp (H.w_nn k le_rfl)]
  constructor
  · exact mul_nonneg (mul_nonneg he H.ht) hn
  have hv : t*conv d u k ≤ w b k := by
    rw [← conv_rscale]
    exact conv_rorder fun j hj => H.transfer_top hu j hj.le
  have hr : t*(u k-v b k) ≤ p*w b k := by
    rw [hu k]
    linarith only [mul_le_mul_of_nonneg_left hv H.hp]
  have hz := H.w_top.trans (mul_le_mul_of_nonneg_left
    (H.acc_mono (by omega : k-1 ≤ k) le_rfl) (sq_nonneg _))
  have hpk : 1-(k : ℝ)*p ≤ 1 := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) H.hp)
  linarith only [mul_le_mul_of_nonneg_right hpk (mul_nonneg H.ht hn), hr,
    mul_le_mul_of_nonneg_left hz H.hp]

end Kernel
end ForestPeak
