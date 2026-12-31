import RecordKernel

/-! The logarithmic derivative of the reduced coefficient series.
Here p = 1/n and t = (n-k-1)/n. No positivity of the desired
record-count sequence or of the auxiliary coefficients is assumed. -/
noncomputable section
open Finset
namespace ForestPeak

def phi (i : ℕ) : ℝ := 1 - d i

theorem phi_mono : Monotone phi := fun _ _ h => sub_le_sub_left (d_decr h) 1

theorem phi_pos (i : ℕ) : 0 < phi i := by
  unfold phi
  linarith [d_half i]

theorem phi_le (i : ℕ) : phi i ≤ 1 := sub_le_self _ (d_pos i).le

theorem phi_diff (i : ℕ) :
    diff phi i = 1 / (((i : ℝ)+1)*((i : ℝ)+2)) := by
  cases i with
  | zero => norm_num [phi,d,diff]
  | succ i =>
    rw [diff, phi, phi, d, d, Nat.cast_succ]
    field_simp
    ring

theorem phi_diff_nonneg (i : ℕ) : 0 ≤ diff phi i := by
  rw [phi_diff]
  positivity

theorem phi_diff_decr : Antitone (diff phi) := by
  intro i j h
  rw [phi_diff, phi_diff]
  have hc : (i : ℝ) ≤ j := by exact_mod_cast h
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem phi_diff_sum (j : ℕ) : (∑ i ∈ range j, diff phi i) ≤ 1 := by
  cases j with
  | zero => simp
  | succ j =>
    have h : (∑ i ∈ range (j+1), diff phi i) = phi j := by
      induction j with
      | zero => simp [diff]
      | succ j ih => rw [sum_range_succ, ih, diff]; ring
    rw [h]
    exact phi_le j

structure Kernel (p t : ℝ) (k : ℕ) (g b : Seq) : Prop where
  hp : 0 ≤ p
  ht : 0 ≤ t
  mass : t + ((k : ℝ)+1)*p = 1
  geom : ∀ i, g i = phi i + p * conv d g i
  head : b 0 = 1
  law : ∀ j : ℕ, (j : ℝ) * b j = conv (fun i => 1 - t * g i) b j

def q (t : ℝ) (g : Seq) (i : ℕ) : ℝ := 1 - t * g i

variable {p t : ℝ} {k : ℕ} {g b : Seq}

namespace Kernel

theorem diff_g (H : Kernel p t k g b) (j : ℕ) :
    diff phi j ≤ diff g j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [diff, H.geom 0]
    | succ j =>
      rw [diff, diff, H.geom (j+1), H.geom j]
      have a : 0 ≤ conv d (diff g) (j+1) :=
        conv_nonneg (fun i _ => (d_pos i).le)
          (fun i hi => (phi_diff_nonneg i).trans (ih i hi))
      rw [conv_diff] at a
      linarith [mul_nonneg H.hp a]

theorem g_mono (H : Kernel p t k g b) : Monotone g := by
  apply monotone_nat_of_le_succ
  intro j
  have h := le_trans (phi_diff_nonneg (j+1)) (H.diff_g (j+1))
  rwa [diff, sub_nonneg] at h

theorem g_nonneg (H : Kernel p t k g b) (i : ℕ) : 0 ≤ g i :=
  (le_trans (phi_diff_nonneg 0) (H.diff_g 0)).trans (H.g_mono (Nat.zero_le i))

theorem phi_g (H : Kernel p t k g b) (i : ℕ) : phi i ≤ g i := by
  rw [H.geom i]
  exact le_add_of_nonneg_right (mul_nonneg H.hp (conv_nonneg
    (fun j _ => (d_pos j).le) (fun j _ => H.g_nonneg j)))

theorem q_upper (H : Kernel p t k g b) (i : ℕ) :
    q t g i ≤ d i + ((k : ℝ)+1)*p := by
  have a := mul_le_mul_of_nonneg_left (H.phi_g i) H.ht
  have c := mul_nonneg (show 0 ≤ ((k : ℝ)+1)*p from
    mul_nonneg (by positivity) H.hp) (d_pos i).le
  unfold q
  unfold phi at a
  linarith [H.mass, congrArg (fun r : ℝ => r * d i) H.mass]

theorem q_lower (H : Kernel p t k g b) (i : ℕ) (hi : i < k) :
    d i ≤ q t g i := by
  suffices v : t * g i ≤ phi i by unfold phi at v; unfold q; linarith
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e : t * conv d g i = conv d (fun j => t * g j) i := by
      unfold conv
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have a := conv_harm (g := fun j => t * g j) (j := i) (t := phi i)
      fun j hj => (ih j (by omega) (by omega)).trans (phi_mono hj.le)
    rw [← e] at a
    have hsum : harm i ≤ (k : ℝ) + 1 := by
      have : (i : ℝ) < k := by exact_mod_cast hi
      linarith [harm_half i]
    have c := mul_le_mul_of_nonneg_right hsum (phi_pos i).le
    rw [H.geom i]
    linarith [mul_le_mul_of_nonneg_left (a.trans c) H.hp,
      congrArg (fun r : ℝ => r * phi i) H.mass]

theorem q_decr (H : Kernel p t k g b) : Antitone (q t g) :=
  fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left (H.g_mono h) H.ht) 1

theorem q_drop (H : Kernel p t k g b) (i : ℕ) :
    diff (fun j => q t g j - d j) i ≤ ((k : ℝ)+1)*p * diff phi i := by
  have a := mul_le_mul_of_nonneg_left (H.diff_g i) H.ht
  have c := congrArg (fun r : ℝ => r * diff phi i) H.mass
  cases i <;> simp only [diff, q, phi] at a c ⊢ <;> linarith

end Kernel
end ForestPeak
