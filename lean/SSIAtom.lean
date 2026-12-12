import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace SSI

private noncomputable def b (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

private theorem b_pos (n : ℕ) : 0 < b n := by
  unfold b
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

private theorem recurrence (n : ℕ) :
    (2 * ((n : ℝ) + 1)) * b (n+1) = (2 * (n : ℝ) + 1) * b n := by
  have h : ((n : ℝ) + 1) * ((n+1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold b
  rw [pow_succ]
  field_simp
  linarith only [h]

private theorem b_antitone : Antitone b := by
  apply antitone_nat_of_succ_le
  intro n
  apply le_of_mul_le_mul_left _ (show 0 < 2 * ((n : ℝ) + 1) by positivity)
  rw [recurrence]
  exact mul_le_mul_of_nonneg_right (by linarith) (b_pos n).le

private theorem lower (n : ℕ) (hn : 1 ≤ n) : 1 ≤ 4 * (n : ℝ) * b n^2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Nat.centralBinom 1 = 2 := by decide
    norm_num [b, h]
  | succ n _ ih =>
    rw [Nat.cast_succ]
    have hp : 0 < (n : ℝ) + 1 := by positivity
    apply le_of_mul_le_mul_left _ hp
    have hs := congrArg (fun x : ℝ => x^2) (recurrence n)
    linarith only [hs, mul_le_mul_of_nonneg_left ih hp.le, sq_nonneg (b n)]

/-- Count balanced selections by first fixing the two classes or the selected set. -/
private theorem balanced_count (a k : ℕ) (hk : k ≤ a) :
    a.centralBinom * (a.choose k)^2 =
      (2*a).choose (2*k) * (k.centralBinom * (a-k).centralBinom) := by
  unfold Nat.centralBinom
  rw [sq, ← mul_assoc, Nat.choose_mul hk, mul_assoc,
    Nat.choose_symm_of_eq_add (show 2*a-k = a-k+a by omega), Nat.choose_mul hk,
    show 2*a-k-k = 2*(a-k) by omega, ← mul_assoc, ← mul_assoc,
    Nat.choose_mul (show k ≤ 2*k by omega), show 2*k-k = k by omega]

private theorem balanced_bound (a k : ℕ) (hk : k ≤ a) :
    b k ≤ (a.choose k : ℝ)^2 / ((2*a).choose (2*k) : ℝ) := by
  have hd : 0 < ((2*a).choose (2*k) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2*k ≤ 2*a by omega)
  have he : b a * (a.choose k : ℝ)^2 = ((2*a).choose (2*k) : ℝ) * (b k * b (a-k)) := by
    unfold b
    rw [div_mul_eq_mul_div, div_mul_div_comm, ← mul_div_assoc, ← pow_add,
      Nat.add_sub_of_le hk]
    congr 1
    exact_mod_cast balanced_count a k hk
  apply (le_div_iff₀ hd).mpr
  apply le_of_mul_le_mul_left _ (b_pos a)
  rw [he]
  calc
    _ = ((2*a).choose (2*k) : ℝ) * (b k * b a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (b_antitone (Nat.sub_le a k)) (b_pos k).le) hd.le

/-- At least a quarter of the selections avoid a given label. -/
private theorem drop_one (n j : ℕ) (hn : 0 < n) (h : 4*j ≤ 3*n) :
    n.choose j ≤ 4 * (n-1).choose j := by
  cases n with
  | zero => omega
  | succ n =>
    change (n+1).choose j ≤ 4 * n.choose j
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
    rw [mul_assoc, Nat.choose_mul_succ_eq, mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)

theorem pair_probability (m k : ℕ) (hl : 4 ≤ k) (hn : 3*k ≤ 2*m) :
    ∃ p : ℝ, 0 < p ∧ 1 ≤ 4 * (k : ℝ) * p^2 ∧
      p / (16 * (2 * (m : ℝ)+1)) ≤ (Nat.choose (m-1) k : ℝ)^2 /
        ((2 * (m : ℝ)+1) * (Nat.choose (2*m) (2*k) : ℝ)) := by
  have hp := balanced_bound (m-1) k (by omega)
  refine ⟨_, (b_pos k).trans_le hp, (lower k (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b_pos k).le hp 2) (by positivity)), ?_⟩
  have h₁ := drop_one (2*m) (2*k) (by omega) (by omega)
  have h₂ := drop_one (2*m-1) (2*k) (by omega) (by omega)
  rw [show 2*m-1-1 = 2*(m-1) by omega] at h₂
  have hc : ((2*m).choose (2*k) : ℝ) ≤ 16 * ((2*(m-1)).choose (2*k) : ℝ) := by
    exact_mod_cast (show (2*m).choose (2*k) ≤ 16 * (2*(m-1)).choose (2*k) by omega)
  have hd : 0 < ((2*m).choose (2*k) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2*k ≤ 2*m by omega)
  rw [div_div]
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  calc
    _ ≤ (2 * (m : ℝ)+1) * (16 * ((2*(m-1)).choose (2*k) : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring


end SSI

#print axioms SSI.pair_probability
