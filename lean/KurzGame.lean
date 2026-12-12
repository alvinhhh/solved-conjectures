import KurzRaw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Kurz
open Finset

abbrev Voter (m : ℕ) := Fin m ⊕ Fin m

/-- The two weights differ by two and the quota is half the total weight. -/
def weight (m : ℕ) : Voter m → ℕ
  | .inl _ => 2*m+1
  | .inr _ => 2*m-1

def quota (m : ℕ) := 2*m^2

theorem card_voters (m : ℕ) : Fintype.card (Voter m) = 2*m := by
  simp [Voter, two_mul]

theorem total_weight (m : ℕ) (hp : 0 < m) : ∑ i, weight m i = 4*m^2 := by
  rw [Fintype.sum_sum_type]
  simp only [weight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have h : 2*m-1+1 = 2*m := by omega
  nlinarith only [congrArg (m * ·) h]

private theorem score (m : ℕ) (S : Finset (Voter m)) :
    (∑ j ∈ S, weight m j) = S.toLeft.card * (2*m+1) + S.toRight.card * (2*m-1) := by
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp only [weight, sum_const, nsmul_eq_mul, Nat.cast_id]

private theorem threshold (m h l : ℕ) (hp : 0 < m) :
    quota m ≤ h*(2*m+1) + l*(2*m-1) ↔ m < h+l ∨ (m = h+l ∧ l ≤ h) := by
  have he : 2*m-1+1 = 2*m := by omega
  have hscore : h*(2*m+1)+l*(2*m-1)+l = (h+l)*(2*m)+h := by
    nlinarith only [congrArg (l * ·) he]
  unfold quota
  rcases lt_trichotomy (h+l) m with hlt|heq|hgt
  · have hm := Nat.mul_le_mul_right (2*m) (show h+l+1 ≤ m by omega)
    have : h*(2*m+1)+l*(2*m-1) < 2*m^2 := by nlinarith only [hm, hscore, hlt]
    omega
  · rw [heq] at hscore
    have : h*(2*m+1)+l*(2*m-1)+l = 2*m^2+h := by nlinarith only [hscore]
    omega
  · have hm := Nat.mul_le_mul_right (2*m-1) (show m+1 ≤ h+l by omega)
    have hh := Nat.mul_le_mul_left h (show 2*m-1 ≤ 2*m+1 by omega)
    have : 2*m^2 ≤ h*(2*m+1)+l*(2*m-1) := by
      nlinarith only [hm, hh, congrArg ((m+1) * ·) he, hp]
    omega

theorem swing_levels (m : ℕ) (hp : 0 < m) (i : Voter m) (S : Finset (Voter m))
    (_hi : i ∉ S) (hw : quota m ≤ (∑ a ∈ S, weight m a) + weight m i)
    (hl : (∑ a ∈ S, weight m a) < quota m) : S.card = m-1 ∨ S.card = m := by
  rw [score] at hl hw
  have hm := (threshold m S.toLeft.card S.toRight.card hp).not.mp (not_le.mpr hl)
  have hs := card_toLeft_add_card_toRight (u := S)
  cases i with
  | inl a =>
    change _ ≤ _ + (2*m+1) at hw
    have hh : quota m ≤ (S.toLeft.card+1)*(2*m+1)+S.toRight.card*(2*m-1) := by
      rw [add_mul, one_mul]; omega
    have := (threshold _ _ _ hp).mp hh
    omega
  | inr a =>
    change _ ≤ _ + (2*m-1) at hw
    have hh : quota m ≤ S.toLeft.card*(2*m+1)+(S.toRight.card+1)*(2*m-1) := by
      rw [add_mul, one_mul]; omega
    have := (threshold _ _ _ hp).mp hh
    omega

theorem separates (k m : ℕ) (hm : m = 2*k+1) (a : Fin m) (S : Finset (Voter m)) :
    ((∑ j ∈ S, weight m j) + weight m (.inr a) < quota m ∧
     quota m ≤ (∑ j ∈ S, weight m j) + weight m (.inl a)) ↔
    S.toLeft.card = k ∧ S.toRight.card = k := by
  have hp : 0 < m := by omega
  rw [score]
  have h₁ := threshold m S.toLeft.card (S.toRight.card+1) hp
  have h₂ := threshold m (S.toLeft.card+1) S.toRight.card hp
  rw [add_mul, one_mul] at h₁ h₂
  simp only [weight]
  omega

#print axioms card_voters
#print axioms total_weight
#print axioms swing_levels
#print axioms separates
end Kurz
