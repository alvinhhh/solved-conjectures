import PivotOrders
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace VoteScale
open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The distinguished voter pivots in every order if the others together
fall short of the quota and this voter alone reaches it. -/
theorem dictator (w : α → ℕ) (T : ℕ) (i : α)
    (hsmall : (∑ j ∈ univ.erase i, w j) < T) (hbig : T ≤ w i) :
    GLT.orderMean i (fun S => if T ≤ (∑ j ∈ S, w j) + w i ∧ (∑ j ∈ S, w j) < T
      then 1 else 0) = 1 := by
  trans GLT.orderMean i (fun _ => 1)
  · rw [GLT.order_mean, GLT.order_mean]
    apply sum_congr rfl
    intro S hS
    have hlt : (∑ j ∈ S, w j) < T :=
      lt_of_le_of_lt (sum_le_sum_of_subset (mem_powerset.mp hS)) hsmall
    rw [ite_eq_left ⟨by omega, hlt⟩]
  · have hn : ((Fintype.card α).factorial : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    rw [GLT.orderMean, sum_const, nsmul_eq_mul, mul_one,
      List.toFinset_card_of_nodup (List.nodup_permutations _ univ.nodup_toList),
      List.length_permutations, Finset.length_toList, card_univ, div_self hn]

def sharpWeight (k s : ℕ) (j : Fin k) : ℕ := if j.val = 0 then k*s else s

private theorem choose_size (c : ℚ) (hc : c < 2) :
    ∃ k : ℕ, 2 ≤ k ∧ c*k < 2*(k:ℚ)-1 := by
  let q : ℚ := 1 / (2-c)
  let k := q.num.toNat + 2
  have hk : 2 ≤ k := by unfold k; omega
  have hp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hq : q < k := by
    rw [← Rat.num_div_den q, div_lt_iff₀ (by linarith : (0:ℚ) < q.den)]
    have hn : (q.num:ℚ) < k := by
      exact_mod_cast (show q.num < (k:ℤ) by unfold k; omega)
    exact hn.trans_le (le_mul_of_one_le_right hp.le hd)
  refine ⟨k, hk, ?_⟩
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp hq
  linarith only [ht]

/-- Every fixed positive integer scale admits a game whose distinguished
voter's index exceeds c times its weight share, for each c below two. -/
theorem sharp_family (c : ℚ) (hc : c < 2) (s : ℕ) (hs : 0 < s) :
    ∃ (k : ℕ) (i : Fin k), 2 ≤ k ∧ i.val = 0 ∧
      (∑ j, sharpWeight k s j) = (2*k-1)*s ∧
      c*((k:ℚ)*s)/((2*(k:ℚ)-1)*s) <
        GLT.orderMean i (fun S => if k*s ≤ (∑ j ∈ S, sharpWeight k s j) + sharpWeight k s i ∧
          (∑ j ∈ S, sharpWeight k s j) < k*s then 1 else 0) := by
  obtain ⟨k, hk, hc'⟩ := choose_size c hc
  let i : Fin k := ⟨0, by omega⟩
  have hi : sharpWeight k s i = k*s := by simp [sharpWeight, i]
  have hsum : (∑ j ∈ univ.erase i, sharpWeight k s j) = (k-1)*s := by
    trans ∑ _j ∈ univ.erase i, s
    · apply sum_congr rfl
      intro j hj
      have h : j.val ≠ 0 := fun he => (mem_erase.mp hj).1 (Fin.ext he)
      exact ite_eq_right h
    · rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  refine ⟨k, i, hk, rfl, ?_, ?_⟩
  · rw [← sum_erase_add _ _ (mem_univ i), hsum, hi, ← Nat.add_mul,
      show k-1+k = 2*k-1 by omega]
  · have hsmall : (∑ j ∈ univ.erase i, sharpWeight k s j) < k*s := by
      rw [hsum]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hs
    have hk' : (2:ℚ) ≤ k := by exact_mod_cast hk
    have hden : (0:ℚ) < 2*(k:ℚ)-1 := by linarith
    rw [dictator (sharpWeight k s) (k*s) i hsmall hi.ge, div_lt_iff₀ (by positivity),
      one_mul, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hc' (by positivity)

end VoteScale

#print axioms VoteScale.dictator
#print axioms VoteScale.sharp_family
