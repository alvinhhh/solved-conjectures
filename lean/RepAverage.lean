import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace MinRep

private theorem topWeights {n : ℕ} (w : Fin n → ℕ) (k : ℕ) (h : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ Sᶜ, w j ≤ w i := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨S, hS, hcut⟩ := ih (Nat.le_of_succ_le h)
    have hne : Sᶜ.Nonempty := by
      rw [← card_pos, card_compl, Fintype.card_fin, hS]
      exact Nat.sub_pos_of_lt h
    obtain ⟨a, ha, hmax⟩ := exists_max_image Sᶜ w hne
    refine ⟨insert a S, by rw [card_insert_of_notMem (mem_compl.mp ha), hS], ?_⟩
    intro i hi j hj
    have hj' : j ∈ Sᶜ := mem_compl.mpr fun hjS =>
      mem_compl.mp hj (mem_insert_of_mem hjS)
    rcases mem_insert.mp hi with rfl | hi
    · exact hmax j hj'
    · exact hcut i hi j hj'

theorem heaviest {n : ℕ} (w : Fin n → ℕ) (k : ℕ) (hk : 0 < k) (hn : k < n) :
    ∃ S : Finset (Fin n), S.card = k ∧ k * (∑ i, w i) ≤ n * (∑ i ∈ S, w i) ∧
      (k * (∑ i, w i) = n * (∑ i ∈ S, w i) → ∀ i j, w i = w j) := by
  obtain ⟨S, hS, hcut⟩ := topWeights w k hn.le
  have hrow : ∀ i ∈ S, (∑ j ∈ Sᶜ, w j) ≤ ∑ _j ∈ Sᶜ, w i :=
    fun i hi => sum_le_sum (hcut i hi)
  have hbound := sum_le_sum hrow
  have heq := (sum_eq_sum_iff_of_le hrow).mp
  simp only [sum_const, Nat.nsmul_eq_mul, hS, ← mul_sum] at hbound heq
  have hsize : k + Sᶜ.card = n := by rw [← hS, card_add_card_compl, Fintype.card_fin]
  have htotal : n * (∑ i ∈ S, w i) =
      k * (∑ i ∈ S, w i) + Sᶜ.card * (∑ i ∈ S, w i) := by
    rw [← Nat.add_mul, hsize]
  refine ⟨S, hS, ?_⟩
  rw [← sum_add_sum_compl S w, Nat.mul_add, htotal]
  refine ⟨Nat.add_le_add_left hbound _, fun h => ?_⟩
  have hcross : ∀ i ∈ S, ∀ j ∈ Sᶜ, w j = w i := by
    intro i hi
    apply (sum_eq_sum_iff_of_le (hcut i hi)).mp
    rw [sum_const, Nat.nsmul_eq_mul]
    exact heq (Nat.add_left_cancel h) i hi
  obtain ⟨a, ha⟩ := card_pos.mp (hS.symm ▸ hk : 0 < S.card)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < Sᶜ.card by omega)
  have hall (i : Fin n) : w i = w a := by
    by_cases hi : i ∈ S
    · exact (hcross i hi b hb).symm.trans (hcross a ha b hb)
    · exact hcross a ha i (mem_compl.mpr hi)
  exact fun i j => (hall i).trans (hall j).symm

theorem lightest {n : ℕ} (w : Fin n → ℕ) (k : ℕ) (hk : 0 < k) (hn : k < n) :
    ∃ S : Finset (Fin n), S.card = k ∧ n * (∑ i ∈ S, w i) ≤ k * (∑ i, w i) := by
  obtain ⟨S, hS, hle, _⟩ := heaviest w (n - k) (Nat.sub_pos_of_lt hn)
    (Nat.sub_lt (hk.trans hn) hk)
  refine ⟨Sᶜ, by rw [card_compl, Fintype.card_fin, hS, Nat.sub_sub_self hn.le], ?_⟩
  have htotal : (n - k) * (∑ i, w i) + k * (∑ i, w i) =
      n * (∑ i ∈ S, w i) + n * (∑ i ∈ Sᶜ, w i) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hn.le, ← Nat.mul_add, sum_add_sum_compl]
  omega

end MinRep

#print axioms MinRep.heaviest
#print axioms MinRep.lightest
