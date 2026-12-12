import PivotDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Card

namespace GLT
open Finset

/-- Sum of the Shapley–Shubik indices of the `m` unit voters. A predecessor
coalition consists of a set `S` of marked indices and `k` of the other units.
The pivot and those units can be chosen in `m * (m-1).choose k` ways. The two
factorials order the voters before and after the pivot independently. -/
def shapley (b : List ℕ) (m : ℕ) (T : ℤ) : ℚ :=
  ∑ S ∈ (univ : Finset (Fin b.length)).powerset, ∑ k ∈ range m,
    if (∑ x ∈ S, b.get x : ℕ) + (k:ℤ) + 1 = T then
      (m:ℚ) * (m-1).choose k * (k+S.card).factorial *
        (m-1-k+(b.length-S.card)).factorial / (m+b.length).factorial
    else 0

private theorem sum_mapped_subsets {α β : Type} (e : α ↪ β) (s : Finset α)
    (f : Finset β → ℚ) :
    (∑ S ∈ (s.map e).powerset, f S) = ∑ S ∈ s.powerset, f (S.map e) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    have h : e a ∉ s.map e := by simpa only [mem_map'] using ha
    rw [map_insert, sum_powerset_insert h, sum_powerset_insert ha,
      ih f, ih (fun S => f (insert (e a) S))]
    simp only [map_insert]

/-- The recursion indexes subsets by position, including distinct equal-weight voters. -/
theorem subs_eq_powerset (b : List ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    subs b f = ∑ S ∈ (univ : Finset (Fin b.length)).powerset,
      f S.card (b.length-S.card) (∑ x ∈ S, b.get x) := by
  induction b generalizing f with
  | nil => simp [subs]
  | cons a b ih =>
    let e : Fin b.length ↪ Fin (b.length+1) := ⟨Fin.succ, Fin.succ_injective _⟩
    have h0 (s : Finset (Fin b.length)) : 0 ∉ s.map e := by
      simp [e, mem_map]
    let g : Fin (b.length+1) → ℕ := (a :: b).get
    change _ = ∑ S ∈ (univ : Finset (Fin (b.length+1))).powerset,
      f S.card (b.length+1-S.card) (∑ x ∈ S, g x)
    have hall : (univ : Finset (Fin (b.length+1))) = insert 0 (univ.map e) := by
      exact (Fin.univ_succ _).trans (cons_eq_insert ..)
    rw [subs, ih, hall, sum_powerset_insert (h0 univ), sum_mapped_subsets,
      sum_mapped_subsets, ← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    have hc : S.card ≤ b.length := by simpa using S.card_le_univ
    have hs : ∑ x ∈ S.map e, g x = ∑ x ∈ S, b.get x := by
      rw [sum_map]
      rfl
    have hz : g 0 = a := rfl
    rw [sum_insert (h0 S), hs, hz, card_insert_of_notMem (h0 S), card_map,
      Nat.add_comm a, show b.length+1-S.card = b.length-S.card+1 by omega,
      show b.length+1-(S.card+1) = b.length-S.card by omega]

private theorem term_factorial (m i j k : ℕ) (hk : k < m) :
    term m i j ((k:ℤ)+1) =
      (m:ℚ) * (m-1).choose k * (k+i).factorial *
        (m-1-k+j).factorial / (m+(i+j)).factorial := by
  have hfac : (m:ℚ) * (m-1).choose k * k.factorial * (m-1-k).factorial =
      (m.factorial:ℚ) := by
    have h : m * (m-1).choose k * k.factorial * (m-1-k).factorial = m.factorial := by
      rw [mul_assoc m, mul_assoc m, Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m-1)]
      cases m with
      | zero => omega
      | succ n => exact (Nat.factorial_succ _).symm
    exact_mod_cast h
  have hpos : 0 < (k:ℤ)+1 ∧ (k:ℤ)+1 ≤ m := by omega
  have hden : 0 < (((m+1).ascFactorial (i+j)):ℚ) := by
    exact_mod_cast Nat.ascFactorial_pos m (i+j)
  have htot : 0 < ((m+(i+j)).factorial:ℚ) := by exact_mod_cast Nat.factorial_pos _
  rw [term, ite_eq_left hpos, show ((k:ℤ)+1).toNat = k+1 by omega,
    show ((m:ℤ)+1-(k+1)).toNat = (m-1-k)+1 by omega,
    div_eq_div_iff hden.ne' htot.ne', ← Nat.factorial_mul_ascFactorial k i,
    ← Nat.factorial_mul_ascFactorial (m-1-k) j, ← Nat.factorial_mul_ascFactorial m (i+j)]
  simp only [Nat.cast_mul]
  rw [← hfac]
  ring

private theorem term_sum (m i j w : ℕ) (T : ℤ) :
    term m i j (T-w) = ∑ k ∈ range m,
      if w + (k:ℤ) + 1 = T then (m:ℚ) * (m-1).choose k * (k+i).factorial *
        (m-1-k+j).factorial / (m+(i+j)).factorial else 0 := by
  by_cases h : 0 < T-w ∧ T-w ≤ m
  · let k := (T-w-1).toNat
    have hk : k < m := by dsimp [k]; omega
    have he : T-w = (k:ℤ)+1 := by dsimp [k]; omega
    rw [sum_eq_single_of_mem k (mem_range.mpr hk), ite_eq_left (by omega : w+(k:ℤ)+1=T),
      he, term_factorial m i j k hk]
    intro l _ hne
    simp [show ¬ w+(l:ℤ)+1 = T by omega]
  · rw [term, ite_eq_right h]
    symm
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    simp [show ¬ w+(k:ℤ)+1 = T by omega]

theorem score_eq_shapley (b : List ℕ) (m : ℕ) (T : ℤ) : score b m T = shapley b m T := by
  rw [score, subs_eq_powerset, shapley]
  apply sum_congr rfl
  intro S _
  have hc : S.card ≤ b.length := by simpa using S.card_le_univ
  rw [term_sum, Nat.add_sub_of_le hc]

end GLT

#print axioms GLT.subs_eq_powerset
#print axioms GLT.score_eq_shapley
