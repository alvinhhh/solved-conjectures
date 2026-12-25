import CombWords
import CombCounts
import CombArrange
import Mathlib.Data.Nat.Choose.Factorization

/-! The cost of the permutation and the remaining ternary positions. -/
namespace CombModel

theorem strip_prod (l : List ℕ) : (strip l).prod = ordCompl[3] (l.prod) := by
  induction l with
  | nil => simp [strip]
  | cons a l ih =>
    unfold strip at *
    rw [List.map_cons, List.prod_cons, List.prod_cons, Nat.ordCompl_mul, ih]

theorem strip_hits {d : ℕ} (hd : ¬ 3 ∣ d) (l : List ℕ) :
    hits d (strip l) = hits d l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have eq : d ∣ ordCompl[3] a ↔ d ∣ a :=
      ⟨fun h => h.trans (Nat.ordCompl_dvd a 3), fun h => Nat.dvd_ordCompl_of_dvd_not_dvd h hd⟩
    unfold strip at *
    rw [List.map_cons, hits, hits, ih]
    simp only [eq]

theorem no_threes {d : ℕ} (hd : 3 ∣ d) (m : ℕ) :
    hits d (strip (steps m)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ht : ¬ d ∣ ordCompl[3] (m+1) :=
      fun h => Nat.not_dvd_ordCompl Nat.prime_three (Nat.succ_ne_zero m) (hd.trans h)
    unfold strip at *
    rw [steps, List.map_cons, hits, ite_eq_right ht, ih]

theorem strip_supply (n d : ℕ) (hd : 0 < d) :
    hits d (strip (steps (2*n))) ≤ hits d (strip (slots n n)) := by
  by_cases h : 3 ∣ d
  · rw [no_threes h]; exact Nat.zero_le _
  · rw [strip_hits h, strip_hits h]
    exact slots_supply (Or.inr h) hd

theorem quotient_size (n : ℕ) :
    (bases n).prod * ordCompl[3] (Nat.factorial (2*n)) = ordCompl[3] ((slots n n).prod) := by
  have h := chain_quotient (strip (slots n n)) (strip (steps (2*n)))
    (by rw [strip_prod]; exact Nat.ordCompl_pos 3 (slots_positive n n).ne')
    (by rw [strip_prod, steps_product]; exact Nat.ordCompl_pos 3 (Nat.factorial_ne_zero _))
    (by simp [strip, slots_length, steps_length]) (strip_supply n)
  rw [strip_prod, strip_prod, steps_product] at h
  exact h

theorem uncoloured_coprime (n : ℕ) : ¬ 3 ∣ (bases n).prod := by
  intro hd
  have h := dvd_mul_of_dvd_left hd (ordCompl[3] (Nat.factorial (2*n)))
  rw [quotient_size] at h
  exact Nat.not_dvd_ordCompl Nat.prime_three (slots_positive n n).ne' h

theorem budget (n : ℕ) : (Nat.factorial (2*n)).factorization 3 ≤ n := by
  have h := Nat.factorization_factorial_le_div_pred Nat.prime_three (2*n)
  omega

theorem tokens_enough {n : ℕ} (hn : ¬ 3 ∣ n) : n ≤ tokens n := by
  have he := chain_quotient (slots n n) (steps (2*n)) (slots_positive n n)
    (by rw [steps_product]; exact Nat.factorial_pos _)
    (by rw [steps_length, slots_length]) (fun _ => slots_supply (Or.inl hn))
  rw [steps_product] at he
  have h : Nat.factorial (2*n) ∣ (slots n n).prod := ⟨_, he.symm.trans (Nat.mul_comm _ _)⟩
  have ht := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (slots_positive n n).ne').mpr h 3
  unfold tokens
  omega

end CombModel

#print axioms CombModel.strip_prod
#print axioms CombModel.strip_hits
#print axioms CombModel.no_threes
#print axioms CombModel.strip_supply
#print axioms CombModel.quotient_size
#print axioms CombModel.uncoloured_coprime
#print axioms CombModel.budget
#print axioms CombModel.tokens_enough
