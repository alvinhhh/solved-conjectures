import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-! The deficit from the maximum displacement of each row detects pinned entries. -/
namespace LatinPin

variable {n : ℕ}

/-- Every row and every column uses each symbol exactly once. -/
def Latin (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ (∀ j, Function.Bijective (fun i => L i j))

/-- A transversal, specified by its chosen column in each row. -/
def Transversal (L : Fin n → Fin n → Fin n) (t : Fin n → Fin n) : Prop :=
  Function.Bijective t ∧ Function.Bijective (fun i => L i (t i))

/-- A pinned cell lies in every transversal, and there is at least one. -/
def Pinned (L : Fin n → Fin n → Fin n) (p : Fin n × Fin n) : Prop :=
  (∃ t, Transversal L t) ∧ ∀ t, Transversal L t → t p.1 = p.2

theorem latin_of_inverses (L row col : Fin n → Fin n → Fin n)
    (h : ∀ i j, row i (L i j) = j ∧ col j (L i j) = i) : Latin L := by
  constructor
  · intro i
    have hl : Function.LeftInverse (row i) (L i) := fun j => (h i j).1
    exact hl.injective.bijective_of_finite
  · intro j
    have hl : Function.LeftInverse (col j) (fun i => L i j) := fun i => (h i j).2
    exact hl.injective.bijective_of_finite

theorem transversal_of_inverses (L : Fin n → Fin n → Fin n) (t u v : Fin n → Fin n)
    (h : ∀ i, u (t i) = i ∧ v (L i (t i)) = i) : Transversal L t := by
  have hu : Function.LeftInverse u t := fun i => (h i).1
  have hv : Function.LeftInverse v (fun i => L i (t i)) := fun i => (h i).2
  exact ⟨hu.injective.bijective_of_finite, hv.injective.bijective_of_finite⟩

/-- If each row can fall short by at most its width, the total width is
smaller than n and the row bounds sum to a multiple of n, every transversal
must attain the bound in each row. -/
theorem row_maximum (L : Fin n → Fin n → Fin n) (bound width : Fin n → ℕ)
    (loss wraps : Fin n → Fin n → ℕ)
    (eqn : ∀ i j, (L i j).val + loss i j + n * wraps i j = bound i + j.val)
    (le : ∀ i j, loss i j ≤ width i)
    (total : (∑ i, bound i) % n = 0) (narrow : (∑ i, width i) < n)
    (t : Fin n → Fin n) (ht : Transversal L t) (i : Fin n) :
    loss i (t i) = 0 := by
  have summed := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => eqn r (t r))
  have col := Fintype.sum_bijective t ht.1 (fun r => (t r).val) Fin.val (fun _ => rfl)
  have sym := Fintype.sum_bijective (fun r => L r (t r)) ht.2
    (fun r => (L r (t r)).val) Fin.val (fun _ => rfl)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, col, sym] at summed
  have ident : (∑ r, loss r (t r)) + n * (∑ r, wraps r (t r)) = ∑ r, bound r := by omega
  have small : (∑ r, loss r (t r)) < n :=
    lt_of_le_of_lt (Finset.sum_le_sum fun r _ => le r (t r)) narrow
  rw [← ident, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small] at total
  have one : loss i (t i) ≤ ∑ r, loss r (t r) :=
    Finset.single_le_sum (f := fun r => loss r (t r)) (fun r _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Nat.eq_zero_of_le_zero (one.trans total.le)

end LatinPin

#print axioms LatinPin.latin_of_inverses
#print axioms LatinPin.transversal_of_inverses
#print axioms LatinPin.row_maximum
