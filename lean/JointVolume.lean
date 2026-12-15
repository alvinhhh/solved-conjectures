import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

namespace JointCode
open Finset
variable {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]

def ball (x : I → Q) (r : ℕ) := univ.filter fun z => hammingDist x z ≤ r

def volume (q n r : ℕ) := ∑ j ∈ range (r+1), n.choose j * (q-1)^j

private def supp (x z : I → Q) := univ.filter fun i => x i ≠ z i

private theorem exact_support (x : I → Q) (S : Finset I) :
    (univ.filter fun z => supp x z = S).card = (Fintype.card Q - 1)^S.card := by
  let T : I → Finset Q := fun i => if i ∈ S then univ.erase (x i) else {x i}
  have h : (univ.filter fun z => supp x z = S) = Fintype.piFinset T := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      by_cases hi : x i = z i <;> simp [T, supp, Ne.symm, *]
    · intro hz
      ext i
      specialize hz i
      by_cases hi : i ∈ S <;> simp [supp, T, hi, eq_comm] at hz ⊢ <;> exact hz
  rw [h, Fintype.card_piFinset]
  have ht (i : I) : (T i).card = if i ∈ S then Fintype.card Q - 1 else 1 := by
    by_cases hi : i ∈ S <;> simp [hi, T, card_erase_of_mem]
  simp_rw [ht]
  rw [prod_ite_mem_eq S (fun _ => Fintype.card Q - 1), prod_const]

theorem shell_count (x : I → Q) (j : ℕ) :
    (univ.filter fun z => hammingDist x z = j).card =
      (Fintype.card I).choose j * (Fintype.card Q - 1)^j := by
  have hm : ∀ z ∈ (univ.filter fun z => hammingDist x z = j),
      supp x z ∈ powersetCard j univ := by
    intro z hz
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hz).2⟩
  rw [card_eq_sum_card_fiberwise (f := supp x) (t := powersetCard j univ) hm]
  conv => rhs; lhs; rw [← card_univ, ← card_powersetCard]
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  have hc := (mem_powersetCard.mp hS).2
  rw [← hc, ← exact_support x S]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact and_iff_right_of_imp fun e => (congrArg Finset.card e).trans rfl

theorem ball_count (x : I → Q) (r : ℕ) :
    (ball x r).card = volume (Fintype.card Q) (Fintype.card I) r := by
  have hm : ∀ z ∈ ball x r, hammingDist x z ∈ range (r+1) :=
    fun z hz => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hz).2)
  rw [card_eq_sum_card_fiberwise (f := hammingDist x) (t := range (r+1)) hm, volume]
  refine sum_congr rfl fun j hj => ?_
  rw [← shell_count x j]
  congr 1
  ext z
  simp only [ball, mem_filter, mem_univ, true_and]
  exact and_iff_right_of_imp fun e => e.le.trans (Nat.le_of_lt_succ (mem_range.mp hj))

end JointCode

#print axioms JointCode.ball
#print axioms JointCode.volume
#print axioms JointCode.shell_count
#print axioms JointCode.ball_count
