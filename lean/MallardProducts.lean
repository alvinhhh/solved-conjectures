import MallardIrreducible
import Mathlib.Data.Nat.GCD.BigOperators

namespace Mallard
open Finset
variable {n : ℕ}

def product (q : Vec n) := ∏ i, q i
def complement (q : Vec n) (i : Fin n) := ∏ j ∈ univ.erase i, q j
def extra (q : Vec n) := (n-1)*product q - ∑ i, complement q i

private theorem parity {q : Vec n} (ho : ∀ i, q i % 2 = 1) (s : Finset (Fin n)) :
    Nat.ModEq 2 (∏ i ∈ s, q i) 1 ∧ Nat.ModEq 2 (∑ i ∈ s, q i) s.card := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi]
    have h : Nat.ModEq 2 (q i) 1 := ho i
    exact ⟨by simpa using h.mul ih.1,by simpa [add_comm] using h.add ih.2⟩

theorem product_base (q : Vec n) (hn : 3 ≤ n) (hl : ∀ i, 3 ≤ q i)
    (ho : ∀ i, q i % 2 = 1) (hc : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j)) :
    Base q (complement q) (product q) (extra q) := by
  have hq (i : Fin n) : complement q i * q i = product q :=
    prod_erase_mul univ q (mem_univ i)
  have he (i : Fin n) : complement q i % 2 = 1 := (parity ho (univ.erase i)).1
  have hs (i : Fin n) : 0 < complement q i := by have := he i;omega
  have hp : product q % 2 = 1 := (parity ho univ).1
  have hh : (∑ i, complement q i) % 2 = n%2 := by
    have h := (parity he univ).2
    simpa [Nat.ModEq] using h
  have hsum : (∑ i, complement q i)*3 ≤ n*product q := by
    rw [Finset.sum_mul]
    have h := sum_le_sum (s := univ) (fun i _ =>
      (Nat.mul_le_mul_left (complement q i) (hl i)).trans_eq (hq i))
    simpa using h
  have hprod : product q * 3 ≤ n*product q := by
    simpa [mul_comm] using Nat.mul_le_mul_left (product q) hn
  have head : (n-1)*product q + product q = n*product q := by
    rw [← Nat.succ_mul,show (n-1).succ = n by omega]
  have f : extra q + (∑ i, complement q i) + product q = n*product q := by
    unfold extra; omega
  refine ⟨hn,hl,hs,hq,?_,?_,f,?_⟩
  · intro i
    exact Nat.Coprime.prod_right fun j hj => hc i j (mem_erase.mp hj).1.symm
  · intro i j ne
    exact dvd_prod_of_mem q (mem_erase.mpr ⟨ne,mem_univ i⟩)
  · have eq : n*product q % 2 = n%2 := by rw [Nat.mul_mod,hp];simp
    exact ⟨extra q/2,by omega⟩

/-- Any ordering of pairwise coprime odd factors works. The corner c is arbitrary. -/
theorem mallard (q : Vec n) (hn : 3 ≤ n) (hl : ∀ i, 3 ≤ q i)
    (ho : ∀ i, q i % 2 = 1) (hc : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j))
    (c : Fin n) :
    Presents (complement q) (extra q) (trades q c) ∧ Minimal (trades q c) :=
  presentation (product_base q hn hl ho hc) c

end Mallard
