import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open Finset
namespace TernaryWitness

variable {G K : Type*} [AddCommGroup G] [DecidableEq G]

def cross (B C : Finset G) (v : G) : ℕ :=
  (B.filter fun x => x + v ∈ C).card

def nB (B : Finset G) (v : G) : ℕ :=
  (B.filter fun x => x + v ∈ B).card

def triples (A B : Finset G) : ℕ := ∑ v ∈ A, nB B v

@[simp] theorem cross_empty (B : Finset G) (v : G) : cross B ∅ v = 0 := by
  simp [cross]

@[simp] theorem empty_cross (B : Finset G) (v : G) : cross ∅ B v = 0 := by
  simp [cross]

variable [Fintype G]

@[simp] theorem cross_univ (B : Finset G) (v : G) : cross B univ v = B.card := by
  simp [cross]

omit [AddCommGroup G] in
private theorem translate_sum (B : Finset G) (e : Equiv.Perm G) :
    (∑ x : G, if e x ∈ B then 1 else 0) = B.card := by
  rw [Equiv.sum_comp e (fun x => if x ∈ B then (1 : ℕ) else 0),
    sum_ite_mem]
  simp

@[simp] theorem univ_cross (B : Finset G) (v : G) : cross univ B v = B.card := by
  rw [cross, card_filter]
  exact translate_sum B (Equiv.addRight v)

theorem total (B : Finset G) : ∑ v, nB B v = B.card ^ 2 := by
  simp only [nB, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ B, B.card := sum_congr rfl fun x _ => translate_sum B (Equiv.addLeft x)
    _ = _ := by simp [sq]

variable [Fintype K]

def slices (S : K → Finset G) : Finset (K × G) :=
  univ.filter fun x => x.2 ∈ S x.1

omit [AddCommGroup G] in
@[simp] theorem mem_slices (S : K → Finset G) (x : K × G) :
    x ∈ slices S ↔ x.2 ∈ S x.1 := by simp [slices]

omit [AddCommGroup G] in
theorem card_slices (S : K → Finset G) : (slices S).card = ∑ k, (S k).card := by
  rw [slices, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun k _ => translate_sum (S k) (Equiv.refl G)

theorem count_slices [AddCommGroup K] [DecidableEq K] (S : K → Finset G) (a : K) (v : G) :
    nB (slices S) (a,v) = ∑ k, cross (S k) (S (k+a)) v := by
  rw [nB, card_filter]
  simp only [mem_slices, Prod.fst_add, Prod.snd_add]
  rw [slices, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  rw [cross, card_filter, sum_ite_mem univ (S k) (fun y => if y + v ∈ S (k+a) then (1 : ℕ) else 0)]
  simp

end TernaryWitness
