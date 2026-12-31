import ClawSwap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

namespace Graph

variable {V : Type*} {G : Graph V} {A F X Y : Finset V} {x y v a : V} {w : V → ℕ}

/-- Absence of an induced claw, specified by its center and three independent leaves. -/
def ClawFree (G : Graph V) : Prop :=
  ∀ v : V, ∀ D ⊆ G.N v, #D = 3 → G.Independent D → False

def contacts (G : Graph V) (v : V) (A : Finset V) : Finset V :=
  A.filter fun a ↦ a ∈ G.N v

theorem mem_contacts : a ∈ G.contacts v A ↔ a ∈ A ∧ a ∈ G.N v :=
  mem_filter

theorem ClawFree.cap (h : G.ClawFree) (ia : G.Independent A) (v : V) :
    #(G.contacts v A) ≤ 2 := by
  by_contra! large
  obtain ⟨D,ds,sz⟩ := exists_subset_card_eq
    (show 3 ≤ #(G.contacts v A) by omega)
  exact h v D (fun _ hx ↦ (mem_contacts.mp (ds hx)).2) sz
    (ia.shrink fun _ hx ↦ (mem_contacts.mp (ds hx)).1)

def edges (G : Graph V) (A Y : Finset V) : ℕ :=
  ∑ a ∈ A, #(G.contacts a Y)

theorem contacts_sum (G : Graph V) (v : V) (A : Finset V) :
    #(G.contacts v A) = ∑ a ∈ A, if a ∈ G.N v then 1 else 0 := by
  unfold contacts
  rw [sum_boole, Nat.cast_id]

theorem edges_comm (G : Graph V) (A Y : Finset V) :
    G.edges A Y = G.edges Y A := by
  simp only [edges,contacts_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun a _ ↦ ?_
  have h : y ∈ G.N a ↔ a ∈ G.N y := ⟨G.symm a y,G.symm y a⟩
  simp only [h]

theorem MinimalChange.two (f : G.MinimalChange w A X F) (ia : G.Independent A)
    (ax : A ⊆ X) (p : v ∈ F \ A)
    (lead : #A = #F → ∀ z ∈ A, z ∉ F → w z < w v)
    (ha : a ∈ G.touch A ((F \ A).erase v)) :
    2 ≤ #(G.contacts a (F \ A)) := by
  obtain ⟨aa,y,hy,ya⟩ := mem_touch.mp ha
  have yf := (mem_sdiff.mp (mem_of_mem_erase hy)).1
  have af : a ∉ F := fun h ↦ f.independent a h y yf ya
  have cy := mem_contacts.mpr ⟨mem_of_mem_erase hy,ya⟩
  by_contra! small
  apply f.swap ax p lead hy aa af
  apply (f.independent.shrink (erase_subset y F)).extend
  intro z hz za
  obtain ⟨zy,zf⟩ := mem_erase.mp hz
  have na : z ∉ A := fun h ↦ ia a aa z h za
  have cz : z ∈ G.contacts a (F \ A) := mem_contacts.mpr ⟨mem_sdiff.mpr ⟨zf,na⟩,za⟩
  exact small.not_ge (Finset.one_lt_card.mpr ⟨z,cz,y,cy,zy⟩)

theorem MinimalChange.dense (f : G.MinimalChange w A X F) (ia : G.Independent A)
    (ax : A ⊆ X) : 2 * #(F \ A) ≤ G.edges (F \ A) A + 2 := by
  obtain ⟨v,p,lead⟩ := f.improves.pivot
  let L := G.touch A ((F \ A).erase v)
  have la : L ⊆ A := fun _ ha ↦ (mem_touch.mp ha).1
  have bound : 2 * #L ≤ G.edges A (F \ A) := by
    calc
      _ = ∑ _ ∈ L, (2 : ℕ) := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
      _ ≤ ∑ a ∈ L, #(G.contacts a (F \ A)) :=
        sum_le_sum fun _ h ↦ f.two ia ax p lead h
      _ ≤ G.edges A (F \ A) :=
        sum_le_sum_of_subset_of_nonneg la (fun _ _ _ ↦ Nat.zero_le _)
  have l : #((F \ A).erase v) ≤ #L := f.hall ia ax p
  have e := card_erase_add_one p
  rw [edges_comm G (F \ A) A]
  omega

variable [Fintype V]

def doubles (G : Graph V) (A : Finset V) : Finset V :=
  univ.filter fun x ↦ #(G.contacts x A) = 2

def singles (G : Graph V) (A : Finset V) : Finset V :=
  univ.filter fun x ↦ #(G.contacts x A) = 1

theorem mem_doubles : x ∈ G.doubles A ↔ #(G.contacts x A) = 2 := by
  simp only [doubles,mem_filter,mem_univ,true_and]

theorem mem_singles : x ∈ G.singles A ↔ #(G.contacts x A) = 1 := by
  simp only [singles,mem_filter,mem_univ,true_and]

theorem ClawFree.deficit (h : G.ClawFree) (ia : G.Independent A) (Y : Finset V) :
    #(Y \ G.doubles A) + G.edges Y A ≤ 2 * #Y := by
  rw [card_eq_sum_ite (sdiff_subset : Y \ G.doubles A ⊆ Y),edges,← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ Y, (2 : ℕ) := by
      refine sum_le_sum fun x hx ↦ ?_
      have := h.cap ia x
      by_cases a : x ∈ Y \ G.doubles A
      · rw [ite_eq_left a]
        have neq := mt mem_doubles.mpr (mem_sdiff.mp a).2
        omega
      · rw [ite_eq_right a]
        omega
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

theorem budget (G : Graph V) (A : Finset V) :
    2 * #(G.doubles A) + #(G.singles A) ≤ ∑ a ∈ A, #(G.N a) := by
  have e : (∑ a ∈ A, #(G.N a)) = G.edges univ A := by
    rw [edges_comm,edges]
    refine sum_congr rfl fun a _ ↦ congrArg Finset.card ?_
    ext x
    rw [mem_contacts]
    exact ⟨fun t ↦ ⟨mem_univ _,t⟩,And.right⟩
  rw [e,card_eq_sum_ite (subset_univ (G.doubles A)),
    card_eq_sum_ite (subset_univ (G.singles A)),mul_sum,← sum_add_distrib,edges]
  apply sum_le_sum
  intro v _
  simp only [mem_doubles,mem_singles]
  split <;> split <;> omega

end Graph

end ClawStars
end
