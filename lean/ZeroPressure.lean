import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-!
# A certificate excluding complete mappings of Rees zero-matrix semigroups

Ranks may be chosen in topological order on the strong components of the
directed support. A reference permutation specifies one feasible routing.
The potentials need only control supported pairs of equal rank.
-/

namespace ReesPressure

open Finset

variable {I J G A : Type} [Fintype I] [Fintype J] [Fintype G]

theorem ranks_forced (r : J → ℕ) (c : I → ℕ) (ρ : Equiv.Perm (I × J))
    (hr : ∀ z, r z.2 = c (ρ z).1)
    (f : Equiv.Perm (I × G × J))
    (hle : ∀ x, r x.2.2 ≤ c (f x).1) :
    ∀ x, r x.2.2 = c (f x).1 := by
  have hbase : (∑ z : I × J, r z.2) = ∑ z : I × J, c z.1 := by
    exact (sum_congr rfl (fun z _ => hr z)).trans (Equiv.sum_comp ρ (fun z => c z.1))
  have expand (v : I × J → ℕ) :
      (∑ x : I × G × J, v (x.1, x.2.2)) = ∑ _g : G, ∑ z : I × J, v z := by
    simp only [Fintype.sum_prod_type]
    exact sum_comm
  have hs : (∑ x : I × G × J, r x.2.2) = ∑ x : I × G × J, c (f x).1 := by
    exact (expand (fun z => r z.2)).trans
      ((sum_congr rfl (fun _ _ => hbase)).trans
        ((expand (fun z => c z.1)).symm.trans (Equiv.sum_comp f (fun x => c x.1)).symm))
  intro x
  apply (hle x).eq_of_not_lt
  intro hlt
  exact (ne_of_lt (sum_lt_sum (fun z _ => hle z) ⟨x, mem_univ x, hlt⟩)) hs

variable [Group G] [AddCommGroup A]

/-- A transversal on nonzero triples, including the nonzero-product condition. -/
def Transversal (p : J → I → Option G) (f t : Equiv.Perm (I × G × J)) : Prop :=
  ∀ x, ∃ a, p x.2.2 (f x).1 = some a ∧
    t x = (x.1, x.2.1 * a * (f x).2.1, (f x).2.2)

/-- Projecting the multiplication law excludes every transversal if the
accessible labels are potential differences and the group sum is nonzero. -/
theorem no_transversal (p : J → I → Option G)
    (π : G → A) (hπ : ∀ a b, π (a * b) = π a + π b)
    (hn : (∑ x : I × G × J, π x.2.1) ≠ 0)
    (hkill : ∀ a : A, Fintype.card G • a = 0)
    (r : J → ℕ) (c : I → ℕ) (ρ : Equiv.Perm (I × J))
    (hr : ∀ z, r z.2 = c (ρ z).1)
    (hdir : ∀ j i a, p j i = some a → r j ≤ c i)
    (u : J → A) (v : I → A)
    (hlabel : ∀ j i a, p j i = some a → r j = c i → π a = v i - u j)
    (f t : Equiv.Perm (I × G × J)) : ¬ Transversal p f t := by
  intro ht
  have hforce := ranks_forced r c ρ hr f (fun x => by
    obtain ⟨a, ha, _⟩ := ht x
    exact hdir _ _ a ha)
  have hsum (x : I × G × J) :
      π (t x).2.1 = π x.2.1 + (v (f x).1 - u x.2.2) + π (f x).2.1 := by
    obtain ⟨a, ha, he⟩ := ht x
    rw [he]
    exact (hπ _ _).trans (congrArg (· + π (f x).2.1)
      ((hπ _ _).trans (congrArg (π x.2.1 + ·) (hlabel _ _ a ha (hforce x)))))
  have hu : (∑ x : I × G × J, u x.2.2) = 0 := by
    simp only [Fintype.sum_prod_type]
    exact sum_eq_zero (fun _ _ => by rw [sum_const, card_univ, hkill])
  have hv : (∑ x : I × G × J, v x.1) = 0 := by
    simp only [Fintype.sum_prod_type]
    exact sum_eq_zero (fun _ _ => by rw [sum_const, card_univ, hkill])
  have H := sum_congr (s₁ := (univ : Finset (I × G × J))) rfl (fun x _ => hsum x)
  rw [Equiv.sum_comp t (fun x => π x.2.1), sum_add_distrib, sum_add_distrib,
    sum_sub_distrib, Equiv.sum_comp f (fun x => v x.1), hv, hu, sub_self, add_zero,
    Equiv.sum_comp f (fun x => π x.2.1)] at H
  exact hn (add_left_cancel (H.symm.trans (add_zero _).symm))

end ReesPressure

#print axioms ReesPressure.ranks_forced
#print axioms ReesPressure.no_transversal

#print axioms ReesPressure.Transversal
