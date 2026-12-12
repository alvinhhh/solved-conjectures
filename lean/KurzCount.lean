import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order

namespace Kurz
open Finset

private theorem balanced_card {α : Type} (U : Finset α) (k : ℕ) :
    ((U.disjSum U).powerset.filter (fun S => S.toLeft.card = k ∧ S.toRight.card = k)).card =
      (U.card.choose k)^2 := by
  rw [pow_two, ← card_powersetCard k U, ← card_product]
  refine card_bij' (fun S _ => (S.toLeft, S.toRight)) (fun p _ => p.1.disjSum p.2) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h, hl, hr⟩ := mem_filter.mp hS
    obtain ⟨h₁, h₂⟩ := subset_disjSum.mp (mem_powerset.mp h)
    simp only [mem_product, mem_powersetCard]
    exact ⟨⟨h₁, hl⟩, ⟨h₂, hr⟩⟩
  · intro p hp
    obtain ⟨hl, hr⟩ := mem_product.mp hp
    obtain ⟨h₁, e₁⟩ := mem_powersetCard.mp hl
    obtain ⟨h₂, e₂⟩ := mem_powersetCard.mp hr
    simp only [mem_filter, mem_powerset, toLeft_disjSum, toRight_disjSum]
    exact ⟨disjSum_mono h₁ h₂, e₁, e₂⟩
  · intro S _
    exact toLeft_disjSum_toRight
  · intro p _
    simp

/-- After removing one label on each side, a balanced subset consists of
two independent choices of k labels among the remaining 2k on each side. -/
theorem balanced_count (k m : ℕ) (hm : m = 2*k+1) (a : Fin m) :
    (∑ S ∈ (((univ : Finset (Fin m ⊕ Fin m)).erase (Sum.inl a)).erase (Sum.inr a)).powerset,
      (if S.toLeft.card = k ∧ S.toRight.card = k then (1 : ℚ) else 0)) =
      (Nat.choose (2*k) k : ℚ)^2 := by
  let U := univ.erase a
  have he : ((univ : Finset (Fin m ⊕ Fin m)).erase (Sum.inl a)).erase (Sum.inr a) =
      U.disjSum U := by
    ext (x | x) <;> simp [U]
  have hc : U.card = 2*k := by
    rw [show U = univ.erase a from rfl, card_erase_of_mem (mem_univ a), card_fin, hm,
      Nat.add_sub_cancel]
  rw [he, sum_boole, balanced_card, hc, Nat.cast_pow]

end Kurz
#print axioms Kurz.balanced_count
