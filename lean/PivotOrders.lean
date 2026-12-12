import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order

namespace GLT
open Finset

variable {α : Type} [DecidableEq α]

private noncomputable def orders (s : Finset α) : Finset (List α) := s.toList.permutations.toFinset

private theorem orders_card (s : Finset α) :
    (orders s).card = s.card.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, Finset.length_toList]

private theorem mem_orders {s : Finset α} {l : List α} :
    l ∈ orders s ↔ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ s := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr s.nodup_toList, fun x => h.mem_iff.trans Finset.mem_toList⟩
  · rintro ⟨hl, h⟩
    apply List.perm_of_nodup_nodup_toFinset_eq hl s.nodup_toList
    ext x
    simp [h]

private def predecessors (i : α) (l : List α) : Finset α :=
  (l.takeWhile (· != i)).toFinset

private theorem take_split (i : α) (l r : List α) (h : i ∉ l) :
    (l ++ i :: r).takeWhile (· != i) = l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

variable [Fintype α]

/-- Average a function of voter i's predecessors over all labelled voting orders. -/
noncomputable def orderMean (i : α) (g : Finset α → ℚ) : ℚ :=
  (∑ l ∈ (univ : Finset α).toList.permutations.toFinset, g (l.takeWhile (· != i)).toFinset) /
    (Fintype.card α).factorial

private theorem join_orders (i : α) (s : Finset α) (hs : s ⊆ univ.erase i)
    (l r : List α) (hl : l ∈ orders s) (hr : r ∈ orders (univ.erase i \ s)) :
    l ++ i :: r ∈ orders univ ∧ predecessors i (l ++ i :: r) = s := by
  obtain ⟨hln, hlm⟩ := mem_orders.mp hl
  obtain ⟨hrn, hrm⟩ := mem_orders.mp hr
  have hi : i ∉ l := fun h => notMem_erase i univ (hs ((hlm _).mp h))
  constructor
  · apply mem_orders.mpr
    constructor
    · rw [List.nodup_append', List.nodup_cons]
      refine ⟨hln, ⟨by simp [hrm], hrn⟩, ?_⟩
      intro x hx hxr
      rcases List.mem_cons.mp hxr with rfl | hx'
      · exact hi hx
      · exact (mem_sdiff.mp ((hrm _).mp hx')).2 ((hlm _).mp hx)
    · intro x
      by_cases h : x ∈ s
      · simp [hlm, h]
      · by_cases e : x = i
        · simp [e]
        · simp [hrm, e, h]
  · rw [predecessors, take_split i l r hi]
    ext x
    simp [hlm]

private theorem split_orders (i : α) (w : List α) (hw : w ∈ orders univ) :
    ∃ l r : List α, w = l ++ i :: r ∧ l ∈ orders (predecessors i w) ∧
      r ∈ orders (univ.erase i \ predecessors i w) ∧ predecessors i w ⊆ univ.erase i := by
  obtain ⟨hwn, hwm⟩ := mem_orders.mp hw
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ((hwm i).mpr (mem_univ _))
  obtain ⟨hln, hir, hd⟩ := List.nodup_append'.mp hwn
  obtain ⟨hi, hrn⟩ := List.nodup_cons.mp hir
  have hil : i ∉ l := fun h => hd h (List.mem_cons_self ..)
  rw [predecessors, take_split i l r hil]
  refine ⟨l, r, rfl, mem_orders.mpr ⟨hln, by simp⟩, mem_orders.mpr ⟨hrn, ?_⟩, ?_⟩
  · intro x
    simp only [mem_sdiff, mem_erase, mem_univ, and_true, List.mem_toFinset]
    constructor
    · intro hx
      exact ⟨fun he => hi (he ▸ hx), fun hl => hd hl (List.mem_cons_of_mem _ hx)⟩
    · rintro ⟨hne, hnl⟩
      have h := (hwm x).mpr (mem_univ _)
      simpa [hne, hnl] using h
  · intro x hx
    exact mem_erase.mpr ⟨fun he => hil (he ▸ List.mem_toFinset.mp hx), mem_univ _⟩

private theorem count_orders (i : α) (s : Finset α) (hs : s ⊆ univ.erase i) :
    ((orders univ).filter fun l => predecessors i l = s).card =
      s.card.factorial * (Fintype.card α - 1 - s.card).factorial := by
  trans (orders s ×ˢ orders (univ.erase i \ s)).card
  · symm
    apply card_bij (fun p _ => p.1 ++ i :: p.2)
    · intro p hp
      obtain ⟨hl, hr⟩ := mem_product.mp hp
      exact mem_filter.mpr (join_orders i s hs _ _ hl hr)
    · rintro ⟨l₁, r₁⟩ h₁ ⟨l₂, r₂⟩ h₂ he
      have len : ∀ l ∈ orders s, List.length l = s.card := by
        intro l hl
        rw [orders, List.mem_toFinset, List.mem_permutations] at hl
        exact hl.length_eq.trans (Finset.length_toList _)
      obtain ⟨hl, hr⟩ := List.append_inj he
        ((len _ (mem_product.mp h₁).1).trans (len _ (mem_product.mp h₂).1).symm)
      exact Prod.ext hl (List.cons.inj hr).2
    · intro w hw
      obtain ⟨hw', hs'⟩ := mem_filter.mp hw
      obtain ⟨l, r, he, hl, hr, _⟩ := split_orders i w hw'
      rw [hs'] at hl hr
      exact ⟨(l,r), mem_product.mpr ⟨hl, hr⟩, he.symm⟩
  · rw [card_product, orders_card, orders_card, card_sdiff_of_subset hs,
      card_erase_of_mem (mem_univ i), card_univ]

/-- Group the uniform average by the set preceding the fixed voter. -/
theorem order_mean (i : α) (g : Finset α → ℚ) :
    orderMean i g = ∑ S ∈ (univ.erase i).powerset, g S * S.card.factorial *
      (Fintype.card α - 1 - S.card).factorial / (Fintype.card α).factorial := by
  have h : ∀ w ∈ orders univ, predecessors i w ∈ (univ.erase i).powerset := by
    intro w hw
    obtain ⟨_, _, _, _, _, hs⟩ := split_orders i w hw
    exact mem_powerset.mpr hs
  change (∑ w ∈ orders univ, g (predecessors i w)) / ((Fintype.card α).factorial : ℚ) = _
  rw [← sum_fiberwise_of_maps_to' h g, sum_div]
  apply sum_congr rfl
  intro s hs
  rw [sum_const, nsmul_eq_mul, count_orders i s (mem_powerset.mp hs), Nat.cast_mul,
    mul_comm _ (g s), mul_assoc]

#print axioms GLT.order_mean

end GLT
