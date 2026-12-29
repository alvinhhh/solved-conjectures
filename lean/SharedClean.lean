import SharedModel

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace OrderCover
open Finset

theorem order_move {d : ℕ} {v : List (A d)} (h : OrderOK v) (x : A d) :
    OrderOK (move v x) := by
  have hx : x ∈ v := List.mem_toFinset.mp (by rw [h.2]; exact mem_univ x)
  have p : v.Perm (move v x) := List.perm_cons_erase hx
  exact ⟨p.nodup h.1, (List.toFinset_eq_of_perm _ _ p.symm).trans h.2⟩

theorem order_finish {d : ℕ} {v : List (A d)} (h : OrderOK v) (w : List (A d)) :
    OrderOK (finish v w) := by
  induction w generalizing v with
  | nil => exact h
  | cons x xs ih => exact ih (order_move h x)

theorem clean_path {d : ℕ} {v w : List (A d)} {E : Finset (Edge (A d))}
    (hv : OrderOK v) (h : trace v w ⊆ E) (hs : (List.scanl move v w).Nodup) :
    trace v w ⊆ cleanEdges E := by
  classical
  induction w generalizing v with
  | nil => exact empty_subset _
  | cons x xs ih =>
    rw [List.scanl_cons, List.nodup_cons] at hs
    rw [trace, insert_subset_iff] at h ⊢
    refine ⟨?_, ih (order_move hv x) h.2 hs.2⟩
    have hnext : move v x ∈ List.scanl move (move v x) xs := by
      cases xs <;> simp
    exact mem_filter.mpr ⟨h.1, hv, fun he => hs.1 (he ▸ hnext)⟩

theorem complete_of_nonempty {d : ℕ} (hd : 2 ≤ d) (E : Finset (Edge (A d)))
    (h : ∀ S : Finset (A d), S.Nonempty → ∀ x ∉ S, SimpleServes (cleanEdges E) S x) :
    Complete (cleanEdges E) ∧ ∀ S, ∀ x ∉ S, SimpleServes (cleanEdges E) S x := by
  classical
  have valid : ∀ e ∈ cleanEdges E, Valid e := fun _ he => (mem_filter.mp he).2
  have allS : ∀ S, ∀ x ∉ S, SimpleServes (cleanEdges E) S x := by
    intro S x hx
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have hc : 1 < #(univ : Finset (A d)) := by rw [Finset.card_fin]; exact hd
      obtain ⟨a, _, b, _, hab⟩ := one_lt_card.mp hc
      have other : ∃ y : A d, x ≠ y := by
        by_cases ha : x = a
        · exact ⟨b, ha.symm ▸ hab⟩
        · exact ⟨a, ha⟩
      obtain ⟨y, hy⟩ := other
      obtain ⟨v, w, _, _, ht, _⟩ := h {y} (singleton_nonempty y) x (by simpa using hy)
      rw [trace_append] at ht
      have last : trace (finish v w) [x] ⊆ cleanEdges E := subset_union_right.trans ht
      have he : (finish v w, x) ∈ cleanEdges E := last (by simp [trace])
      refine ⟨finish v w, [], List.nodup_nil, rfl, last, ?_⟩
      have hn : move (finish v w) x ≠ finish v w := (valid _ he).2
      simp [Ne.symm hn]
    · exact h S hS x hx
  refine ⟨⟨valid, ?_⟩, allS⟩
  intro S x hx
  obtain ⟨v, w, hw, hS, ht, _⟩ := allS S x hx
  exact ⟨v, w, hw, hS, ht⟩

end OrderCover
