import SharedModel

set_option autoImplicit false
set_option warningAsError true

namespace OrderCover
open Finset

variable {d : ℕ}

theorem lower_prefix (v w : List (A d)) (hw : w.Nodup) :
    ∃ t, finish v w = w.reverse ++ t := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨v, rfl⟩
  | append_singleton w x ih =>
    obtain ⟨hn, _, hd⟩ := List.nodup_append.mp hw
    have hx : x ∉ w.reverse := fun h =>
      hd x (List.mem_reverse.mp h) x (by simp) rfl
    obtain ⟨t, ht⟩ := ih hn
    refine ⟨t.erase x, ?_⟩
    change (w ++ [x]).foldl move v = _
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← finish, ht,
      List.reverse_append, move, List.erase_append_right t hx]
    rfl

theorem lower_label {E : Finset (Edge (A d))} (h : Complete E) (x : A d) :
    M (d - 1) ≤ (E.filter fun e => e.2 = x).card := by
  let k := (d - 1) / 2
  let readSet := fun e : Edge (A d) => (e.1.take k).toFinset
  have hs : (univ.erase x).powersetCard k ⊆
      (E.filter fun e => e.2 = x).image readSet := by
    intro S hS
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hS
    have hx : x ∉ S := fun hx => notMem_erase x univ (sub hx)
    obtain ⟨v, w, hw, rfl, he⟩ := h.2 S x hx
    have last : (finish v w, x) ∈ E := by
      apply he
      rw [trace_append]
      exact mem_union_right _ (by simp [trace])
    refine mem_image.mpr ⟨(finish v w, x), mem_filter.mpr ⟨last, rfl⟩, ?_⟩
    obtain ⟨t, ht⟩ := lower_prefix v w hw
    have len : w.reverse.length = k := by
      rw [List.length_reverse, ← List.toFinset_card_of_nodup hw, size]
    change ((finish v w).take k).toFinset = w.toFinset
    rw [ht, ← len, List.take_left, List.toFinset_reverse]
  have hc := (card_le_card hs).trans card_image_le
  rw [card_powersetCard, card_erase_of_mem (mem_univ x), card_univ,
    Fintype.card_fin] at hc
  exact hc

theorem lower_count {E : Finset (Edge (A d))} (h : Complete E) (T : Finset (A d)) :
    T.card * M (d - 1) ≤ (E.filter fun e => e.2 ∈ T).card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hd : Disjoint (E.filter fun e => e.2 ∈ T) (E.filter fun e => e.2 = x) := by
      rw [disjoint_left]
      intro e he hx'
      exact hx ((mem_filter.mp hx').2 ▸ (mem_filter.mp he).2)
    rw [card_insert_of_notMem hx, Nat.succ_mul]
    refine (Nat.add_le_add ih (lower_label h x)).trans ?_
    rw [← card_union_of_disjoint hd]
    apply card_le_card
    intro e he
    rcases mem_union.mp he with he | he
    · exact mem_filter.mpr ⟨(mem_filter.mp he).1, mem_insert_of_mem (mem_filter.mp he).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp he).1, mem_insert.mpr (.inl (mem_filter.mp he).2)⟩

theorem lower {d : ℕ} {E : Finset (Edge (A d))} (h : Complete E) : L d ≤ E.card := by
  simpa [L, A] using lower_count h univ

end OrderCover
