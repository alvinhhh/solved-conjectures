import CubicBridge
import RowsRestriction

namespace BinomialRows.Cubic

private theorem pullback_list {α β : Type*} (f : α → β) {v : List β}
    (h : ∀ c ∈ v, c ∈ Set.range f) : ∃ u : List α, v = u.map f := by
  induction v with
  | nil => exact ⟨[], rfl⟩
  | cons c v ih =>
    obtain ⟨b, rfl⟩ := h c (by simp)
    obtain ⟨u, rfl⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    exact ⟨b :: u, rfl⟩

theorem single_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (w : List α) : Single (w.map e) ↔ Single w := by
  constructor
  · intro h v hv
    exact e.injective.list_map (h (v.map e) ((equivalent_map e 3 v w).mpr hv))
  · intro h v hv
    have hs : ∀ c ∈ v, c ∈ Set.range e := by
      intro c hc
      have he := hv [c] (by simp)
      rw [occ_one, occ_one] at he
      have hm := List.count_pos_iff.mpr hc
      rw [he] at hm
      obtain ⟨b, _, hb⟩ := List.mem_map.mp (List.count_pos_iff.mp hm)
      exact ⟨b, hb⟩
    obtain ⟨u, rfl⟩ := pullback_list e hs
    rw [h u ((equivalent_map e 3 u w).mp hv)]

def tails {α : Type*} (L : List α → Prop) (H t : ℕ) (w : List α) : Set (List α) :=
  {z | z.length ≤ H-t ∧ L (w ++ z)}

noncomputable def languageRows {α : Type*} (L : List α → Prop) (H t : ℕ) : ℕ :=
  (tails L H t '' {w : List α | w.length ≤ t}).ncard

theorem row_separates {α ι : Type*} [Fintype α] [Fintype ι] (L : List α → Prop)
    (H t : ℕ) (x y : ι → List α) (hx : ∀ a, (x a).length ≤ t)
    (hy : ∀ a, (y a).length ≤ H - t) (diag : ∀ a, L (x a ++ y a))
    (off : ∀ a b, a ≠ b →
      ¬ L (x a ++ y b) ∨ ¬ L (x b ++ y a)) :
    Fintype.card ι ≤ languageRows L H t := by
  classical
  let rows : Set (Set (List α)) := tails L H t '' {w : List α | w.length ≤ t}
  have hf : rows.Finite := (List.finite_length_le α t).image (tails L H t)
  let f : ι → rows := fun a => ⟨tails L H t (x a), ⟨x a, hx a, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hr : tails L H t (x a) = tails L H t (x b) := congrArg Subtype.val hab
    have hab' : y b ∈ tails L H t (x a) := by
      rw [hr]
      exact ⟨hy b, diag b⟩
    have hba' : y a ∈ tails L H t (x b) := by
      rw [← hr]
      exact ⟨hy a, diag a⟩
    exact (off a b hne).elim (fun h => h hab'.2) (fun h => h hba'.2)
  let : Fintype rows := hf.fintype
  have hc := Fintype.card_le_of_injective f hinj
  change Fintype.card ι ≤ rows.ncard
  simpa only [Set.fintypeCard_eq_ncard] using hc

end BinomialRows.Cubic
