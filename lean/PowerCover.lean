import PowerPhase
import PowerSlots

namespace RationalPower.Balance

abbrev Template (α : Type*) := (ℕ × ℕ) × (ℕ → α)

variable {α : Type*} [DecidableEq α]

def Covers (w : ℕ → α) (n : ℕ) (ts : List (Template α)) : Prop :=
  (∀ z ∈ ts, block z.2 (z.1.1 - 1) (z.1.2 + 1) ∉ factors w n) ∧
  (∀ y ∈ below w n (n + 1), ∃ z ∈ ts, ∃ s < z.1.1,
    2 * z.1.1 ≤ y.length ∧ y = block z.2 s y.length)

private def slot_words (z : Template α) : Finset (List α) :=
  (Finset.Ico z.1.1 z.1.2).biUnion fun j =>
    (Finset.range (min z.1.1 (j + 1 - z.1.1))).image fun s =>
      block z.2 s (2 * z.1.1 + z.1.2 - 1 - j)

private lemma slot_card (z : Template α) : (slot_words z).card ≤ slots z.1.1 z.1.2 := by
  unfold slot_words slots
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
  exact Finset.card_image_le.trans (Finset.card_range _).le

private def cover_words : List (Template α) → Finset (List α)
  | [] => ∅
  | z :: ts => slot_words z ∪ cover_words ts

private lemma subset_cover {z : Template α} {ts : List (Template α)} (hz : z ∈ ts) :
    slot_words z ⊆ cover_words ts := by
  induction ts with
  | nil => simp at hz
  | cons a ts ih =>
    rw [cover_words]
    rcases List.mem_cons.mp hz with rfl | h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right

private lemma cover_bound (ts : List (Template α)) :
    (cover_words ts).card ≤ ((ts.map Prod.fst).map (fun z => slots z.1 z.2)).sum := by
  induction ts with
  | nil => simp [cover_words]
  | cons z ts ih =>
    rw [cover_words, List.map_cons, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (slot_card z) ih)

theorem cover_card (w : ℕ → α) (n : ℕ) (ts : List (Template α)) (h : Covers w n ts) :
    rp w n ≤ ((ts.map Prod.fst).map (fun z => slots z.1 z.2)).sum := by
  unfold rp
  refine (Finset.card_le_card ?_).trans (cover_bound ts)
  intro y hy
  obtain ⟨z, hz, s, hs, hl, hw⟩ := h.2 y hy
  have hy' := ((mem_below w n (n + 1) y).mp hy).1
  obtain ⟨j, hj, hsj, heq⟩ := phase_slot w z.2 n z.1.1 z.1.2 (h.1 z hz) y hy' hs hl hw
  apply subset_cover hz
  exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hsj, heq.symm⟩⟩

end RationalPower.Balance
