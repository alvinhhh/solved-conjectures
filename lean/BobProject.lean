import BobFacts

set_option autoImplicit false
set_option warningAsError true

namespace BobGame
noncomputable section
open scoped Classical

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]

omit [Fintype C] in
theorem project (π : V → I) (x : V → Option C) (sur : Function.Surjective π) :
    Projection π x := by
  have blank (w : V) (h : ¬Opened π x (π w)) : x w = none := by
    cases hw : x w with
    | none => rfl
    | some c => exact (h ⟨w, c, rfl, hw⟩).elim
  have opened (v : V) (c : C) (i : I) :
      Opened π (paint x v c) i ↔ i = π v ∨ Opened π x i := by
    constructor
    · rintro ⟨w, d, hi, hd⟩
      by_cases hw : w = v
      · exact Or.inl (hi.symm.trans (congrArg π hw))
      · exact Or.inr ⟨w, d, hi, by simpa [paint, hw] using hd⟩
    · rintro (rfl | ⟨w, d, hi, hd⟩)
      · exact ⟨v, c, rfl, by simp [paint]⟩
      · by_cases hw : w = v
        · subst w
          exact ⟨v, c, hi, by simp [paint]⟩
        · exact ⟨w, d, hi, by simpa [paint, hw] using hd⟩
  have closed (v : V) (c : C) :
      closedParts π (paint x v c) = (closedParts π x).erase (π v) := by
    ext i
    simp only [closedParts, Finset.mem_filter, Finset.mem_univ, true_and, opened,
      Finset.mem_erase, not_or]
  have pool (w : V) : w ∈ poolSites π x ↔ x w = none ∧ Opened π x (π w) := by
    simp [poolSites, blanks]
  have after (v : V) (c : C) (w : V) :
      w ∈ poolSites π (paint x v c) ↔
        w ≠ v ∧ x w = none ∧ (π w = π v ∨ Opened π x (π w)) := by
    simp only [poolSites, blanks, Finset.mem_filter, Finset.mem_univ, true_and, opened]
    by_cases hw : w = v <;> simp [paint, hw]
  have part (r : ℕ) (hr : r ∈ sizes π x) :
      ∃ v, ¬Opened π x (π v) ∧ (fibre π (π v)).card = r := by
    obtain ⟨i, hi, hsize⟩ := Multiset.mem_map.mp hr
    obtain ⟨v, rfl⟩ := sur i
    exact ⟨v, (Finset.mem_filter.mp hi).2, hsize⟩
  have self (v : V) : v ∈ fibre π (π v) := by simp [fibre]
  constructor
  · intro r hr
    obtain ⟨v, _, rfl⟩ := part r hr
    exact Finset.card_pos.mpr ⟨v, self v⟩
  · intro r U h
    obtain ⟨v, hv, hs⟩ := part r (by rw [h]; exact Multiset.mem_cons_self _ _)
    exact ⟨v, blank v hv, hv, hs⟩
  · intro v c legal hv
    constructor
    · have hn : π v ∉ closedParts π x := fun h => (Finset.mem_filter.mp h).2 hv
      unfold sizes
      rw [closed, Finset.erase_eq_of_notMem hn]
    · have he : poolSites π (paint x v c) = (poolSites π x).erase v := by
        ext w
        rw [after, Finset.mem_erase, pool]
        constructor
        · rintro ⟨hne, hw, hi | ho⟩
          · exact ⟨hne, hw, hi.symm ▸ hv⟩
          · exact ⟨hne, hw, ho⟩
        · exact fun ⟨hne, hw, ho⟩ => ⟨hne, hw, Or.inr ho⟩
      rw [he]
      exact (Finset.card_erase_add_one ((pool v).mpr ⟨legal.1, hv⟩)).symm
  · intro v c _ hv
    constructor
    · have hi : π v ∈ closedParts π x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hval : (closedParts π x).val =
          π v ::ₘ ((closedParts π x).erase (π v)).val :=
        (Multiset.cons_erase (show π v ∈ (closedParts π x).val from hi)).symm
      unfold sizes
      rw [closed, hval, Multiset.map_cons]
    · have sep (w : V) (hw : w ∈ poolSites π x) : π w ≠ π v :=
        fun h => hv (h ▸ ((pool w).mp hw).2)
      have hu : poolSites π (paint x v c) = poolSites π x ∪ (fibre π (π v)).erase v := by
        ext w
        rw [after, Finset.mem_union, Finset.mem_erase]
        simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hw, hi | ho⟩
          · exact Or.inr ⟨hne, hi⟩
          · exact Or.inl ((pool w).mpr ⟨hw, ho⟩)
        · rintro (hw | ⟨hne, hi⟩)
          · obtain ⟨hb, ho⟩ := (pool w).mp hw
            exact ⟨fun e => sep w hw (congrArg π e), hb, Or.inr ho⟩
          · exact ⟨hne, blank w (fun ho => hv (hi ▸ ho)), Or.inl hi⟩
      have hd : Disjoint (poolSites π x) ((fibre π (π v)).erase v) := by
        apply Finset.disjoint_left.mpr
        intro w hw h
        exact sep w hw (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
      rw [hu, Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (self v)]

end
end BobGame
