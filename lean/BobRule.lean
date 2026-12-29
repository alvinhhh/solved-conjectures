import BobFacts

set_option autoImplicit false
set_option warningAsError true

namespace BobGame
open scoped Classical

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]

theorem rule_facts (π : V → I) (x : V → Option C) (sur : Function.Surjective π)
    (pf : PaintFacts π x) : RuleFacts π x := by
  have pool (v : V) (hv : v ∈ poolSites π x) : x v = none ∧ Opened π x (π v) := by
    obtain ⟨hb, ho⟩ := Finset.mem_filter.mp hv
    exact ⟨(Finset.mem_filter.mp hb).2, ho⟩
  have closed (v : V) (h : ¬Opened π x (π v)) : π v ∈ closedParts π x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have liftPart (i : I) (hi : i ∈ closedParts π x) : ∃ v, π v = i ∧ x v = none := by
    obtain ⟨v, hv⟩ := sur i
    refine ⟨v, hv, ?_⟩
    cases he : x v with
    | none => rfl
    | some c => exact ((Finset.mem_filter.mp hi).2 ⟨v, c, hv, he⟩).elim
  have part (h : sizes π x ≠ 0) : (closedParts π x).Nonempty := by
    by_contra hempty
    apply h
    simp [sizes, Finset.not_nonempty_iff_eq_empty.mp hempty]
  have size_mem (b : ℕ) (hb : b ∈ sizes π x) :
      ∃ i ∈ closedParts π x, (fibre π i).card = b :=
    Multiset.mem_map.mp hb
  constructor
  · constructor
    · rintro ⟨v, hv, stuck⟩
      have hc : ¬Opened π x (π v) := by
        intro ho
        have hm : v ∈ poolSites π x := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ho⟩
        obtain ⟨c, hl, _⟩ := pf.local_move v hm
        exact stuck c hl
      constructor
      · have hm : (fibre π (π v)).card ∈ sizes π x :=
          Multiset.mem_map.mpr ⟨π v, closed v hc, rfl⟩
        intro he
        simp [he] at hm
      · apply Finset.card_eq_zero.mpr
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨c, hcu⟩
        exact stuck c (pf.legal v c hv hcu)
    · rintro ⟨hs, hu⟩
      obtain ⟨i, hi⟩ := part hs
      obtain ⟨v, hv, hb⟩ := liftPart i hi
      have hc : ¬Opened π x (π v) := by
        rw [hv]
        exact (Finset.mem_filter.mp hi).2
      refine ⟨v, hb, fun c hl => ?_⟩
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨c, pf.new_move v c hl hc⟩)) hu
  · intro prev free blanksLeft
    have choose : ∃ v, x v = none ∧ Pick π x prev v := by
      by_cases prior : ∃ w ∈ poolSites π x, prev = some (π w)
      · obtain ⟨v, hv, he⟩ := prior
        refine ⟨v, (pool v hv).1, ?_⟩
        rw [Pick, ite_eq_left (show ∃ w ∈ poolSites π x, prev = some (π w) from ⟨v, hv, he⟩)]
        exact ⟨hv, he⟩
      by_cases available : (poolSites π x).Nonempty
      · obtain ⟨v, hv, least⟩ := Finset.exists_min_image (poolSites π x)
          (fun w => holes π x (π w)) available
        refine ⟨v, (pool v hv).1, ?_⟩
        rw [Pick, ite_eq_right prior, ite_eq_left available]
        exact ⟨hv, least⟩
      have partsLeft : (closedParts π x).Nonempty := by
        obtain ⟨v, hv⟩ := blanksLeft
        exact ⟨π v, closed v (fun ho => available ⟨v, Finset.mem_filter.mpr ⟨hv, ho⟩⟩)⟩
      by_cases big : ∃ i ∈ closedParts π x, 3 ≤ (fibre π i).card
      · obtain ⟨i, hi, largest⟩ := Finset.exists_max_image (closedParts π x)
          (fun j => (fibre π j).card) partsLeft
        obtain ⟨v, hv, hb⟩ := liftPart i hi
        refine ⟨v, hb, ?_⟩
        rw [Pick, ite_eq_right prior, ite_eq_right available, ite_eq_left big, hv]
        exact ⟨hi, largest⟩
      · obtain ⟨i, hi, least⟩ := Finset.exists_min_image (closedParts π x)
          (fun j => (fibre π j).card) partsLeft
        obtain ⟨v, hv, hb⟩ := liftPart i hi
        refine ⟨v, hb, ?_⟩
        rw [Pick, ite_eq_right prior, ite_eq_right available, ite_eq_right big, hv]
        exact ⟨hi, least⟩
    obtain ⟨v, hv, pick⟩ := choose
    by_cases fresh : (unused x).Nonempty
    · obtain ⟨c, hc⟩ := fresh
      exact ⟨v, c, pf.legal v c hv hc, pick, fun _ => hc⟩
    · by_contra noMove
      exact free ⟨v, hv, fun c hl => noMove ⟨v, c, hl, pick, fun h => (fresh h).elim⟩⟩
  · intro prev v pick hc
    have outside (hv : v ∈ poolSites π x) : False := hc (pool v hv).2
    unfold Pick at pick
    split at pick
    · exact (outside pick.1).elim
    split at pick
    · exact (outside pick.1).elim
    rename_i emptyPool
    refine ⟨Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp emptyPool), ?_⟩
    intro U he
    have remaining (b : ℕ) (hb : b ∈ U) : ∃ i ∈ closedParts π x, (fibre π i).card = b := by
      apply size_mem
      rw [he]
      exact Multiset.mem_cons.mpr (Or.inr hb)
    split at pick
    · rename_i big
      obtain ⟨j, hj, large⟩ := big
      refine Or.inl ⟨large.trans (pick.2 j hj), ?_⟩
      intro b hb
      obtain ⟨i, hi, rfl⟩ := remaining b hb
      exact pick.2 i hi
    · rename_i small
      refine Or.inr ⟨?_, ?_⟩
      · rw [← he]
        intro b hb
        obtain ⟨i, hi, rfl⟩ := size_mem b hb
        exact Nat.le_of_not_gt (fun h => small ⟨i, hi, h⟩)
      · intro b hb
        obtain ⟨i, hi, rfl⟩ := remaining b hb
        exact pick.2 i hi

end BobGame
