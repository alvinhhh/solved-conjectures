import TopsProfile

/-!
# The answer stated entirely on ordered profiles of `n` ballots
-/

namespace TopsVote

universe v

variable {X : Type v} {n : ℕ} {g : List X → X}

/-- `x` can still win once the ballots `s` are cast. -/
def ListReach (n : ℕ) (g : List X → X) (s : List X) (x : X) : Prop :=
  ∃ w : List X, s.length + w.length = n ∧ g (s ++ w) = x

/-- Every alternative can still win. -/
def ListOpen (n : ℕ) (g : List X → X) (s : List X) : Prop :=
  ∀ x : X, ListReach n g s x

/-- The election is settled by the ballots `s`. -/
def ListDecided (n : ℕ) (g : List X → X) (s : List X) : Prop :=
  ∃ x : X, ∀ w : List X, s.length + w.length = n → g (s ++ w) = x

theorem ofList_append (hA : ListAnonymous n g) (s w : List X) (h : s.length + w.length = n) :
    ofList g ((s : Multiset X) + (w : Multiset X)) = g (s ++ w) := by
  rw [Multiset.coe_add]
  exact ofList_coe hA (s ++ w) (by rw [List.length_append]; exact h)

theorem listReach_iff (hA : ListAnonymous n g) (s : List X) (x : X) :
    Reach n (ofList g) (s : Multiset X) x ↔ ListReach n g s x := by
  constructor
  · rintro ⟨m, hm, hf⟩
    have hm' : m = (m.toList : Multiset X) := (Multiset.coe_toList m).symm
    generalize m.toList = w at hm'
    subst hm'
    simp only [Multiset.coe_card] at hm
    rw [ofList_append hA s w hm] at hf
    exact ⟨w, hm, hf⟩
  · rintro ⟨w, hw, hf⟩
    have hc : Multiset.card (s : Multiset X) + Multiset.card (w : Multiset X) = n := by
      simp only [Multiset.coe_card]
      exact hw
    exact ⟨(w : Multiset X), hc, (ofList_append hA s w hw).trans hf⟩

theorem listOpen_iff (hA : ListAnonymous n g) (s : List X) :
    IsOpen n (ofList g) (s : Multiset X) ↔ ListOpen n g s := by
  constructor
  · intro h x
    exact (listReach_iff hA s x).mp (h x)
  · intro h x
    exact (listReach_iff hA s x).mpr (h x)

theorem listDecided_iff (hA : ListAnonymous n g) (s : List X) :
    IsDecided n (ofList g) (s : Multiset X) ↔ ListDecided n g s := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun w hw => ?_⟩
    have hc : Multiset.card (s : Multiset X) + Multiset.card (w : Multiset X) = n := by
      simp only [Multiset.coe_card]
      exact hw
    exact (ofList_append hA s w hw).symm.trans (hx (w : Multiset X) hc)
  · rintro ⟨x, hx⟩
    refine ⟨x, fun m hm => ?_⟩
    have hm' : m = (m.toList : Multiset X) := (Multiset.coe_toList m).symm
    generalize m.toList = w at hm'
    subst hm'
    simp only [Multiset.coe_card] at hm
    exact (ofList_append hA s w hm).trans (hx w hm)

/-- **The answer on ordered profiles.** For `n ≥ 2` voters, at least three
alternatives and a rule on lists of `n` ballots that is anonymous, winner
monotone and unanimous: the RAT-degree is `⌈n/2⌉` if and only if every list
of fewer than `n/2` ballots is open or decided. -/
theorem list_answer (hn : 2 ≤ n) (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hA : ListAnonymous n g) (hWM : ListWinnerMonotone n g) (hU : ListUnanimous n g) :
    listRatDegree n g = (n + 1) / 2 ↔
      ∀ s : List X, 2 * s.length < n → ListOpen n g s ∨ ListDecided n g s := by
  rw [listRatDegree_eq_half_iff hn hX hA hWM hU]
  constructor
  · intro h s hs
    have hc : 2 * Multiset.card (s : Multiset X) < n := by
      simp only [Multiset.coe_card]
      exact hs
    rcases h (s : Multiset X) hc with ho | hd
    · exact Or.inl ((listOpen_iff hA s).mp ho)
    · exact Or.inr ((listDecided_iff hA s).mp hd)
  · intro h m hm
    have hm' : m = (m.toList : Multiset X) := (Multiset.coe_toList m).symm
    generalize m.toList = s at hm'
    subst hm'
    simp only [Multiset.coe_card] at hm
    rcases h s hm with ho | hd
    · exact Or.inl ((listOpen_iff hA s).mpr ho)
    · exact Or.inr ((listDecided_iff hA s).mpr hd)

end TopsVote

#print axioms TopsVote.ListReach
#print axioms TopsVote.ListOpen
#print axioms TopsVote.ListDecided
#print axioms TopsVote.ofList_append
#print axioms TopsVote.listReach_iff
#print axioms TopsVote.listOpen_iff
#print axioms TopsVote.listDecided_iff
#print axioms TopsVote.list_answer
