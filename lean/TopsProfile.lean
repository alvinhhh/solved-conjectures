import TopsBridge

/-!
# Manipulation and the RAT-degree on ordered profiles

The source's definitions written on ordered profiles of `n` ballots: the
manipulating voter first, then the observed ballots `s`, then the unobserved
ballots `u` (any arrangement, by anonymity). They agree with the multiset
versions used in the proofs.
-/

namespace TopsVote

universe v

variable {X : Type v} {n : ℕ} {g : List X → X}

/-- Safe manipulation on ordered profiles. -/
def ListSafeManipulation (n : ℕ) (g : List X → X) (r : Pref X) (s : List X) (q : X) : Prop :=
  (∀ u : List X, s.length + u.length + 1 = n →
      r.R (g (q :: (s ++ u))) (g (r.top :: (s ++ u)))) ∧
  (∃ u : List X, s.length + u.length + 1 = n ∧
      r.P (g (q :: (s ++ u))) (g (r.top :: (s ++ u))))

/-- `k`-known-voter safe manipulability on ordered profiles. -/
def ListKnownManipulable (n : ℕ) (g : List X → X) (k : ℕ) : Prop :=
  ∃ (r : Pref X) (s : List X) (q : X), s.length = k ∧ ListSafeManipulation n g r s q

open Classical in
/-- The RAT-degree on ordered profiles, with sentinel `n`. -/
noncomputable def listRatDegree (n : ℕ) (g : List X → X) : ℕ :=
  if h : ∃ k, k < n ∧ ListKnownManipulable n g k then Nat.find h else n

theorem ofList_profile (hA : ListAnonymous n g) (q : X) (s u : List X)
    (h : s.length + u.length + 1 = n) :
    ofList g ({q} + ((s : Multiset X) + (u : Multiset X))) = g (q :: (s ++ u)) := by
  have e : ({q} : Multiset X) + ((s : Multiset X) + (u : Multiset X))
      = ((q :: (s ++ u) : List X) : Multiset X) := by
    rw [Multiset.coe_add, Multiset.singleton_add, Multiset.cons_coe]
  rw [e]
  exact ofList_coe hA (q :: (s ++ u)) (by rw [List.length_cons, List.length_append]; exact h)

theorem listSafe_iff (hA : ListAnonymous n g) (r : Pref X) (s : List X) (q : X) :
    ListSafeManipulation n g r s q ↔ SafeManipulation n (ofList g) r (s : Multiset X) q := by
  constructor
  · rintro ⟨hs, u, hu, hp⟩
    refine ⟨?_, (u : Multiset X), ?_, ?_⟩
    · intro m hm
      have hm' : m = (m.toList : Multiset X) := (Multiset.coe_toList m).symm
      generalize m.toList = u' at hm'
      subst hm'
      simp only [Multiset.coe_card] at hm
      rw [ofList_profile hA q s u' hm, ofList_profile hA r.top s u' hm]
      exact hs u' hm
    · simp only [Multiset.coe_card]
      exact hu
    · rw [ofList_profile hA q s u hu, ofList_profile hA r.top s u hu]
      exact hp
  · rintro ⟨hs, m, hm, hp⟩
    have hm' : m = (m.toList : Multiset X) := (Multiset.coe_toList m).symm
    generalize m.toList = u at hm'
    subst hm'
    simp only [Multiset.coe_card] at hm
    refine ⟨?_, u, hm, ?_⟩
    · intro u' hu'
      have hc : Multiset.card (s : Multiset X) + Multiset.card (u' : Multiset X) + 1 = n := by
        simp only [Multiset.coe_card]
        exact hu'
      have h1 := hs (u' : Multiset X) hc
      rw [ofList_profile hA q s u' hu', ofList_profile hA r.top s u' hu'] at h1
      exact h1
    · rw [ofList_profile hA q s u hm, ofList_profile hA r.top s u hm] at hp
      exact hp

theorem listKnown_iff (hA : ListAnonymous n g) (k : ℕ) :
    ListKnownManipulable n g k ↔ KnownManipulable n (ofList g) k := by
  constructor
  · rintro ⟨r, s, q, hs, hsafe⟩
    exact ⟨r, (s : Multiset X), q, (Multiset.coe_card s).trans hs, (listSafe_iff hA r s q).mp hsafe⟩
  · rintro ⟨r, m, q, hm, hsafe⟩
    have hm' : m = (m.toList : Multiset X) := (Multiset.coe_toList m).symm
    generalize m.toList = s at hm'
    subst hm'
    exact ⟨r, s, q, (Multiset.coe_card s).symm.trans hm, (listSafe_iff hA r s q).mpr hsafe⟩

open Classical in
theorem leastOr_congr {P Q : ℕ → Prop} (hPQ : P = Q) :
    (if h : ∃ k, k < n ∧ P k then Nat.find h else n)
      = (if h : ∃ k, k < n ∧ Q k then Nat.find h else n) := by
  subst hPQ
  rfl

/-- The degree computed on ordered profiles is the degree of the induced
multiset rule. -/
theorem listRatDegree_eq (hA : ListAnonymous n g) :
    listRatDegree n g = ratDegree n (ofList g) :=
  leastOr_congr (P := ListKnownManipulable n g) (Q := KnownManipulable n (ofList g))
    (funext fun k => propext (listKnown_iff hA k))

/-- The answer with rule, axioms, manipulation and degree all on ordered
profiles of `n` ballots. -/
theorem listRatDegree_eq_half_iff (hn : 2 ≤ n) (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hA : ListAnonymous n g) (hWM : ListWinnerMonotone n g) (hU : ListUnanimous n g) :
    listRatDegree n g = (n + 1) / 2 ↔
      ∀ s : Multiset X, 2 * Multiset.card s < n →
        IsOpen n (ofList g) s ∨ IsDecided n (ofList g) s := by
  rw [listRatDegree_eq hA]
  exact list_ratDegree_eq_half_iff hn hX hA hWM hU

end TopsVote

#print axioms TopsVote.ListSafeManipulation
#print axioms TopsVote.ListKnownManipulable
#print axioms TopsVote.listRatDegree
#print axioms TopsVote.ofList_profile
#print axioms TopsVote.listSafe_iff
#print axioms TopsVote.listKnown_iff
#print axioms TopsVote.leastOr_congr
#print axioms TopsVote.listRatDegree_eq
#print axioms TopsVote.listRatDegree_eq_half_iff
