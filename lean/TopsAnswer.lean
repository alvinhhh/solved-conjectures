import TopsPartial
import Mathlib.Data.Fintype.Card

/-!
# Which anonymous, unanimous, winner-monotone rules attain RAT-degree `⌈n/2⌉`

Exactly those for which every list of fewer than `n/2` ballots is open or
decided: no group of fewer than half the voters can rule out an alternative
without settling the election.
-/

namespace TopsVote

universe v

variable {X : Type v} {n : ℕ} {f : Multiset X → X}

theorem reach_self (hU : Unanimous n f) (z : X) {j i : ℕ} (hji : j + i = n) :
    Reach n f (j • ({z} : Multiset X)) z := by
  subst hji
  exact ⟨i • ({z} : Multiset X), by tops_cd, val_of_eq (hU z) (by tops_ms)⟩

theorem exists_two_ne {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : X) :
    ∃ z w : X, z ≠ x ∧ w ≠ x ∧ z ≠ w := by
  by_cases h1 : a = x
  · subst h1
    exact ⟨b, c, fun h => hab h.symm, fun h => hac h.symm, hbc⟩
  · by_cases h2 : b = x
    · subst h2
      exact ⟨a, c, h1, fun h => hbc h.symm, hac⟩
    · exact ⟨a, b, h1, h2, hab⟩

/-- With `n = h + (h + e)` voters, `e ≤ h`, unanimity and three alternatives,
it is impossible that all lists of `h` ballots and all lists of `h + e`
ballots are open or decided. Here `h = d + e`. -/
theorem no_all_open_or_decided (hWM : WinnerMonotone n f) (hU : Unanimous n f) {d e : ℕ}
    (hn : n = (d + e) + (d + e + e)) {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hOD : ∀ s : Multiset X, (Multiset.card s = d + e ∨ Multiset.card s = d + e + e) →
      IsOpen n f s ∨ IsDecided n f s) : False := by
  by_cases hdec : ∃ s : Multiset X, Multiset.card s = d + e ∧ IsDecided n f s
  · obtain ⟨s, hs, x, hx⟩ := hdec
    obtain ⟨z, w, hzx, hwx, hzw⟩ := exists_two_ne hab hac hbc x
    have hzc : IsOpen n f ((d + e + e) • ({z} : Multiset X)) := by
      refine (hOD _ (Or.inr (by tops_cd))).resolve_right
        (not_decided_of_reach (a := z) (b := x) ?_ ?_ hzx)
      · exact reach_self hU z (i := d + e) (by omega)
      · exact ⟨s, by tops_cd,
          val_of_eq (hx ((d + e + e) • ({z} : Multiset X)) (by tops_cd)) (by tops_ms)⟩
    have h1 : f ((d + e + e) • ({z} : Multiset X) + (d + e) • ({w} : Multiset X)) = w :=
      reach_rep hWM (by tops_cd) (hzc w)
    have ht : IsOpen n f ((d + e) • ({w} : Multiset X) + e • ({z} : Multiset X)) := by
      refine (hOD _ (Or.inr (by tops_cd))).resolve_right
        (not_decided_of_reach (a := w) (b := x) ?_ ?_ hwx)
      · exact ⟨(d + e) • ({z} : Multiset X), by tops_cd, val_of_eq h1 (by tops_ms)⟩
      · exact ⟨s, by tops_cd,
          val_of_eq (hx ((d + e) • ({w} : Multiset X) + e • ({z} : Multiset X)) (by tops_cd))
            (by tops_ms)⟩
    have h2 : f ((d + e) • ({w} : Multiset X) + e • ({z} : Multiset X)
        + (d + e) • ({z} : Multiset X)) = z :=
      reach_rep hWM (by tops_cd) (ht z)
    have h3 : f ((d + e) • ({w} : Multiset X) + e • ({z} : Multiset X)
        + (d + e) • ({z} : Multiset X)) = w :=
      val_of_eq h1 (by tops_ms)
    exact hzw (h2.symm.trans h3)
  · have hopen : ∀ s : Multiset X, Multiset.card s = d + e → IsOpen n f s := by
      intro s hs
      refine (hOD s (Or.inl hs)).resolve_right ?_
      intro hd
      exact hdec ⟨s, hs, hd⟩
    have hfact : ∀ u v : X,
        f ((d + e) • ({u} : Multiset X) + (d + e + e) • ({v} : Multiset X)) = v := by
      intro u v
      exact reach_rep hWM (by tops_cd) (hopen ((d + e) • ({u} : Multiset X)) (by tops_cd) v)
    have key : ∀ w q z : X, w ≠ z →
        f ((d + e) • ({w} : Multiset X) + e • ({z} : Multiset X)
          + (d + e) • ({q} : Multiset X)) = q := by
      intro w q z hwz
      have ht : IsOpen n f ((d + e) • ({w} : Multiset X) + e • ({z} : Multiset X)) := by
        refine (hOD _ (Or.inr (by tops_cd))).resolve_right
          (not_decided_of_reach (a := w) (b := z) ?_ ?_ hwz)
        · exact ⟨e • ({w} : Multiset X) + d • ({z} : Multiset X), by tops_cd,
            val_of_eq (hfact z w) (by tops_ms)⟩
        · exact ⟨(d + e) • ({z} : Multiset X), by tops_cd, val_of_eq (hfact w z) (by tops_ms)⟩
      exact reach_rep hWM (by tops_cd) (ht q)
    have k1 := key a c b hab
    have k2 := key c a b (fun h => hbc h.symm)
    exact hac ((val_of_eq k2 (by tops_ms)).symm.trans k1)

/-- The source's upper bound (its Theorem 1), reproved: `d_RAT(f) ≤ ⌈n/2⌉`. -/
theorem ratDegree_le_half (hn : 2 ≤ n) (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hWM : WinnerMonotone n f) (hU : Unanimous n f) : ratDegree n f ≤ (n + 1) / 2 := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hX
  by_contra hgt
  refine no_all_open_or_decided hWM hU (d := n / 2 - n % 2) (e := n % 2) (by omega)
    hab hac hbc ?_
  intro s hs
  by_contra hnot
  have hp : IsPartial n f s := ⟨fun ho => hnot (Or.inl ho), fun hd => hnot (Or.inr hd)⟩
  have hm : KnownManipulable n f (Multiset.card s) :=
    (manipulable_iff_partial hWM (by omega)).mpr ⟨s, rfl, hp⟩
  have hle := ratDegree_le_of_manipulable (by omega) hm
  omega

/-- **Corollary 2: the answer.** Let `n ≥ 2`, let there be at least three
alternatives, and let the anonymous rule `f` satisfy winner monotonicity and
unanimity. Then `d_RAT(f) = ⌈n/2⌉` if and only if every list of fewer than
`n/2` ballots is open or decided. -/
theorem ratDegree_eq_half_iff (hn : 2 ≤ n) (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hWM : WinnerMonotone n f) (hU : Unanimous n f) :
    ratDegree n f = (n + 1) / 2 ↔
      ∀ s : Multiset X, 2 * Multiset.card s < n → IsOpen n f s ∨ IsDecided n f s := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hX
  constructor
  · intro hdeg s hs
    by_contra hnot
    have hp : IsPartial n f s := ⟨fun ho => hnot (Or.inl ho), fun hd => hnot (Or.inr hd)⟩
    have hm : KnownManipulable n f (Multiset.card s) :=
      (manipulable_iff_partial hWM (by omega)).mpr ⟨s, rfl, hp⟩
    have hlt : Multiset.card s < ratDegree n f := by
      rw [hdeg]
      omega
    exact not_manipulable_of_lt_ratDegree hlt (by omega) hm
  · intro hall
    have hlow : ∀ k, k < (n + 1) / 2 → ¬ KnownManipulable n f k := by
      intro k hk hm
      obtain ⟨s, hs, hp⟩ := (manipulable_iff_partial hWM (by omega)).mp hm
      rcases hall s (by omega) with ho | hd
      · exact hp.1 ho
      · exact hp.2 hd
    have hc : (n + 1) / 2 < n := by omega
    refine ratDegree_eq_of hc ((manipulable_iff_partial hWM hc).mpr ?_) hlow
    by_contra hno
    refine no_all_open_or_decided hWM hU (d := n / 2 - n % 2) (e := n % 2) (by omega)
      hab hac hbc ?_
    intro s hs
    by_contra hnot
    have hp : IsPartial n f s := ⟨fun ho => hnot (Or.inl ho), fun hd => hnot (Or.inr hd)⟩
    by_cases hlt : 2 * Multiset.card s < n
    · exact hnot (hall s hlt)
    · exact hno ⟨s, by omega, hp⟩

/-- The answer for a finite set of at least three alternatives, as in the
source. -/
theorem ratDegree_eq_half_iff_fintype [Fintype X] (hn : 2 ≤ n) (hX : 3 ≤ Fintype.card X)
    (hWM : WinnerMonotone n f) (hU : Unanimous n f) :
    ratDegree n f = (n + 1) / 2 ↔
      ∀ s : Multiset X, 2 * Multiset.card s < n → IsOpen n f s ∨ IsDecided n f s :=
  ratDegree_eq_half_iff hn (Fintype.two_lt_card_iff.mp (by omega)) hWM hU

end TopsVote

#print axioms TopsVote.reach_self
#print axioms TopsVote.exists_two_ne
#print axioms TopsVote.no_all_open_or_decided
#print axioms TopsVote.ratDegree_le_half
#print axioms TopsVote.ratDegree_eq_half_iff
#print axioms TopsVote.ratDegree_eq_half_iff_fintype
