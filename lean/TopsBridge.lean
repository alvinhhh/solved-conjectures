import TopsAnswer
import Mathlib.Data.Multiset.Basic

/-!
# Anonymous rules on lists of ballots

A rule given on ordered lists of `n` ballots, with anonymity as an explicit
hypothesis on lists of length `n` only, induces a rule on ballot multisets,
and the answer applies to it.
-/

namespace TopsVote

universe v

variable {X : Type v} {n : ℕ} {g : List X → X}

/-- Anonymity on profiles of `n` ballots: permuting the voters does not
change the outcome. Lists of other lengths are not constrained. -/
def ListAnonymous (n : ℕ) (g : List X → X) : Prop :=
  ∀ l l' : List X, l.length = n → l'.Perm l → g l' = g l

/-- Winner monotonicity on profiles of `n` ballots, stated for the first
voter (any voter, by anonymity). -/
def ListWinnerMonotone (n : ℕ) (g : List X → X) : Prop :=
  ∀ (a : X) (l : List X), l.length + 1 = n → g (g (a :: l) :: l) = g (a :: l)

/-- Unanimity on profiles of `n` ballots. -/
def ListUnanimous (n : ℕ) (g : List X → X) : Prop :=
  ∀ x : X, g (List.replicate n x) = x

/-- The rule on ballot multisets induced by a rule on ballot lists. -/
noncomputable def ofList (g : List X → X) : Multiset X → X := fun m => g m.toList

theorem ofList_coe (hA : ListAnonymous n g) (l : List X) (hl : l.length = n) :
    ofList g (l : Multiset X) = g l :=
  hA l (l : Multiset X).toList hl (Multiset.coe_eq_coe.mp (Multiset.coe_toList (l : Multiset X)))

theorem winnerMonotone_ofList (hA : ListAnonymous n g) (hWM : ListWinnerMonotone n g) :
    WinnerMonotone n (ofList g) := by
  intro a r hr
  have hr' : r = (r.toList : Multiset X) := (Multiset.coe_toList r).symm
  generalize r.toList = l at hr'
  subst hr'
  rw [Multiset.coe_card] at hr
  have e : ∀ b : X, ({b} : Multiset X) + (l : Multiset X) = ((b :: l : List X) : Multiset X) := by
    intro b
    rw [Multiset.singleton_add, Multiset.cons_coe]
  rw [e a, ofList_coe hA (a :: l) hr, e (g (a :: l)), ofList_coe hA (g (a :: l) :: l) hr]
  exact hWM a l hr

theorem unanimous_ofList (hA : ListAnonymous n g) (hU : ListUnanimous n g) :
    Unanimous n (ofList g) := by
  intro x
  have e : n • ({x} : Multiset X) = ((List.replicate n x : List X) : Multiset X) := by
    rw [Multiset.nsmul_singleton, ← Multiset.coe_replicate]
  rw [e, ofList_coe hA (List.replicate n x) (by simp)]
  exact hU x

/-- The answer for a rule on lists of `n` ballots with explicit anonymity. -/
theorem list_ratDegree_eq_half_iff (hn : 2 ≤ n) (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hA : ListAnonymous n g) (hWM : ListWinnerMonotone n g) (hU : ListUnanimous n g) :
    ratDegree n (ofList g) = (n + 1) / 2 ↔
      ∀ s : Multiset X, 2 * Multiset.card s < n →
        IsOpen n (ofList g) s ∨ IsDecided n (ofList g) s :=
  ratDegree_eq_half_iff hn hX (winnerMonotone_ofList hA hWM) (unanimous_ofList hA hU)

end TopsVote

#print axioms TopsVote.ListAnonymous
#print axioms TopsVote.ListWinnerMonotone
#print axioms TopsVote.ListUnanimous
#print axioms TopsVote.ofList
#print axioms TopsVote.ofList_coe
#print axioms TopsVote.winnerMonotone_ofList
#print axioms TopsVote.unanimous_ofList
#print axioms TopsVote.list_ratDegree_eq_half_iff
