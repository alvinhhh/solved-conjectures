import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Abel

/-!
# Safe manipulation of anonymous tops-only rules: the model

Source: T. Yoshimura, *Safe manipulation of tops-only voting rules*,
arXiv:2611.18282v1, Sections 2 and 3.

A tops-only rule for `n` voters is a map `X^n → X`. It is anonymous exactly
when it depends only on the multiset of the `n` ballots. So an anonymous rule
is represented here by `f : Multiset X → X`, and every definition below only
ever evaluates `f` at multisets with exactly `n` ballots: the values of `f`
elsewhere are never used. Because of anonymity the identity of the
manipulating voter and of the voters she observes is immaterial: only the
multiset `s` of the observed ballots and the multiset `u` of the unobserved
ballots matter.
-/

namespace TopsVote

universe v

variable {X : Type v}

/-- A preference of the source's domain: a complete and transitive relation
`R` on the alternatives (`R x y` reads "`x` is at least as good as `y`") with
a unique top, i.e. an alternative strictly preferred to every other one.
Indifference below the top is allowed. -/
structure Pref (X : Type v) where
  /-- weak preference -/
  R : X → X → Prop
  total : ∀ x y, R x y ∨ R y x
  trans : ∀ x y z, R x y → R y z → R x z
  /-- the unique top `τ(R)` -/
  top : X
  top_strict : ∀ y, y ≠ top → ¬ R y top

/-- Strict preference `x P y`, defined as in the source by `¬ y R x`. -/
def Pref.P (r : Pref X) (x y : X) : Prop := ¬ r.R y x

theorem Pref.refl (r : Pref X) (x : X) : r.R x x := (r.total x x).elim id id

/-- A preference given by a utility function with a unique maximiser. -/
def Pref.ofUtility (util : X → ℕ) (p : X) (hp : ∀ y, y ≠ p → util y < util p) :
    Pref X where
  R a b := util b ≤ util a
  total a b := Nat.le_total (util b) (util a)
  trans _ _ _ hab hbc := Nat.le_trans hbc hab
  top := p
  top_strict y hy := Nat.not_le.mpr (hp y hy)

/-- Winner monotonicity (WM) for `n` voters: if the profile consisting of the
ballot `a` and the other ballots `r` elects `x`, then `x` is still elected
after that voter switches her ballot to `x`. -/
def WinnerMonotone (n : ℕ) (f : Multiset X → X) : Prop :=
  ∀ (a : X) (r : Multiset X), Multiset.card r + 1 = n →
    f ({f ({a} + r)} + r) = f ({a} + r)

/-- Unanimity (U) for `n` voters. -/
def Unanimous (n : ℕ) (f : Multiset X → X) : Prop :=
  ∀ x : X, f (n • ({x} : Multiset X)) = x

/-- The report `q` is a safe manipulation for a voter with preference `r`
(and true top `r.top`) who observes the ballots `s` of some other voters:
it is safe (weakly better for every profile `u` of the unobserved voters) and
profitable (strictly better for some such `u`). The side condition says that
the voter, the observed and the unobserved voters are `n` voters in all. -/
def SafeManipulation (n : ℕ) (f : Multiset X → X) (r : Pref X)
    (s : Multiset X) (q : X) : Prop :=
  (∀ u : Multiset X, Multiset.card s + Multiset.card u + 1 = n →
      r.R (f ({q} + (s + u))) (f ({r.top} + (s + u)))) ∧
  (∃ u : Multiset X, Multiset.card s + Multiset.card u + 1 = n ∧
      r.P (f ({q} + (s + u))) (f ({r.top} + (s + u))))

/-- `f` is `k`-known-voter safely manipulable. -/
def KnownManipulable (n : ℕ) (f : Multiset X → X) (k : ℕ) : Prop :=
  ∃ (r : Pref X) (s : Multiset X) (q : X),
    Multiset.card s = k ∧ SafeManipulation n f r s q

open Classical in
/-- The RAT-degree: the least `k ∈ {0, …, n-1}` such that `f` is
`k`-known-voter safely manipulable, and the sentinel `n` if there is none. -/
noncomputable def ratDegree (n : ℕ) (f : Multiset X → X) : ℕ :=
  if h : ∃ k, k < n ∧ KnownManipulable n f k then Nat.find h else n

variable {n : ℕ} {f : Multiset X → X}

open Classical in
theorem ratDegree_eq_of {c : ℕ} (hc : c < n) (hm : KnownManipulable n f c)
    (hlt : ∀ k, k < c → ¬ KnownManipulable n f k) : ratDegree n f = c := by
  unfold ratDegree
  split
  · rw [Nat.find_eq_iff]
    exact ⟨⟨hc, hm⟩, fun k hk hkk => hlt k hk hkk.2⟩
  · rename_i h
    exact absurd ⟨c, hc, hm⟩ h

open Classical in
theorem not_manipulable_of_lt_ratDegree {k : ℕ} (hk : k < ratDegree n f)
    (hkn : k < n) : ¬ KnownManipulable n f k := by
  intro hm
  unfold ratDegree at hk
  split at hk
  · rw [Nat.lt_find_iff] at hk
    exact hk k (Nat.le_refl k) ⟨hkn, hm⟩
  · rename_i h
    exact h ⟨k, hkn, hm⟩

open Classical in
theorem ratDegree_le_of_manipulable {k : ℕ} (hkn : k < n)
    (hm : KnownManipulable n f k) : ratDegree n f ≤ k := by
  unfold ratDegree
  split
  · rw [Nat.find_le_iff]
    exact ⟨k, Nat.le_refl k, hkn, hm⟩
  · rename_i h
    exact absurd ⟨k, hkn, hm⟩ h

theorem ratDegree_eq_sentinel (h : ¬ ∃ k, k < n ∧ KnownManipulable n f k) :
    ratDegree n f = n := by
  unfold ratDegree
  split
  · rename_i h'
    exact absurd h' h
  · rfl

theorem val_of_eq {A B : Multiset X} {x : X} (h : f B = x) (e : A = B) : f A = x := by
  rw [e]
  exact h

/-- Multiset identities in the additive language. -/
macro "tops_ms" : tactic =>
  `(tactic| (try simp only [add_nsmul, one_nsmul, zero_nsmul, add_zero, zero_add]) <;>
      first | abel | rfl)

/-- Ballot counts. -/
macro "tops_cd" : tactic =>
  `(tactic| (try simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton,
      Multiset.card_zero, mul_one] at *) <;> omega)

end TopsVote

#print axioms TopsVote.Pref
#print axioms TopsVote.Pref.P
#print axioms TopsVote.Pref.refl
#print axioms TopsVote.Pref.ofUtility
#print axioms TopsVote.WinnerMonotone
#print axioms TopsVote.Unanimous
#print axioms TopsVote.SafeManipulation
#print axioms TopsVote.KnownManipulable
#print axioms TopsVote.ratDegree
#print axioms TopsVote.ratDegree_eq_of
#print axioms TopsVote.not_manipulable_of_lt_ratDegree
#print axioms TopsVote.ratDegree_le_of_manipulable
#print axioms TopsVote.ratDegree_eq_sentinel
#print axioms TopsVote.val_of_eq
