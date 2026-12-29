import BobExchange
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.FinsetOps

set_option autoImplicit false
set_option warningAsError true
namespace BobGame

abbrev Parts := Multiset ℕ

def Good (U : Parts) : Prop := ∀ r ∈ U, 0 < r

def Bounded (a : ℕ) (U : Parts) : Prop := ∀ r ∈ U, r ≤ a

/-- Future pool points under optimal play. The two players minimize
and maximize respectively. Opening a part scores no pool point. -/
structure Scores where
  A : Parts → ℕ → ℕ
  B : Parts → ℕ → ℕ
  a_nil : ∀ p, A 0 p = 0
  b_nil : ∀ p, B 0 p = 0
  a_pool : ∀ U p, Good U → A U (p+1) ≤ B U p
  b_pool : ∀ U p, Good U → U ≠ 0 → 1 + A U p ≤ B U (p+1)
  a_open : ∀ r U p, 0 < r → Good U → A (r ::ₘ U) p ≤ B U (p + (r-1))
  b_open : ∀ r U p, 0 < r → Good U → A U (p + (r-1)) ≤ B (r ::ₘ U) p
  a_best : ∀ U p, Good U → U ≠ 0 →
    (∃ q, p = q+1 ∧ A U p = B U q) ∨
    (∃ r V, U = r ::ₘ V ∧ A U p = B V (p + (r-1)))
  b_best : ∀ U p, Good U → U ≠ 0 →
    (∃ q, p = q+1 ∧ B U p = 1 + A U q) ∨
    (∃ r V, U = r ::ₘ V ∧ B U p = A V (p + (r-1)))

def Pool (s : Scores) : Prop :=
  ∀ U p, Good U → U ≠ 0 → s.B U (p+1) = 1 + s.A U p

def Rush (s : Scores) : Prop :=
  ∀ U p, Good U → s.A U p ≤ U.card - 1

def LargestBelow (s : Scores) (n : ℕ) : Prop :=
  ∀ a U, 3 ≤ a → Good U → Bounded a U → U.card < n → s.B (a ::ₘ U) 0 = s.A U (a-1)

def delta (Q : List ℕ) (e : ℕ) : List ℤ :=
  (Q.map (fun r => (r : ℤ)-2)) ++ List.replicate e (-2)

def Prefix (s : Scores) : Prop :=
  ∀ U p, Good U →
    U.card - 1 ≤ s.A U p ∨
    ∃ (Q : List ℕ) (e : ℕ) (R : Parts), U = (Q : Parts) + R ∧ R ≠ 0 ∧
      (p : ℤ) + (delta Q e).sum = -1 ∧
      s.A U p = Q.length + e - 1 + s.B R 0

def Exhaust (s : Scores) : Prop :=
  ∀ (Q : List ℕ) (e p : ℕ) (R : Parts), Good ((Q : Parts) + R) → R ≠ 0 →
    (p : ℤ) + (delta Q e).sum = -1 →
    s.A ((Q : Parts) + R) p ≤ Q.length + e - 1 + s.B R 0

def Resume (s : Scores) : Prop :=
  ∀ (Q : List ℕ) (e p q : ℕ) (R : Parts), Good ((Q : Parts) + R) →
    (p : ℤ) + (delta Q e).sum = (q : ℤ) →
    s.A ((Q : Parts) + R) p ≤ Q.length + e + s.A R q

end BobGame
