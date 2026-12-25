import MixedPrefix
import MixedLower

/-!
Prefix plans in the formula for singletons and pairs. The list s is the
chosen initial segment, with the phase of size one added separately.
-/
namespace MixedFormula

open MixedPrefix

/-- Exact number of pool moves needed to obtain the extra opening. -/
theorem admissible_prefix (s : List ℕ) (A : ℕ) :
    (odds s < A ↔ ∃ x ≤ A, Plan (1 :: s) x ((s.sum + 1 - A + 1) / 2)) ∧
    ∀ x e, x ≤ A → Plan (1 :: s) x e →
        odds s < A ∧ ((s.sum + 1 - A + 1) / 2) ≤ e := by
  have ho : odds (1 :: s) = odds s + 1 := by simp [odds, Nat.add_comm]
  have hn : needed (1 :: s) A = (s.sum + 1 - A + 1) / 2 := by
    simp [needed, Nat.add_comm]
  have p := prefix_optimum (1 :: s) A
  rw [ho, hn] at p
  exact p

/-- The completed prefix and an immediate opening on each following
Alice turn give the stated bound, provided a part remains to open. -/
theorem rush_bound (K j X R A e m before after : ℤ)
    (he : e = MixedLower.q R A) (hm : m = K - X - j - 1)
    (hp : 1 ≤ m) (hb : before = X + e - j - 1)
    (ha : after ≤ max (m - 1) 0) :
    K + before + after ≤ MixedLower.F K j (MixedLower.q R A) := by
  unfold MixedLower.F
  omega

end MixedFormula

#print axioms MixedFormula.admissible_prefix
#print axioms MixedFormula.rush_bound
