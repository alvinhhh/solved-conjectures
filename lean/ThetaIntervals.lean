import Mathlib.Data.Nat.GCD.Basic

/-! Intervals in a word, indexed from zero and open on the right. -/
namespace ThetaWords

variable {α : Type*}

/-- A shift agrees at every pair of positions in the indicated interval. -/
def Run (w : ℕ → α) (l r p : ℕ) : Prop :=
  ∀ i : ℕ, l ≤ i → i + p < r → w i = w (i + p)

/-- The factor on [l,r) is fixed by reversal followed by the letter map. -/
def Mirror (τ : α → α) (w : ℕ → α) (l r : ℕ) : Prop :=
  ∀ i : ℕ, l ≤ i → i < r → w i = τ (w (r - 1 - i + l))

/-- The first 2k letters form a square and the rest a fixed word. -/
structure Rep (τ : α → α) (w : ℕ → α) (n k : ℕ) : Prop where
  pos : 0 < k
  size : 2 * k ≤ n
  sq : Run w 0 (2 * k) k
  tail : Mirror τ w (2 * k) n

/-- A common prefix and suffix enclose a fixed word. -/
structure Middle (τ : α → α) (w : ℕ → α) (n j : ℕ) : Prop where
  size : 2 * j ≤ n
  border : Run w 0 n (n - j)
  center : Mirror τ w j (n - j)

/-- The period forced by three square prefixes. -/
structure Shape (w : ℕ → α) (n a b c : ℕ) : Prop where
  dv : (2 * (b - a)) ∣ c
  per : Run w 0 n (2 * (b - a))
  large : b < 2 * (b - a)
  minimal : ∀ p : ℕ, 0 < p → Run w 0 n p → 2 * (b - a) ≤ p

variable {w : ℕ → α} {l r p i j : ℕ}

theorem Run.restrict (H : Run w l r p) (hl : l ≤ i) (hr : j ≤ r) : Run w i j p :=
  fun _ ha hb => H _ (le_trans hl ha) (lt_of_lt_of_le hb hr)

end ThetaWords

#print axioms ThetaWords.Run
#print axioms ThetaWords.Mirror
#print axioms ThetaWords.Rep
#print axioms ThetaWords.Middle
#print axioms ThetaWords.Shape
#print axioms ThetaWords.Run.restrict
