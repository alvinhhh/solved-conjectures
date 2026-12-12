import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix

namespace WordsLower

def Match {α : Type} (w : ℕ → α) (s p m : ℕ) : Prop :=
  ∀ i < m, w (s + i) = w (s + p + i)

def Image {α β : Type} (h : α → List β) (w : ℕ → α) (v : ℕ → β) : Prop :=
  ∀ n, ∀ i, ((List.range n).map w |>.flatMap h)[i]? ≠ none →
    ((List.range n).map w |>.flatMap h)[i]? = some (v i)

def Bifix {α β : Type} (h : α → List β) : Prop :=
  (∀ a b u v, h a ++ u = h b ++ v → a = b) ∧
  (∀ a b u v, u ++ h a = v ++ h b → a = b)

def Upper {α : Type} (w : ℕ → α) (a b : ℕ) : Prop :=
  0 < b ∧ ∀ k : ℕ, 0 < k → ∃ N, ∀ s p m, 0 < p → N ≤ p+m →
    Match w s p m → b*k*(p+m) ≤ (a*k+b)*p

def Lower {α : Type} (v : ℕ → α) (c e : ℕ) : Prop :=
  0 < e ∧ ∀ N : ℕ, ∃ s p m, 0 < p ∧ N ≤ p+m ∧ Match v s p m ∧ c*p ≤ e*(p+m)

def Goal (d : ℕ) : Prop :=
  ∀ r t : ℕ, r < 2*d*t →
    ∃ (w : ℕ → Fin (d+1)) (h : Fin (d+1) → List Bool) (v : ℕ → Bool) (a b c e : ℕ),
      Bifix h ∧ Function.Injective (List.flatMap h) ∧ Image h w v ∧
      Upper w a b ∧ Lower v c e ∧ r*a*e < t*c*b

end WordsLower
