import CubicBasic
import RowsPatterns

/-! The zero rank of a one is the number of zeros strictly before it.
Out-of-range indices return the total number of zeros. -/
namespace BinomialRows.Cubic

abbrev Bits := List (Fin 2)

def rank : Bits → ℕ → ℕ
  | [], _ => 0
  | a :: w, i => if a = 0 then rank w i + 1 else if i = 0 then 0 else rank w (i-1)

def Ranks (w : Bits) (r N : ℕ) (P : ℕ → ℕ) : Prop :=
  occ [0] w = N ∧ occ [1] w = r ∧ ∀ i, i < r → rank w i = P i

theorem word_length (w : Bits) : w.length = occ [0] w + occ [1] w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
      simp +decide [occ, ih] <;> omega

theorem rank_append (v w : Bits) (i : ℕ) :
    rank (v ++ w) i =
      if i < occ [1] v then rank v i
      else occ [0] v + rank w (i - occ [1] v) := by
  induction v generalizing i with
  | nil => simp [occ]
  | cons a v ih =>
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl
    · simp +decide [rank, occ, ih]
      split <;> omega
    · cases i with
      | zero => simp +decide [rank, occ]
      | succ i => simp +decide [rank, occ, ih]

theorem counts_append (a : Fin 2) (v w : Bits) :
    occ [a] (v ++ w) = occ [a] v + occ [a] w := by
  simp only [occ_one, List.count_append]

end BinomialRows.Cubic
