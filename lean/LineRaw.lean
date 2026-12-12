import LineScale

/-! Integer words for the local computation. Each coordinate has the same
common denominator except for retracted prices, which have one per column. -/
namespace SplcMarket.Table
open Market KuhnLine

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] {n g : ℕ}
  (D : Table I J K) (e : Key I J K ≃ Fin n) (v : Point n g)

def raw (t : Key I J K) : ℕ := D.unit g * (v (e t)).val

def fillWord (i : I) (j : J) (k : K) : ℕ :=
  min (D.raw e v (.inl (i,j,k))) (D.tick g (D.len j k))

def multiWord (i : I) : ℕ :=
  min (D.raw e v (.inr (.inl i))) (D.tick g D.cap)

def amountWord (i : I) (j : J) : ℕ := ∑ k, D.fillWord e v i j k

def weights (i : I) (j : J) : ℕ := D.raw e v (.inr (.inr (i,j)))
def column (j : J) : ℕ := ∑ i, D.weights e v i j

def divisor (j : J) : ℕ :=
  if D.column e v j ≤ D.den g then Fintype.card I * D.den g else D.column e v j

def share (i : I) (j : J) : ℕ :=
  if D.column e v j ≤ D.den g then
    Fintype.card I * D.weights e v i j + (D.den g - D.column e v j)
  else D.weights e v i j

theorem divisor_pos (j : J) : 0 < D.divisor e v j := by
  have := D.den_pos g
  rw [divisor]
  split
  · exact Nat.mul_pos Fintype.card_pos this
  · omega

theorem raw_cast (t : Key I J K) :
    (D.raw e v t : ℚ) = D.height * coordinates e v t * D.den g := by
  rw [raw,Nat.cast_mul,unit_cast,coordinates]
  ring

theorem column_cast (j : J) :
    (D.column e v j : ℚ) =
      (∑ i, D.height * coordinates e v (.inr (.inr (i,j)))) * D.den g := by
  simp only [column,weights,Nat.cast_sum,raw_cast,Finset.sum_mul]

variable [LinearOrder K] {D : Table I J K} (h : D.Valid)
include h

theorem Valid.fill_word (i : I) (j : J) (k : K) :
    (D.fillWord e v i j k : ℚ) = D.fillQ (coordinates e v) i j k * D.den g := by
  rw [fillWord, Nat.cast_min,raw_cast,h.tick_length,fillQ,min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]

theorem Valid.multi_word (i : I) :
    (D.multiWord e v i : ℚ) = D.multiplierQ (coordinates e v) i * D.den g := by
  rw [multiWord,Nat.cast_min,raw_cast,h.tick_cap,multiplierQ,min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]

theorem Valid.amount_word (i : I) (j : J) :
    (D.amountWord e v i j : ℚ) = D.levelQ (coordinates e v) i j * D.den g := by
  simp only [amountWord,Nat.cast_sum,h.fill_word,levelQ,Finset.sum_mul]

end SplcMarket.Table

#print axioms SplcMarket.Table.raw
#print axioms SplcMarket.Table.fillWord
#print axioms SplcMarket.Table.multiWord
#print axioms SplcMarket.Table.amountWord
#print axioms SplcMarket.Table.weights
#print axioms SplcMarket.Table.column
#print axioms SplcMarket.Table.divisor
#print axioms SplcMarket.Table.share
#print axioms SplcMarket.Table.divisor_pos
#print axioms SplcMarket.Table.raw_cast
#print axioms SplcMarket.Table.column_cast
#print axioms SplcMarket.Table.Valid.fill_word
#print axioms SplcMarket.Table.Valid.multi_word
#print axioms SplcMarket.Table.Valid.amount_word
