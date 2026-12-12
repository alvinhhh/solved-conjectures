import LineSpend

namespace SplcMarket.Table
open KuhnLine Market

theorem tsub_word (x y : ℕ) :
    ((x-y : ℕ) : ℚ) = max ((x:ℚ)-y) 0 := by
  rcases le_total y x with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,
    max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] {n g : ℕ}
  (D : Table I J K) (e : Key I J K ≃ Fin n) (v : Point n g)

def flow (i a : I) (j : J) : ℕ :=
  D.share e v a j * (D.amountWord e v i j - D.amountWord e v a j)

def incomingQ (w : Key I J K → ℚ) (i a : I) (j : J) :=
  D.priceQ w a j * max (D.levelQ w i j - D.levelQ w a j) 0

def priceFlag (i : I) (j : J) :=
  let z := D.raw e v (.inr (.inr (i,j)))
  let C := Fintype.card I * D.tick g D.B
  decide (D.den g * (D.share e v i j * C + ∑ a, D.flow e v i a j) <
    z * D.divisor e v j * C + D.den g * ∑ a, D.flow e v a i j)

theorem share_cast (i : I) (j : J) :
    (D.share e v i j : ℚ) = D.priceQ (coordinates e v) i j * D.divisor e v j := by
  rw [D.price_fraction,div_mul_cancel₀]
  exact_mod_cast (D.divisor_pos e v j).ne'

variable [LinearOrder K] {D : Table I J K} (h : D.Valid)
include h

theorem Valid.flow_cast (i a : I) (j : J) :
    (D.flow e v i a j : ℚ) =
      D.incomingQ (coordinates e v) i a j * (D.divisor e v j * (D.den g : ℚ)) := by
  rw [flow,Nat.cast_mul,D.share_cast,tsub_word,h.amount_word,h.amount_word,← sub_mul,incomingQ]
  have hd : (0:ℚ) ≤ D.den g := Nat.cast_nonneg _
  have mx (x : ℚ) : max (x*D.den g) 0 = max x 0 * D.den g := by
    rw [max_mul_of_nonneg _ _ hd,zero_mul]
  rw [mx]
  ring

theorem Valid.price_flag (i : I) (j : J) :
    D.priceFlag e v i j = true ↔
      D.updateQ (coordinates e v) (.inr (.inr (i,j))) < coordinates e v (.inr (.inr (i,j))) := by
  have hd : (0:ℚ) < D.den g := by exact_mod_cast D.den_pos g
  have hf : (0:ℚ) < D.divisor e v j := by exact_mod_cast D.divisor_pos e v j
  have hC : (0:ℚ) < Fintype.card I * D.B := mul_pos (by exact_mod_cast Fintype.card_pos) h.sum_pos
  simp only [priceFlag,decide_eq_true_eq,updateQ]
  rw [div_lt_iff₀ D.height_pos,← lt_sub_iff_add_lt',div_lt_iff₀ hC,
    Finset.sum_sub_distrib,← Nat.cast_lt (α:=ℚ)]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,h.flow_cast,D.share_cast,
    h.tick_total,D.raw_cast,← Finset.sum_mul]
  conv_rhs => rw [← mul_lt_mul_iff_left₀ (mul_pos hf (mul_pos hd hd))]
  unfold incomingQ
  constructor <;> intro h₁ <;> linarith only [h₁]

end SplcMarket.Table

#print axioms SplcMarket.Table.tsub_word
#print axioms SplcMarket.Table.flow
#print axioms SplcMarket.Table.incomingQ
#print axioms SplcMarket.Table.priceFlag
#print axioms SplcMarket.Table.share_cast
#print axioms SplcMarket.Table.Valid.flow_cast
#print axioms SplcMarket.Table.Valid.price_flag
