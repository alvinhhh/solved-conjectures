import LineClamp

namespace SplcMarket.Table
open KuhnLine Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] {n g : ℕ}
  (D : Table I J K) (e : Key I J K ≃ Fin n) (v : Point n g)

def allDiv := ∏ j, D.divisor e v j

def otherDiv [DecidableEq J] (j : J) :=
  ∏ a ∈ Finset.univ.erase j, D.divisor e v a

theorem all_pos : 0 < D.allDiv e v :=
  Finset.prod_pos fun j _ => D.divisor_pos e v j

variable [DecidableEq J]

theorem split_div (j : J) :
    D.divisor e v j * D.otherDiv e v j = D.allDiv e v :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ j)

def spending (i : I) :=
  ∑ j, D.share e v i j * D.amountWord e v i j * D.otherDiv e v j

def multiplierFlag (i : I) :=
  let z := D.raw e v (.inr (.inl i))
  decide (D.tick g D.cap < z ∨
    0 < z ∧ D.spending e v i < D.tick g (D.budget i) * D.allDiv e v)

variable [LinearOrder K] {D : Table I J K} (h : D.Valid)
include h

theorem Valid.spending_eq (i : I) :
    (D.spending e v i : ℚ) =
      (∑ j, D.priceQ (coordinates e v) i j * D.levelQ (coordinates e v) i j) *
        D.den g * D.allDiv e v := by
  rw [spending,Nat.cast_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf : (0:ℚ) < D.divisor e v j := by exact_mod_cast D.divisor_pos e v j
  rw [← D.split_div e v j,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    h.amount_word,D.price_fraction]
  field_simp

theorem Valid.multiplier_flag (i : I) :
    D.multiplierFlag e v i = true ↔
      D.updateQ (coordinates e v) (.inr (.inl i)) < coordinates e v (.inr (.inl i)) := by
  have hd : (0:ℚ) < D.den g := by exact_mod_cast D.den_pos g
  have hf : (0:ℚ) < D.allDiv e v := by exact_mod_cast D.all_pos e v
  simp only [multiplierFlag,decide_eq_true_eq,D.raw_lt e v _ (h.tick_cap g),
    raw_pos,updateQ,div_lt_iff₀ D.height_pos]
  rw [mul_comm (coordinates _ _ _) D.height,multiplierQ,clip_falls _ _ _ h.mult_cap.le,
    sub_neg,← Nat.cast_lt (α:=ℚ),Nat.cast_mul,h.spending_eq,h.tick_budget,
    mul_lt_mul_iff_left₀ hf,mul_lt_mul_iff_left₀ hd]

end SplcMarket.Table

#print axioms SplcMarket.Table.allDiv
#print axioms SplcMarket.Table.otherDiv
#print axioms SplcMarket.Table.all_pos
#print axioms SplcMarket.Table.split_div
#print axioms SplcMarket.Table.spending
#print axioms SplcMarket.Table.multiplierFlag
#print axioms SplcMarket.Table.Valid.spending_eq
#print axioms SplcMarket.Table.Valid.multiplier_flag
