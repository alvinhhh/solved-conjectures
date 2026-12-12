import LineColor

namespace SplcMarket.Table
open Market KuhnLine

theorem floor_ratio (x : ℚ) (Q a b : ℕ) (h : x = (a:ℚ) / b) :
    floorQ Q x = ((Q*a/b : ℕ) : ℚ) / Q := by
  rw [h,floorQ,mul_comm ((a:ℚ)/b),← mul_div_assoc,← Nat.cast_mul,
    Rat.natFloor_natCast_div_natCast]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] {n g : ℕ}
  (D : Table I J K) (e : Key I J K ≃ Fin n) (v : Point n g) (Q : ℕ)

def pay (i : I) (j : J) : ℕ := Q * D.share e v i j / D.divisor e v j
def fund (i : I) (j : J) : ℕ := ∑ k, Q * D.fillWord e v i j k / D.den g

def priceTicks [DecidableEq I] (u i : I) (j : J) : ℕ :=
  D.pay e v Q i j + if i = u then Q - ∑ a, D.pay e v Q a j else 0

def fundTicks (j : J) : ℕ := Finset.univ.sup fun i => D.fund e v Q i j

theorem pay_le (j : J) : (∑ i, D.pay e v Q i j) ≤ Q := by
  apply (Nat.le_of_mul_le_mul_right _ (D.divisor_pos e v j))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i, Q * D.share e v i j :=
      Finset.sum_le_sum (fun i _ => Nat.div_mul_le_self _ _)
    _ = _ := by rw [← Finset.mul_sum,D.share_total]

theorem pay_eq (i : I) (j : J) :
    floorQ Q (D.priceQ (coordinates e v) i j) = (D.pay e v Q i j : ℚ) / Q :=
  floor_ratio _ _ _ _ (D.price_fraction e v i j)

theorem price_ticks [DecidableEq I] (u i : I) (j : J) {ε : ℚ}
    (hp : 0 < D.precisionQ ε) :
    (D.priceTicks e v (D.precisionQ ε) u i j : ℚ) / D.precisionQ ε =
      D.roundedPrice ε (coordinates e v) u i j := by
  have hq : (D.precisionQ ε : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold priceTicks roundedPrice
  simp only [D.pay_eq e v, Nat.cast_add,add_div]
  split
  · rw [Nat.cast_sub (D.pay_le e v _ j),Nat.cast_sum,sub_div,div_self hq,Finset.sum_div]
  rw [Nat.cast_zero,zero_div]

variable [LinearOrder K] {D : Table I J K} (h : D.Valid)
include h

theorem Valid.fund_eq (i : I) (j : J) (ε : ℚ) :
    (D.fund e v (D.precisionQ ε) i j : ℚ) / D.precisionQ ε =
      D.roundedLevel ε (coordinates e v) i j := by
  rw [fund,Nat.cast_sum,Finset.sum_div,roundedLevel]
  apply Finset.sum_congr rfl
  intro k _
  symm
  apply floor_ratio
  rw [h.fill_word, mul_div_cancel_right₀]
  exact_mod_cast (D.den_pos g).ne'

theorem Valid.fund_ticks (j : J) (ε : ℚ) :
    (D.fundTicks e v (D.precisionQ ε) j : ℚ) / D.precisionQ ε =
      D.topLevel ε (coordinates e v) j := by
  apply le_antisymm
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun a => D.fund e v (D.precisionQ ε) a j)
    rw [fundTicks,hi,h.fund_eq]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem
      (fun a => D.roundedLevel ε (coordinates e v) a j) (Finset.mem_univ i))
  · apply Finset.max'_le
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [← h.fund_eq e v i j ε]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.le_sup (f:=fun a => D.fund e v (D.precisionQ ε) a j) (Finset.mem_univ i)))
        (Nat.cast_nonneg _)

end SplcMarket.Table

#print axioms SplcMarket.Table.floor_ratio
#print axioms SplcMarket.Table.pay
#print axioms SplcMarket.Table.fund
#print axioms SplcMarket.Table.priceTicks
#print axioms SplcMarket.Table.fundTicks
#print axioms SplcMarket.Table.pay_le
#print axioms SplcMarket.Table.pay_eq
#print axioms SplcMarket.Table.price_ticks
#print axioms SplcMarket.Table.Valid.fund_eq
#print axioms SplcMarket.Table.Valid.fund_ticks
