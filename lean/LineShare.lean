import LineRaw

namespace SplcMarket.Table
open Market KuhnLine
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] {n g : ℕ}
  (D : Table I J K) (e : Key I J K ≃ Fin n) (v : Point n g)

theorem price_fraction (i : I) (j : J) :
    D.priceQ (coordinates e v) i j = (D.share e v i j : ℚ) / D.divisor e v j := by
  let s := ∑ a : I, D.height * coordinates e v (.inr (.inr (a,j)))
  have hd : (0:ℚ) < D.den g := by exact_mod_cast D.den_pos g
  have hn : (0:ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have ec : (D.column e v j : ℚ) = s * D.den g := D.column_cast e v j
  have ok : D.column e v j ≤ D.den g ↔ s ≤ 1 := by
    rw [← Nat.cast_le (α:=ℚ),ec]
    simpa only [one_mul] using (mul_le_mul_iff_left₀ (b:=s) (c:=1) hd)
  rw [priceQ,balanceQ]
  change _ / max 1 s + (max 1 s - s) / _ = _
  by_cases le : D.column e v j ≤ D.den g
  · rw [max_eq_left (ok.mp le),share,divisor,ite_eq_left le,ite_eq_left le,
      Nat.cast_add,Nat.cast_mul,Nat.cast_sub le,ec,Nat.cast_mul,weights,raw_cast]
    field_simp
  · have hs := lt_of_not_ge (mt ok.mpr le)
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [max_eq_right hs.le,share,divisor,ite_eq_right le,ite_eq_right le,
      weights,raw_cast,ec,sub_self,zero_div,add_zero]
    field_simp

theorem share_total (j : J) : ∑ i, D.share e v i j = D.divisor e v j := by
  by_cases le : D.column e v j ≤ D.den g
  · simp only [share,divisor,ite_eq_left le,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,smul_eq_mul,← Finset.mul_sum,← mul_add]
    change _ * (D.column e v j + _) = _
    rw [Nat.add_sub_of_le le]
  simp only [share,divisor,ite_eq_right le]
  rfl

end SplcMarket.Table

#print axioms SplcMarket.Table.price_fraction
#print axioms SplcMarket.Table.share_total
