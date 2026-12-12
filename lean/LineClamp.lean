import LineShare

namespace SplcMarket.Table
open KuhnLine Market

theorem clip_falls (z c a : ℚ) (hc : 0 ≤ c) :
    max 0 (min (min z c + a) c) < z ↔ c < z ∨ (0 < z ∧ a < 0) := by
  rw [max_lt_iff,min_lt_iff]
  rcases lt_or_ge c z with hz|hz
  · simp [hz,hc.trans_lt hz]
  rw [min_eq_left hz]
  simp [not_lt.mpr hz]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] {n g : ℕ}
  (D : Table I J K) (e : Key I J K ≃ Fin n) (v : Point n g)

def fillFlag (i : I) (j : J) (k : K) :=
  let z := D.raw e v (.inl (i,j,k))
  decide (D.tick g (D.len j k) < z ∨
    0 < z ∧ D.tick g (D.slope i j k) * D.divisor e v j < D.multiWord e v i * D.share e v i j)

theorem raw_pos (t : Key I J K) :
    0 < D.raw e v t ↔ 0 < D.height * coordinates e v t := by
  have hd : (0:ℚ) < D.den g := by exact_mod_cast D.den_pos g
  rw [← Nat.cast_pos (α:=ℚ),raw_cast,mul_pos_iff_of_pos_right hd]

theorem raw_lt (t : Key I J K) {a : ℚ} (ha : (D.tick g a : ℚ) = a * D.den g) :
    D.tick g a < D.raw e v t ↔ a < D.height * coordinates e v t := by
  have hd : (0:ℚ) < D.den g := by exact_mod_cast D.den_pos g
  rw [← Nat.cast_lt (α:=ℚ),ha,raw_cast,mul_lt_mul_iff_left₀ hd]

variable [LinearOrder K] {D : Table I J K} (h : D.Valid)
include h

theorem Valid.fill_flag (i : I) (j : J) (k : K) :
    D.fillFlag e v i j k = true ↔
      D.updateQ (coordinates e v) (.inl (i,j,k)) < coordinates e v (.inl (i,j,k)) := by
  have hd : (0:ℚ) < D.den g := by exact_mod_cast D.den_pos g
  have hf : (0:ℚ) < D.divisor e v j := by exact_mod_cast D.divisor_pos e v j
  simp only [fillFlag,decide_eq_true_eq,D.raw_lt e v _ (h.tick_length g j k),
    raw_pos,updateQ,div_lt_iff₀ D.height_pos]
  rw [mul_comm (coordinates _ _ _) D.height,fillQ,clip_falls _ _ _ (h.nonneg j k),
    sub_neg,D.price_fraction,← mul_div_assoc,lt_div_iff₀ hf,← Nat.cast_lt (α:=ℚ),
    Nat.cast_mul,Nat.cast_mul,h.tick_rate,h.multi_word]
  rw [mul_right_comm (D.slope i j k),mul_right_comm (D.multiplierQ _ i),
    mul_lt_mul_iff_left₀ hd]

end SplcMarket.Table

#print axioms SplcMarket.Table.clip_falls
#print axioms SplcMarket.Table.fillFlag
#print axioms SplcMarket.Table.raw_pos
#print axioms SplcMarket.Table.raw_lt
#print axioms SplcMarket.Table.Valid.fill_flag
