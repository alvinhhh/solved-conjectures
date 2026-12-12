import LineProblem
import SplcSize

namespace KuhnLine.Code

theorem bits_bound {p R a : ℕ} (hp : 0 < p) (ha : 0 < a) (h : p ≤ R^a) :
    bits p ≤ bits R * a := by
  apply (Nat.log2_lt hp.ne').mpr
  rw [pow_mul]
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_left Nat.lt_log2_self ha.ne')

end KuhnLine.Code

namespace SplcMarket.Schedule
open KuhnLine Market
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  {n m R : ℕ} {S : Schedule I J m} {ε : ℚ}

/-- Length of the two End-of-Line words in terms of the original
counts and a binary bound on the original slopes, budgets and error. -/
theorem Valid.bit_bound [NeZero S.pieces.width] (h : S.Valid) (he : 0 < ε)
    (hs : S.InputSize ε R) (e : Key I J (Fin S.pieces.width) ≃ Fin n) :
    let N := Fintype.card I
    let M := Fintype.card J
    let T := N * (M * (N*m + 1)) + (N + N*M)
    Code.width n (S.pieces.common.resolution ε) ≤
      T * (Code.bits R * ((2*N+2)*62)) + T*T := by
  let N := Fintype.card I
  let M := Fintype.card J
  have sz := (h.parameter_bounds hs).parameters.2.1
  rw [← pow_mul] at sz
  have b := Code.bits_bound (h.pieces_valid.common_valid.resolution_pos he)
    (by positivity) sz
  have hn := Fintype.card_congr e
  simp only [Key,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hn
  have len : S.pieces.width ≤ N*m+1 := by
    simpa only [Fintype.card_fin] using S.pieces.width_bound
  have hn' : n ≤ N * (M * (N*m+1)) + (N + N*M) := by
    rw [← hn]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ len)) _
  exact Nat.add_le_add (Nat.mul_le_mul hn' b) (Nat.mul_le_mul hn' hn')

end SplcMarket.Schedule

#print axioms KuhnLine.Code.bits_bound
#print axioms SplcMarket.Schedule.Valid.bit_bound
