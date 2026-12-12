import IVDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Inverse

/-- Numerator in the recurrence of Kurz, Conjecture 1. -/
def kBound : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | m+3 => if (m+3)%2 = 0 then 2*kBound (m+2) else 8*kBound (m+2)-1

/-- Denominator in the recurrence of Kurz, Conjecture 1. -/
def lBound : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 5
  | m+3 => if (m+3)%2 = 0 then 2*lBound (m+2)+3 else 8*lBound (m+2)-2

noncomputable def ratio (m : ℕ) : ℝ := (kBound m : ℝ) / lBound m

-- The grid size is 4 or 16 modulo 60. Tracking the quotient gives
-- integral expressions for both terms of the recurrence in each case.
private theorem parameters {m : ℕ} (hm : 2 ≤ m) :
    (∃ a : ℕ, m%2 = 0 ∧ 2^(2*(m-1)) = 60*a+4 ∧
      kBound m = 28*a+2 ∧ lBound m = 74*a+5) ∨
    (∃ a : ℕ, m%2 = 1 ∧ 2^(2*(m-1)) = 60*a+16 ∧
      kBound m = 56*a+15 ∧ lBound m = 148*a+38) := by
  induction m, hm using Nat.le_induction with
  | base => exact Or.inl ⟨0, rfl, rfl, rfl, rfl⟩
  | succ m hm ih =>
    obtain ⟨p,rfl⟩ : ∃ p, m = p+2 := ⟨m-2,by omega⟩
    have grid : (2:ℕ)^(2*(p+3-1)) = 2^(2*(p+2-1))*4 := by
      rw [show 2*(p+3-1) = 2*(p+2-1)+2 by omega, pow_add]
      rfl
    have k : kBound (p+3) = if (p+3)%2 = 0 then
        2*kBound (p+2) else 8*kBound (p+2)-1 := by rw [kBound]
    have l : lBound (p+3) = if (p+3)%2 = 0 then
        2*lBound (p+2)+3 else 8*lBound (p+2)-2 := by rw [lBound]
    rw [show p+2+1=p+3 by rfl, grid, k, l]
    rcases ih with ⟨a,he,hg,hk,hl⟩ | ⟨a,ho,hg,hk,hl⟩
    · have odd : (p+3)%2 ≠ 0 := by omega
      rw [ite_eq_right odd, ite_eq_right odd, hg, hk, hl]
      exact Or.inr ⟨4*a, by omega, by omega, by omega, by omega⟩
    · have even : (p+3)%2 = 0 := by omega
      rw [ite_eq_left even, ite_eq_left even, hg, hk, hl]
      exact Or.inl ⟨4*a+1, even, by omega, by omega, by omega⟩

theorem ratio_one : ratio 1 = 1/2 := by
  norm_num [ratio, kBound, lBound]

theorem ratio_floor {m : ℕ} (hm : 1 ≤ m) : (14:ℝ)/37 ≤ ratio m := by
  by_cases h : m = 1
  · rw [h,ratio_one]
    norm_num
  rcases parameters (m:=m) (by omega) with ⟨a,_,_,hk,hl⟩ | ⟨a,_,_,hk,hl⟩ <;>
    rw [ratio,hk,hl] <;> push_cast <;>
    apply (le_div_iff₀ (by positivity)).mpr <;> linarith

theorem ratio_upper {m : ℕ} (hm : 2 ≤ m) : ratio m ≤ (2:ℝ)/5 := by
  rcases parameters hm with ⟨a,_,_,hk,hl⟩ | ⟨a,_,_,hk,hl⟩ <;>
    rw [ratio,hk,hl] <;> push_cast <;>
    apply (div_le_iff₀ (by positivity)).mpr <;> linarith [Nat.cast_nonneg (α:=ℝ) a]

private theorem scaled {N k l x W d : ℝ} {j b : ℤ} (hN : 0 < N) (hl : 0 < l)
    (gx : x*N = j) (gw : 2*W*N = b) (hw : 0 ≤ W)
    (hb : min (8*x - 4/15) (14/15) ≤ 4*W)
    (hW : 2*W ≤ d*(1+W)) (hj : (1/2-d)*(1+W) ≤ x) (hd : d < k/l) :
    (60*(j:ℝ)-2*N ≤ 15*b ∨ 7*N ≤ 15*b) ∧
    (2*l-k)*b < 2*k*N ∧ (l-2*k)*(2*N+b) < 4*l*j := by
  rw [← gx, ← gw]
  have hp : 0 < (1+W)*N := by positivity
  have hs := mul_lt_mul_of_pos_right ((lt_div_iff₀ hl).mp hd) hp
  constructor
  · rcases min_le_iff.mp hb with h | h
    · left
      linarith only [mul_le_mul_of_nonneg_right h hN.le]
    · right
      linarith only [mul_le_mul_of_nonneg_right h hN.le]
  constructor
  · linarith only [hs, mul_le_mul_of_nonneg_right hW (mul_pos hN hl).le]
  · linarith only [hs, mul_le_mul_of_nonneg_right hj (mul_pos hN hl).le]

-- Eliminate the alternative with large b using the bound on the total tail
-- power. The other alternative then rounds to a linear inequality for j.
private theorem even_case {a : ℕ} {j b : ℤ}
    (h : (60*(j:ℝ)-2*(60*a+4) ≤ 15*b ∨ 7*(60*(a:ℝ)+4) ≤ 15*b) ∧
      (2*(74*(a:ℝ)+5)-(28*a+2))*b < 2*(28*(a:ℝ)+2)*(60*a+4) ∧
      (74*(a:ℝ)+5-2*(28*a+2))*(2*(60*a+4)+b) < 4*(74*(a:ℝ)+5)*j) : False := by
  obtain ⟨hg,ht,hs⟩ := h
  have hb : b < 28*(a:ℤ)+2 := by
    by_contra! hn
    have hu : 28*(a:ℝ)+2 ≤ b := by exact_mod_cast hn
    linarith only [ht, mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 120*(a:ℝ)+8 by positivity)]
  have hi : 60*j - 2*(60*(a:ℤ)+4) ≤ 15*b ∨ 7*(60*(a:ℤ)+4) ≤ 15*b := by
    exact_mod_cast hg
  have hj : 2*(j:ℝ) ≤ 18*a+1 := by
    exact_mod_cast (show 2*j ≤ 18*(a:ℤ)+1 by omega)
  have hc : 4*(j:ℝ) - 8*a ≤ b := by
    exact_mod_cast (show 4*j - 8*(a:ℤ) ≤ b by omega)
  linarith only [hs, mul_le_mul_of_nonneg_left hj (show 0 ≤ 112*(a:ℝ)+8 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 18*(a:ℝ)+1 by positivity)]

private theorem odd_case {a : ℕ} {j b : ℤ}
    (h : (60*(j:ℝ)-2*(60*a+16) ≤ 15*b ∨ 7*(60*(a:ℝ)+16) ≤ 15*b) ∧
      (2*(148*(a:ℝ)+38)-(56*a+15))*b < 2*(56*(a:ℝ)+15)*(60*a+16) ∧
      (148*(a:ℝ)+38-2*(56*a+15))*(2*(60*a+16)+b) < 4*(148*(a:ℝ)+38)*j) : False := by
  obtain ⟨hg,ht,hs⟩ := h
  have hb : b < 28*(a:ℤ)+8 := by
    by_contra! hn
    have hu : 28*(a:ℝ)+8 ≤ b := by exact_mod_cast hn
    linarith only [ht, Nat.cast_nonneg (α:=ℝ) a, mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 240*(a:ℝ)+61 by positivity)]
  have hi : 60*j - 2*(60*(a:ℤ)+16) ≤ 15*b ∨ 7*(60*(a:ℤ)+16) ≤ 15*b := by
    exact_mod_cast hg
  have hj : 4*(j:ℝ) ≤ 36*a+8 := by
    exact_mod_cast (show 4*j ≤ 36*(a:ℤ)+8 by omega)
  have hc : 4*(j:ℝ) - 8*a - 2 ≤ b := by
    exact_mod_cast (show 4*j - 8*(a:ℤ) - 2 ≤ b by omega)
  linarith only [hs, mul_le_mul_of_nonneg_left hj (show 0 ≤ 112*(a:ℝ)+30 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 36*(a:ℝ)+8 by positivity)]

theorem rounded_bound {m : ℕ} (hm : 2 ≤ m) {x W d : ℝ}
    (gx : Grid (2 * (m-1)) x) (gw : Grid (2 * (m-1)) (2*W))
    (hx : 0 ≤ x) (hw : 0 ≤ W)
    (hb : min (8*x - 4/15) (14/15) ≤ 4*W)
    (hW : 2*W ≤ d*(1+W)) (hj : (1/2-d)*(1+W) ≤ x) :
    ratio m ≤ d := by
  by_contra! hd
  obtain ⟨j,hxj⟩ := gx
  obtain ⟨b,hwb⟩ := gw
  have h0 : (0:ℝ) ≤ j := by rw [← hxj]; positivity
  rcases parameters hm with ⟨a,_,hg,hk,hl⟩ | ⟨a,_,hg,hk,hl⟩
  · have hn : (2:ℝ)^(2*(m-1)) = 60*a+4 := by exact_mod_cast hg
    rw [hn] at hxj hwb
    rw [ratio,hk,hl] at hd
    push_cast at hd
    exact even_case (a:=a) (j:=j) (b:=b) (scaled (by positivity) (by positivity)
      hxj hwb hw hb hW hj hd)
  · have hn : (2:ℝ)^(2*(m-1)) = 60*a+16 := by exact_mod_cast hg
    rw [hn] at hxj hwb
    rw [ratio,hk,hl] at hd
    push_cast at hd
    exact odd_case (a:=a) (j:=j) (b:=b) (scaled (by positivity) (by positivity)
      hxj hwb hw hb hW hj hd)

end Inverse

#print axioms Inverse.ratio_one
#print axioms Inverse.ratio_floor
#print axioms Inverse.ratio_upper
#print axioms Inverse.rounded_bound
