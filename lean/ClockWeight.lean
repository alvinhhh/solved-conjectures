import ClockCenter

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset

theorem pref_back (f : ℕ → ℚ) {l r : ℕ} (h : l ≤ r) :
    pref f r - pref f l = ∑ i ∈ range (r-l), f (r-1-i) := by
  rw [pref_span f h, ← sum_range_reflect (fun i => f (l+i)) (r-l)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show l+(r-l-1-i)=r-1-i by omega]

private theorem transfer_pair (w : ℕ → ℚ) {n a b : ℕ} (hab : a+b=n+1) :
    pref (pairAt w n) a = pref w a + (pref w (n+1) - pref w b) := by
  rw [pref_back w (by omega : b ≤ n+1), Nat.add_sub_cancel,
    show n+1-b=a by omega]
  simp only [pref, pairAt, sum_add_distrib]

/-- Sum by reflection about the center, allowing a double middle term. -/
theorem pair_total (w : ℕ → ℚ) {n a b : ℕ} (hab : a+b=n+1) :
    pref (pairAt w n) a + pref (pairAt w n) b = 2 * pref w (n+1) := by
  rw [transfer_pair w hab, transfer_pair w (show b+a=n+1 by omega)]
  ring

theorem side_total {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    pref (pref (side r)) j = side (r+1) 0 - side (r+1) j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pref_step, ih, ← side_drop hr]; ring

/-- Reflection with indices summing to one more than the half length. -/
def NegativePairs (h : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ h → side h j + side h (h+1-j) < 0

private def weighted (h : ℕ) (f : ℕ → ℚ) (i : ℕ) :=
  if i = h then 0 else (2*(h:ℚ)-2*i-1) * f i

private theorem half_weight_sum {r : ℕ} (hr : 1 ≤ r) :
    pref (weighted (r+1) (pref (side r))) (r+1+1) =
      (2*((r:ℚ)+1)+1) * side (r+1) 0 := by
  let f := side (r+1)
  let z (i : ℕ) := (2*((r:ℚ)+1)-2*i+1) * f i
  have hz : ∑ i ∈ range (r+1), weighted (r+1) (pref (side r)) i =
      ∑ i ∈ range (r+1), ((z i - z (i+1)) - 2*f i) := by
    apply sum_congr rfl
    intro i hi
    rw [weighted, ite_eq_right (mem_range.mp hi).ne, ← side_drop hr i]
    simp only [z, f, Nat.cast_add, Nat.cast_one]
    ring
  rw [pref_step, show weighted (r+1) (pref (side r)) (r+1) = 0 by simp [weighted],
    add_zero, pref, hz, sum_sub_distrib, ← Finset.mul_sum]
  have ht : ∑ i ∈ range (r+1), (z i-z (i+1)) = z 0 - z (r+1) := by
    rw [sum_sub_distrib, ← neg_sub, ← sum_sub_distrib, sum_range_sub, neg_sub]
  rw [ht]
  have hm := side_mean (h:=r+1) (by omega)
  unfold pref at hm
  simp only [z, f, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  linarith

private theorem mirrored_bound {r i : ℕ} (neg : NegativePairs r)
    (hi : 1 ≤ i) (hi' : 2*i < r+1) :
    pref (side r) (r+1-i) ≤ pref (side r) (i+1) := by
  have h := pair_span (side r) (l:=i+1) (r:=r+1-i) (by omega)
  have hs : ∑ j ∈ range (r+1-i-(i+1)),
      (side r (i+1+j)+side r (r+1-i-1-j)) ≤ 0 := by
    apply sum_nonpos
    intro j hj
    rw [mem_range] at hj
    rw [show r+1-i-1-j=r+1-(i+1+j) by omega]
    exact (neg (i+1+j) (by omega) (by omega)).le
  linarith

private theorem weight_pair {r : ℕ} (hr : 1 ≤ r) (neg : NegativePairs r)
    (i : ℕ) (hi : 2*i ≤ r+1) :
    pairAt (weighted (r+1) (pref (side r))) (r+1) i ≤
      2*((r:ℚ)+1) * pref (side r) i := by
  by_cases hzero : i=0
  · subst i
    simp [pairAt, weighted]
  have hpos : 1 ≤ i := by omega
  have hir : i ≤ r := by omega
  have sh := side_shape hr
  have hn := sh.positive i hpos hir
  rw [pairAt, weighted, weighted, ite_eq_right (by omega : i ≠ r+1),
    ite_eq_right (by omega : r+1-i ≠ r+1), Nat.cast_sub (by omega : i ≤ r+1), Nat.cast_succ]
  rcases hi.eq_or_lt with he|he
  · rw [show r+1-i=i by omega]
    have he' : 2 * (i:ℚ) = r+1 := by exact_mod_cast he
    nlinarith
  have ha := mirrored_bound neg hpos he
  rw [pref_step] at ha
  have hb : (i:ℚ)*side r i ≤ pref (side r) i := by
    have v : (∑ _j ∈ range i, side r i) ≤ ∑ j ∈ range i, side r j :=
      sum_le_sum (fun j hj => seq_anti sh.down (mem_range.mp hj).le hir)
    simpa only [pref, sum_const, card_range, nsmul_eq_mul] using v
  have hiq : (1:ℚ) ≤ i := by exact_mod_cast hpos
  have hw : (0:ℚ) ≤ 2*i-1 := by linarith
  have he' : (2*(i:ℚ)-1)*side r i ≤ 2*pref (side r) i := by
    rcases le_total 0 (side r i) with hs|hs
    · linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos hw hs).trans (by positivity)
  linarith [mul_le_mul_of_nonneg_left ha hw]

private theorem weighted_left {r : ℕ} (hr : 1 ≤ r) (neg : NegativePairs r)
    {j : ℕ} (hj : 2*j ≤ r+3) :
    pref (pairAt (weighted (r+1) (pref (side r))) (r+1)) j ≤
    2*((r:ℚ)+1) * pref (pref (side r)) j := by
  rw [pref, pref, Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  exact weight_pair hr neg i (by omega)

/-- The center of the reflected list is strictly negative. -/
theorem middle_negative {r : ℕ} (hr : 1 ≤ r) (neg : NegativePairs r)
    {a b : ℕ} (hab : a+b=r+2) (hab' : a ≤ b) (hba : b ≤ a+1) :
    side (r+1) a + side (r+1) b < 0 := by
  have h := pair_total (weighted (r+1) (pref (side r))) (n:=r+1) hab
  rw [half_weight_sum hr] at h
  have w := add_le_add (weighted_left hr neg (j:=a) (by omega))
    (weighted_left hr neg (j:=b) (by omega))
  rw [h, side_total hr, side_total hr] at w
  have hp := (side_shape (h:=r+1) (by omega)).positive 1 le_rfl (by omega)
  rw [pref, sum_range_one] at hp
  by_contra! hc
  linarith [mul_nonneg (show (0:ℚ) ≤ r+1 by positivity) hc]

#print axioms pref_back
#print axioms pair_total
#print axioms side_total
#print axioms NegativePairs
#print axioms middle_negative
end BernoulliClock
