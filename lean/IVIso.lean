import IVTak

namespace Inverse

private theorem grid_double {n : ℕ} {x : ℝ} (gx : Grid (n+1) x) : Grid n (2*x) := by
  obtain ⟨j,hj⟩ := gx
  exact ⟨j, by rw [← hj, pow_succ]; ring⟩

private theorem grid_flip {n : ℕ} {x : ℝ} (gx : Grid n x) : Grid n (1-x) := by
  obtain ⟨j,hj⟩ := gx
  refine ⟨2^n-j, ?_⟩
  rw [sub_mul, one_mul, hj, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]

private theorem tak_reflect_sum (n : ℕ) (a b : ℝ) :
    tak n ((1 - 2*b) + (1 - 2*a)) = tak n (2*(a+b)) := by
  rw [show (1 - 2*b) + (1 - 2*a) = -(2*(a+b)) + ((2 : ℤ) : ℝ) by push_cast; ring,
    tak_shift, tak_neg]

/-- On a common grid, the smaller summand controls the subadditivity gap. -/
private theorem tak_gap {n : ℕ} {a b : ℝ} (ga : Grid n a) (gb : Grid n b)
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : a + b ≤ 1) :
    4*a ≤ tak n a + tak n b - tak n (a+b) := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨j,hj⟩ := ga
    rw [pow_zero, mul_one] at hj
    have hjlt : (j : ℝ) < 1 := by linarith only [hj, hab, hs]
    have hjlt' : j < 1 := by exact_mod_cast hjlt
    have hjle : (j : ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
    simp only [tak]
    linarith only [hj, hjle]
  | succ n ih =>
    have gda := grid_double ga
    have gdb := grid_double gb
    have hb : 0 ≤ b := ha.trans hab
    have ha' : a ≤ 1/2 := by linarith only [hab, hs]
    simp only [tak]
    rw [near_low ha ha']
    by_cases small : a + b ≤ 1/2
    · have h := ih gda gdb (by linarith only [ha]) (by linarith only [hab])
        (by linarith only [small])
      rw [near_low hb (by linarith only [ha, small]), near_low (add_nonneg ha hb) small,
        mul_add 2 a b]
      linarith only [h]
    have large : 1/2 ≤ a+b := le_of_not_ge small
    rw [near_high large hs]
    by_cases big : 1/2 ≤ b
    · rw [near_high big (by linarith only [ha, hs]), mul_add 2 a b]
      linarith only [tak_subadd n (2*a) (2*b)]
    · have low : b ≤ 1/2 := le_of_not_ge big
      have h := ih (grid_flip gdb) (grid_flip gda) (by linarith only [low])
        (by linarith only [hab]) (by linarith only [large])
      rw [tak_flip n (2*b), tak_flip n (2*a), tak_reflect_sum] at h
      rw [near_low hb low]
      linarith only [h]

private theorem split_low {n : ℕ} {a b : ℝ} (ga : Grid n a) (gb : Grid n b)
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : a+b ≤ 1) :
    tak (n+1) ((a+b)/2) ≤ b - a + (tak n a + tak n b)/2 := by
  have h := tak_gap ga gb ha hab hs
  rw [tak, near_low (by linarith only [ha, hab]) (by linarith only [hs]),
    show 2*((a+b)/2) = a+b by ring]
  linarith only [h]

theorem tak_split {n : ℕ} {a b : ℝ} (ga : Grid n a) (gb : Grid n b)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    tak (n+1) ((a+b)/2) ≤ b - a + (tak n a + tak n b)/2 := by
  by_cases hs : a+b ≤ 1
  · exact split_low ga gb ha hab hs
  have h := split_low (grid_flip gb) (grid_flip ga) (sub_nonneg.mpr hb)
    (by linarith only [hab]) (by linarith only [hs])
  rw [show ((1-b) + (1-a))/2 = 1 - (a+b)/2 by ring,
    tak_flip (n+1), tak_flip n b, tak_flip n a] at h
  linarith only [h]

end Inverse

#print axioms Inverse.tak_split
