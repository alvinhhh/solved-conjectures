import SliceBasic

namespace TernarySlice
variable {x y z t r k : ℝ} {m : ℤ}

theorem u_neg (x : ℝ) : u (-x) = u x := by
  have aux (a : ℝ) : u (-a) ≤ u a := by
    apply le_min (u_le _)
    apply (u_dist (-a) (-center a)).trans
    push_cast
    rw [show -a-3*(-(center a : ℝ)) = -(a-3*(center a : ℝ)) by ring, abs_neg]
  exact le_antisymm (aux x) (by simpa using aux (-x))

theorem w_neg (x : ℝ) : w (-x) = w x := by simp [w, u_neg]

/-- Squared deviations from the mean, after sorting. -/
theorem variance (hxy : x ≤ y) (hyz : y ≤ z) (hs : x+y+z=t) (hr : z-x=r) :
    3 * (x^2+y^2+z^2) ≤ t^2 + 2*r^2 := by
  rw [← hs, ← hr]
  linarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)]

theorem sq_bound (h : x ≤ y) (h' : y ≤ z) :
    y^2 ≤ z*y + (z-x)*max 0 (-y) := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_left (by linarith : -y ≤ 0)]
    linarith [mul_nonneg hy (sub_nonneg.mpr h')]
  · rw [max_eq_right (by linarith : 0 ≤ -y)]
    linarith [mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr hy)]

theorem u_mult (m : ℤ) (hx' : x ≤ 7/6) :
    x - max 0 (x-1) ≤ u (x + ↑(3*m : ℤ)) := by
  unfold u
  apply le_min (by linarith [le_max_right (0:ℝ) (x-1)])
  generalize center _ = n
  push_cast
  rcases le_or_gt n m with h | h
  · have h' : (n:ℝ) ≤ m := by exact_mod_cast h
    linarith [le_abs_self (x+3*(m:ℝ)-3*n), le_max_left (0:ℝ) (x-1)]
  · have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [neg_le_abs (x+3*(m:ℝ)-3*n), le_max_right (0:ℝ) (x-1)]

theorem u_one (m : ℤ) (x : ℝ) :
    1 - max 0 (-x) - max 0 (x-1) ≤ u (x + ↑(3*m+1 : ℤ)) := by
  unfold u
  have a := le_max_left (0:ℝ) (-x)
  have b := le_max_left (0:ℝ) (x-1)
  apply le_min (by linarith)
  generalize center _ = n
  push_cast
  rcases le_or_gt n m with h | h
  · have h' : (n:ℝ) ≤ m := by exact_mod_cast h
    linarith [le_abs_self (x+(3*(m:ℝ)+1)-3*n), le_max_right (0:ℝ) (-x)]
  · have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [neg_le_abs (x+(3*(m:ℝ)+1)-3*n), le_max_right (0:ℝ) (x-1)]

theorem u_two (m : ℤ) (hx : -1 ≤ x) :
    1 - max 0 x ≤ u (x + ↑(3*m+2 : ℤ)) := by
  unfold u
  have a := le_max_left (0:ℝ) x
  apply le_min (by linarith)
  generalize center _ = n
  push_cast
  rcases le_or_gt n m with h | h
  · have h' : (n:ℝ) ≤ m := by exact_mod_cast h
    linarith [le_abs_self (x+(3*(m:ℝ)+2)-3*n)]
  · have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [neg_le_abs (x+(3*(m:ℝ)+2)-3*n), le_max_right (0:ℝ) x]

theorem small_u (hm : ¬ 3 ∣ m) (hx : -1 ≤ x) (hx' : x ≤ 1) :
    1-x-2*max 0 (-x) ≤ u (x+m) := by
  have a := le_max_left (0:ℝ) (-x)
  have b := le_max_right (0:ℝ) (-x)
  have H : m = 3*(m/3)+1 ∨ m = 3*(m/3)+2 := by omega
  rcases H with h | h
  · rw [h]
    have hu := u_one (m/3) x
    rw [max_eq_left (by linarith : x-1 ≤ 0)] at hu
    linarith
  · rw [h]
    have hu := u_two (m/3) hx
    rcases le_total 0 x with h' | h'
    · rw [max_eq_right h'] at hu; linarith
    · rw [max_eq_left h'] at hu; linarith

theorem large_u (m : ℤ) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x+y+z=t)
    (ht : 1 ≤ t) (ht' : t ≤ 3/2) (hr : z-x ≤ 1) :
    1+2*(t-1)/3 ≤ u (x+m)+u (y+m)+u (z+m) := by
  have hz : z ≤ 7/6 := by linarith
  have hy : 0 ≤ y := by linarith
  have hy' : y ≤ 1 := by linarith
  have a : max 0 (-x) ≤ (2-t)/3 := max_le (by linarith) (by linarith)
  have b : max 0 (z-1) ≤ (t-1)/3 := max_le (by linarith) (by linarith)
  have H : m = 3*(m/3) ∨ m = 3*(m/3)+1 ∨ m = 3*(m/3)+2 := by omega
  rcases H with h | h | h <;> rw [h]
  · have h1 := u_mult (m/3) (x:=x) (by linarith)
    have h2 := u_mult (m/3) (x:=y) (by linarith)
    rw [max_eq_left (by linarith : x-1 ≤ 0)] at h1
    rw [max_eq_left (by linarith : y-1 ≤ 0)] at h2
    linarith [u_mult (m/3) hz]
  · have h1 := u_one (m/3) x
    have h2 := u_one (m/3) y
    have h3 := u_one (m/3) z
    rw [max_eq_left (by linarith : x-1 ≤ 0)] at h1
    rw [max_eq_left (by linarith : -y ≤ 0), max_eq_left (by linarith : y-1 ≤ 0)] at h2
    rw [max_eq_left (by linarith : -z ≤ 0)] at h3
    linarith
  · have h1 := u_two (m/3) (show -1 ≤ x by linarith)
    have h2 := u_two (m/3) (show -1 ≤ y by linarith)
    have h3 := u_two (m/3) (show -1 ≤ z by linarith)
    rw [max_eq_right hy] at h2
    rw [max_eq_right (show 0 ≤ z by linarith)] at h3
    have h4 : max 0 x ≤ x+(2-t)/3 := max_le (by linarith) (by linarith)
    linarith

end TernarySlice
