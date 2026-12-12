import SliceAffine
import SliceGeometry

namespace TernarySlice
variable {x y z t r k e F U W : ℝ}

theorem E_above (z : ℝ) : z-z^2+2*(z-1) ≤ E z := by
  have h := E_lower (z-1)
  rw [show E (z-1) = E z by simpa using (E_period (z-1) 1).symm] at h
  linarith [le_max_left (0:ℝ) (-(z-1))]

/-- Endpoint estimates also cover a negative minimum or a maximum above one. -/
theorem large_F (hxy : x ≤ y) (hyz : y ≤ z) (hs : x+y+z=t) (hr : z-x=r)
    (ht : 1 ≤ t) (ht' : t ≤ 3/2) (hr' : r ≤ 1) (he : e=t-1) :
    e*(1-r)/2 ≤ E x+E y+E z-e*(1-e) := by
  have hm (v : ℝ) : v-v^2 ≤ E v := by linarith [E_lower v, le_max_left (0:ℝ) (-v)]
  have he0 : 0 ≤ e := by linarith
  have h1 : 0 ≤ 1-r := by linarith
  have hsum : e = x+y+z-1 := by linarith
  rw [hsum, ← hr]
  rcases le_total x 0 with hx | hx
  · have xl : -x-x^2 ≤ E x := by linarith [E_lower x, le_max_right (0:ℝ) (-x)]
    have a : e ≤ 2*(1-y-x) := by linarith
    have b : e*(1-r) ≤ 2*(1-y-x)*(1-z) :=
      mul_le_mul a (by linarith) h1 (by linarith)
    rw [hsum, ← hr] at b
    linarith only [b, xl, hm y, hm z, mul_nonneg (neg_nonneg.mpr hx) (show 0 ≤ 1-y by linarith),
      mul_nonneg he0 h1, show 0 ≤ (x+y+z-1)*(1-(z-x)) by rw [← hsum, hr]; exact mul_nonneg he0 h1]
  rcases le_total 1 z with hz | hz
  · have b : e*(1-r) ≤ 2*(y+z-1)*x :=
      mul_le_mul (by linarith) (by linarith) h1 (by linarith)
    rw [hsum, ← hr] at b
    linarith only [b, hm x, hm y, E_above z, mul_nonneg (sub_nonneg.mpr hz) (hx.trans hxy),
      show 0 ≤ (x+y+z-1)*(1-(z-x)) by rw [← hsum, hr]; exact mul_nonneg he0 h1]
  have h2 : 2*x*(1-z) ≤ (1-z)*(1-y)+x*y := by
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hyz),
      mul_nonneg hx (sub_nonneg.mpr hxy), sq_nonneg (x-(1-z))]
  have b1 := mul_le_mul_of_nonneg_left (show e ≤ 2*y by linarith) hx
  have b2 := mul_le_mul_of_nonneg_left (show e ≤ 2*(1-y) by linarith) (sub_nonneg.mpr hz)
  rw [hsum] at b1 b2
  linarith only [h2, b1, b2, hm x, hm y, hm z]

theorem large_S (hk : 10/3 ≤ k) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hu : 1+2*e/3 ≤ U)
    (hf : 2/3*(1-r^2)-2/3*(e*(1-e)) ≤ F) :
    (e*(1-e)+2*1)*(U-r) ≤ k*(F+2*(U-1)) := by
  let d := (e*(1-e)+2)/k
  have hk0 : 0 < k := by linarith
  have hd : k*d = e*(1-e)+2 := by unfold d; field_simp
  have hd' : d ≤ 2/3+e/6 := by
    apply le_of_mul_le_mul_left _ hk0
    linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ 2/3+e/6 by linarith), sq_nonneg e]
  have hd2 : d ≤ 3/4 := by linarith
  have aux : d*(U-r) ≤ F+2*(U-1) := by
    linarith only [hf, mul_nonneg hr (sub_nonneg.mpr hr'),
      mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr hr'),
      mul_nonneg he hr, sq_nonneg e,
      mul_nonneg (show 0 ≤ 2-d by linarith) (show 0 ≤ U-1-2*e/3 by linarith),
      mul_le_mul_of_nonneg_right hd2 he]
  rw [mul_one, ← hd, mul_assoc]
  exact mul_le_mul_of_nonneg_left aux hk0.le

theorem large_vertices (m : ℤ) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x+y+z=t)
    (hr : z-x=r) (ht : 1 ≤ t) (ht' : t ≤ 3/2) (hk : 10/3 ≤ k)
    (hu : 1 ≤ U) (hu' : U=u (x+m)+u (y+m)+u (z+m))
    (hw : W=w (x+m)+w (y+m)+w (z+m)) :
    Vertices k (E t) 1 (E x+E y+E z-E t) U W r := by
  have hw' : W ≤ 1 := by linarith [w_le (x+m), w_le (y+m), w_le (z+m)]
  have hf : 0 ≤ E x+E y+E z-E t := by
    rw [← hs]; linarith [E_add x y, E_add (x+y) z]
  rcases le_total 1 r with h1 | h1
  · apply vertices_far (by linarith) (E_nonneg _) (E_le _) (by norm_num) le_rfl hf hu h1
    linarith only [mul_nonneg (E_nonneg t) (show 0 ≤ r-W by linarith),
      mul_nonneg (show 0 ≤ k by linarith) hf]
  let e := t-1
  have he : e=t-1 := rfl
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1/2 := by linarith
  have het : E t = e*(1-e) := by
    rw [show E t = E (t-1) by simpa using E_period (t-1) 1]
    exact E_unit he0 (by linarith)
  have h2 : E t*(1-r)/2 ≤ E x+E y+E z-E t := by
    rw [het]
    linarith only [large_F hxy hyz hs hr ht ht' h1 he,
      mul_nonneg (sq_nonneg e) (sub_nonneg.mpr h1)]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h2, mul_le_mul_of_nonneg_left hw' (E_nonneg t),
      mul_le_mul_of_nonneg_right hk hf, hf]
  · linarith only [h2, mul_le_mul_of_nonneg_right hk hf, hf]
  · rw [het]
    apply large_S hk he0 he1 (by linarith) h1
    · rw [hu', he]; exact large_u m hxy hyz hs ht ht' (by linarith)
    · rw [he, ← hs]
      linarith only [variance hxy hyz (rfl : x+y+z=x+y+z) hr, E_lower x, E_lower y, E_lower z,
        le_max_left (0:ℝ) (-x), le_max_left (0:ℝ) (-y), le_max_left (0:ℝ) (-z)]

end TernarySlice
