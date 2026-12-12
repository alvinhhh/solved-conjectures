import SliceAffine
import SliceGeometry

namespace TernarySlice
variable {x y z t r k e F U W a : ℝ}

/-- In the wide case use z ≤ t+a to charge the excess directly to negative mass. -/
theorem wide (hxy : x ≤ y) (hyz : y ≤ z) (hs : x+y+z=t) (hr : z-x=r)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr' : r ≤ 1)
    (ha : max 0 (-x)+max 0 (-y)+max 0 (-z)=a) :
    a*(1-t) ≤ E x+E y+E z-E t := by
  have ha0 : 0 ≤ a := by rw [← ha]; exact add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hza : z ≤ t+a := by
    linarith [le_max_right (0:ℝ) (-x), le_max_right (0:ℝ) (-y), le_max_left (0:ℝ) (-z)]
  have hsum : x^2+y^2+z^2 ≤ z*t+r*a := by
    rw [← hs, ← hr, ← ha]
    linarith only [sq_bound (le_refl x) (hxy.trans hyz),
      sq_bound hxy hyz, sq_bound (hxy.trans hyz) (le_refl z)]
  rw [E_unit ht ht']
  linarith only [hs, ha, E_lower x, E_lower y, E_lower z, hsum,
    mul_le_mul_of_nonneg_right hza ht, mul_le_mul_of_nonneg_right hr' ha0]

theorem small_near (hk : 7/3 ≤ k) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ t) (ha : 0 ≤ a)
    (he : e=t*(1-t)) (he0 : 0 ≤ e) (he' : e ≤ 1/4)
    (hf : 2/3*(t^2-r^2)+2*a ≤ F) (hu : t ≤ U) (hw : W ≤ t+2*a)
    (hm : 6 ≤ k ∨ 3-t-2*a ≤ U) : Vertices k e t F U W r := by
  have htr := sub_nonneg.mpr hr'
  have f : 2/3*t*(t-r)+2*a ≤ F := by linarith [mul_nonneg hr htr]
  have f0 : 0 ≤ F := by linarith [mul_nonneg ht htr]
  have et : e ≤ t := by linarith [sq_nonneg t]
  have et' : e + 2*t ≤ 2 := by linarith [sq_nonneg (1-t)]
  have q : e*(t-r) ≤ (k-t)*(F-2*a) := by
    have a1 : e ≤ (k-t)*(2/3*t) := by
      linarith [mul_le_mul_of_nonneg_right hk ht, sq_nonneg t]
    linarith only [mul_le_mul_of_nonneg_right a1 htr,
      mul_le_mul_of_nonneg_left (show 2/3*t*(t-r) ≤ F-2*a by linarith)
        (show 0 ≤ k-t by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [q, mul_le_mul_of_nonneg_left hw he0,
      mul_nonneg ht (show 0 ≤ F-2*a by linarith [mul_nonneg ht htr]),
      mul_nonneg (show 0 ≤ k-e by linarith) ha]
  · linarith [mul_nonneg (show 0 ≤ k-t by linarith) ha]
  · have h1 : (e+2*t)*(t-r) ≤ k*(F+(U-t)) := by
      rcases hm with hm | hm
      · have h2 : e+2*t ≤ k*(2/3*t) := by
          linarith [mul_le_mul_of_nonneg_right hm ht]
        linarith only [mul_le_mul_of_nonneg_right h2 htr,
          mul_le_mul_of_nonneg_left (show 2/3*t*(t-r) ≤ F+(U-t) by linarith)
            (show 0 ≤ k by linarith)]
      · have h2 : 1 ≤ F+(U-t) := by linarith [mul_nonneg ht htr]
        linarith only [mul_le_mul_of_nonneg_left (show t-r ≤ 1 by linarith)
          (show 0 ≤ e+2*t by linarith), et', hk,
          mul_le_mul_of_nonneg_left h2 (show 0 ≤ k by linarith)]
    linarith only [h1, mul_nonneg (show 0 ≤ k-(e+2*t) by linarith) (sub_nonneg.mpr hu)]

theorem small_vertices (m : ℤ) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x+y+z=t)
    (hr : z-x=r) (ht : 0 ≤ t) (ht' : t ≤ 1) (hk : 7/3 ≤ k)
    (hm : 3 ∣ m → 6 ≤ k) (hu : t ≤ U) (hu' : U=u (x+m)+u (y+m)+u (z+m))
    (hw : W=w (x+m)+w (y+m)+w (z+m)) :
    Vertices k (E t) t (E x+E y+E z-E t) U W r := by
  let a := max 0 (-x)+max 0 (-y)+max 0 (-z)
  have ha : 0 ≤ a := by unfold a; exact add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have aux (v : ℝ) : w (v+m) ≤ v+2*max 0 (-v) := by
    apply (w_dist _ m).trans
    rw [add_sub_cancel_right]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (0:ℝ) (-v), le_max_right (0:ℝ) (-v)]
  have hw' : W ≤ t+2*a := by unfold a; linarith [aux x, aux y, aux z]
  have hf : 0 ≤ E x+E y+E z-E t := by
    rw [← hs]; linarith [E_add x y, E_add (x+y) z]
  have he := E_unit ht ht'
  rcases le_total t r with htr | htr
  · apply vertices_far hk (E_nonneg _) (E_le _) ht ht' hf hu htr
    rcases le_total 1 r with h1 | h1
    · have h2 : W ≤ 1 := by linarith [w_le (x+m), w_le (y+m), w_le (z+m)]
      linarith only [mul_nonneg (E_nonneg t) (show 0 ≤ r-W by linarith),
        mul_nonneg (show 0 ≤ k by linarith) hf]
    · have h2 := wide hxy hyz hs hr ht ht' h1 (show _ = a from rfl)
      have h3 : E t ≤ 1-t := by linarith [sq_nonneg (1-t)]
      linarith only [h2, mul_le_mul_of_nonneg_left (show W-r ≤ 2*a by linarith) (E_nonneg t),
        mul_le_mul_of_nonneg_right h3 ha, mul_le_mul_of_nonneg_right hk hf, hf]
  · have hf' : 2/3*(t^2-r^2)+2*a ≤ E x+E y+E z-E t := by
      unfold a
      linarith only [E_lower x, E_lower y, E_lower z, hs, he, variance hxy hyz hs hr]
    apply small_near hk ht ht' (by linarith) htr ha he (E_nonneg _) (E_le _) hf' hu hw'
    · by_cases hm' : 3 ∣ m
      · exact Or.inl (hm hm')
      · right
        unfold a
        linarith [small_u hm' (show -1 ≤ x by linarith) (by linarith),
          small_u hm' (show -1 ≤ y by linarith) (by linarith),
          small_u hm' (show -1 ≤ z by linarith) (by linarith)]

end TernarySlice
