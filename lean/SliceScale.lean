import SliceBasic

namespace TernarySlice

variable {L s b t x y z N D : ℝ}

theorem u_triple (x : ℝ) :
    u (3*x) = min 1 (min (3*Int.fract x) (3*(1-Int.fract x))) := by
  have h := Int.fract_nonneg x
  have h' := Int.fract_lt_one x
  have hf : Int.fract x = x-(⌊x⌋:ℝ) := rfl
  apply le_antisymm
  · refine le_min (u_le _) (le_min ?_ ?_)
    · apply (u_dist (3*x) ⌊x⌋).trans
      rw [abs_of_nonneg (by linarith : 0 ≤ 3*x-3*(⌊x⌋:ℝ))]
      linarith
    · apply (u_dist (3*x) (⌊x⌋+1)).trans
      push_cast
      rw [abs_of_nonpos (by linarith : 3*x-3*((⌊x⌋:ℝ)+1) ≤ 0)]
      linarith
  · unfold u
    apply min_le_min le_rfl
    generalize center _ = m
    rcases le_or_gt m ⌊x⌋ with hm | hm
    · have h1 : (m:ℝ) ≤ ⌊x⌋ := by exact_mod_cast hm
      apply (min_le_left _ _).trans
      linarith [le_abs_self (3*x-3*(m:ℝ))]
    · have h1 : (⌊x⌋:ℝ)+1 ≤ m := by exact_mod_cast Int.add_one_le_of_lt hm
      apply (min_le_right _ _).trans
      linarith [neg_le_abs (3*x-3*(m:ℝ))]

/-- Scale identity, including both endpoints of each third. -/
theorem boundary (x : ℝ) : E x = E (3*x)/9 + 2/3*w x := by
  let f := Int.fract x
  have hf : f = x-(⌊x⌋:ℝ) := rfl
  have h0 : 0 ≤ f := Int.fract_nonneg _
  have h1 : f < 1 := Int.fract_lt_one _
  have h (i : ℤ) : E (3*x) = E (3*f-i) := by
    convert E_period (3*f-i) (3*⌊x⌋+i) using 2
    push_cast
    linarith
  unfold w
  rw [u_triple]
  change f*(1-f) = E (3*x)/9+2/3*(min 1 (min (3*f) (3*(1-f)))/3)
  rcases le_total (3*f) 1 with ha | ha
  · have h2 := h 0
    push_cast at h2
    rw [h2, E_unit (by linarith) (by linarith), min_eq_left (by linarith : 3*f ≤ 3*(1-f)),
      min_eq_right ha]
    ring
  rcases le_total (3*f) 2 with hb | hb
  · have h2 := h 1
    push_cast at h2
    rw [h2, E_unit (by linarith) (by linarith),
      min_eq_left (le_min ha (by linarith : 1 ≤ 3*(1-f)))]
    ring
  · have h2 := h 2
    push_cast at h2
    rw [h2, E_unit (by linarith) (by linarith), min_eq_right (by linarith : 3*(1-f) ≤ 3*f),
      min_eq_right (by linarith : 3*(1-f) ≤ 1)]
    ring

/-- Real extension of the count target at scale L. -/
noncomputable def target (L s t : ℝ) := L^2*E (t/L)+(s-L)*(L*u (t/L))

/-- The two possible induction scales inside the hyperplane. -/
noncomputable def inner (L s t : ℝ) :=
  if L ≤ s then target L s t else target (L/3) s t

noncomputable def piece (p x : ℝ) := E x+max p 0*u x-max (-p) 0*w x

theorem target_scale (hL : 0 < L) (s t : ℝ) :
    target L s t = L^2 * (E (t/L)+(s/L-1)*u (t/L)) := by
  unfold target
  field_simp

theorem inner_scale (hL : 0 < L) (s t : ℝ) :
    inner L s t = L^2 * piece (s/L-1) (t/L) := by
  unfold inner piece
  split
  next h =>
    have h1 : 0 ≤ s/L-1 := sub_nonneg.mpr ((le_div_iff₀ hL).mpr (by linarith))
    rw [max_eq_left h1, max_eq_right (neg_nonpos.mpr h1), target_scale hL]
    ring
  next h =>
    have h1 : s/L-1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hL).mpr (by linarith))
    rw [max_eq_right h1, max_eq_left (neg_nonneg.mpr h1), boundary (t/L)]
    unfold target w
    rw [show t/(L/3) = 3*(t/L) by ring]
    field_simp
    ring

theorem spread_div (hL : 0 < L) (x y z : ℝ) :
    spread (x/L) (y/L) (z/L) = spread x y z/L := by
  have hmax (a b : ℝ) : max (a/L) (b/L) = max a b/L := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hL.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hL.le)]
  have hmin (a b : ℝ) : min (a/L) (b/L) = min a b/L := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hL.le)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hL.le)]
  unfold spread
  rw [hmax, hmax, hmin, hmin, sub_div]

theorem fourier_scale (hL : 0 < L) (N t b : ℝ) :
    3/2*b*t*(1-t/N) = L^2*(K (t/L) (N/L)*(b/L)) := by
  unfold K
  rw [div_div_div_cancel_right₀ hL.ne']
  field_simp

theorem outside_scale (hL : 0 < L) (b x y z : ℝ) :
    b*spread x y z = L^2*(b/L*spread (x/L) (y/L) (z/L)) := by
  rw [spread_div hL]
  field_simp

end TernarySlice
