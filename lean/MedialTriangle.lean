import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

namespace MedialTriangle

variable {E : Type*} [NormedAddCommGroup E]

section Normed

variable [NormedSpace ℝ E]

private theorem dist_blend {X Y Z P : E} {r s t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hsum : r + s + t = 1)
    (hP : P = r • X + s • Y + t • Z) (Q : E) :
    dist P Q ≤ r * dist X Q + s * dist Y Q + t * dist Z Q := by
  have hsub : P - Q = r • (X - Q) + s • (Y - Q) + t • (Z - Q) := by
    rw [hP, smul_sub, smul_sub, smul_sub, sub_add_sub_comm, sub_add_sub_comm,
      ← add_smul, ← add_smul, hsum, one_smul]
  simp only [dist_eq_norm, hsub]
  calc
    _ ≤ ‖r • (X - Q) + s • (Y - Q)‖ + ‖t • (Z - Q)‖ := norm_add_le _ _
    _ ≤ ‖r • (X - Q)‖ + ‖s • (Y - Q)‖ + ‖t • (Z - Q)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hs, abs_of_pos ht]

private theorem median_le (X Y Q : E) :
    dist (midpoint ℝ X Y) Q ≤ (dist X Q + dist Y Q) / 2 := by
  simpa only [midpoint_self] using dist_midpoint_midpoint_le X Y Q Q

/-- A single strict median estimate suffices in a real normed space. -/
theorem geometry_of_median {A B C P : E} {r s t : ℝ}
    (hab : dist A B ≤ dist C A) (hbc : dist C A ≤ dist B C)
    (hmed : dist (midpoint ℝ B C) A < (dist A B + dist C A) / 2)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hsum : r + s + t = 1)
    (hP : P = r • midpoint ℝ B C + s • midpoint ℝ C A + t • midpoint ℝ A B) :
    dist P A ≤ (dist A B + dist C A) / 2 ∧
    dist P B ≤ dist B C ∧ dist P C ≤ dist B C ∧
    dist P A + dist P B + dist P C < dist B C + (dist A B + dist C A) / 2 := by
  have blend (Q : E) (x y z : ℝ) (hx : dist (midpoint ℝ B C) Q ≤ x)
      (hy : dist (midpoint ℝ C A) Q ≤ y) (hz : dist (midpoint ℝ A B) Q ≤ z) :
      dist P Q ≤ r * x + s * y + t * z :=
    (dist_blend hr hs ht hsum hP Q).trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx hr.le)
        (mul_le_mul_of_nonneg_left hy hs.le)) (mul_le_mul_of_nonneg_left hz ht.le))
  have hA := blend A (dist (midpoint ℝ B C) A) (dist C A / 2) (dist A B / 2)
    le_rfl (by simpa only [dist_self, add_zero] using median_le C A A)
    (by simpa only [dist_self, zero_add, dist_comm B A] using median_le A B A)
  have hB := blend B (dist B C / 2) ((dist B C + dist A B) / 2) (dist A B / 2)
    (by simpa only [dist_self, zero_add, dist_comm C B] using median_le B C B)
    (by simpa only [dist_comm C B] using median_le C A B)
    (by simpa only [dist_self, add_zero] using median_le A B B)
  have hC := blend C (dist B C / 2) (dist C A / 2) ((dist C A + dist B C) / 2)
    (by simpa only [dist_self, add_zero] using median_le B C C)
    (by simpa only [dist_self, zero_add, dist_comm A C] using median_le C A C)
    (by simpa only [dist_comm A C] using median_le A B C)
  have bound {Q : E} {x y z d : ℝ} (h : dist P Q ≤ r * x + s * y + t * z)
      (hx : x ≤ d) (hy : y ≤ d) (hz : z ≤ d) : dist P Q ≤ d := by
    calc
      _ ≤ r * d + s * d + t * d := h.trans
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx hr.le)
          (mul_le_mul_of_nonneg_left hy hs.le)) (mul_le_mul_of_nonneg_left hz ht.le))
      _ = d := by rw [← add_mul, ← add_mul, hsum, one_mul]
  have hc : 0 ≤ dist A B := dist_nonneg
  refine ⟨bound hA hmed.le ?_ ?_, bound hB ?_ ?_ ?_, bound hC ?_ ?_ ?_, ?_⟩
  · linarith only [hc]
  · linarith only [hc, hab]
  · linarith only [hc, hab, hbc]
  · linarith only [hab, hbc]
  · linarith only [hc, hab, hbc]
  · linarith only [hc, hab, hbc]
  · linarith only [hc, hab, hbc]
  · linarith only [hbc]
  · have htotal : (r + s + t) * (dist B C + (dist A B + dist C A) / 2) =
        dist B C + (dist A B + dist C A) / 2 := by rw [hsum, one_mul]
    linarith only [hA, hB, hC, htotal, mul_lt_mul_of_pos_left hmed hr,
      mul_le_mul_of_nonneg_left hbc hs.le, mul_le_mul_of_nonneg_left (hab.trans hbc) ht.le]

end Normed

/-- Distance bounds for a point in the open medial triangle, with BC a longest side. -/
theorem geometry [InnerProductSpace ℝ E] {A B C P : E} {r s t : ℝ}
    (hab : dist A B ≤ dist C A) (hbc : dist C A ≤ dist B C)
    (htri : dist B C < dist C A + dist A B)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hsum : r + s + t = 1)
    (hP : P = r • midpoint ℝ B C + s • midpoint ℝ C A + t • midpoint ℝ A B) :
    dist P A ≤ (dist A B + dist C A) / 2 ∧
    dist P B ≤ dist B C ∧ dist P C ≤ dist B C ∧
    dist P A + dist P B + dist P C < dist B C + (dist A B + dist C A) / 2 := by
  refine geometry_of_median hab hbc ?_ hr hs ht hsum hP
  have hdouble : (2 : ℝ) • (midpoint ℝ B C - A) = (B - A) + (C - A) := by
    rw [two_smul ℝ, sub_add_sub_comm, midpoint_add_self, sub_add_sub_comm]
  have hpar := parallelogram_law_with_norm ℝ (B - A) (C - A)
  rw [← hdouble, norm_smul, Real.norm_two, sub_sub_sub_cancel_right,
    ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm B A] at hpar
  have hgap := mul_pos
    (show 0 < dist B C - (dist C A - dist A B) by linarith only [htri, hbc])
    (show 0 < dist B C + (dist C A - dist A B) by linarith only [htri, hbc, hab])
  by_contra h
  have hsq := mul_self_le_mul_self
    (show 0 ≤ (dist A B + dist C A) / 2 from
      div_nonneg (add_nonneg dist_nonneg dist_nonneg) (by norm_num)) (le_of_not_gt h)
  linarith only [hpar, hgap, hsq]

end MedialTriangle
