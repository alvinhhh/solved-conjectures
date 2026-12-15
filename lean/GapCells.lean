import GapModel

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IntervalGap
open Set intervalIntegral

def cut (A z u : ℝ) := min A (max 0 ((z+u)/2))

theorem cut_bounds {A : ℝ} (h : 0 ≤ A) (z u : ℝ) :
    0 ≤ cut A z u ∧ cut A z u ≤ A :=
  ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

theorem cut_lt {A z u : ℝ} (h : 0 < A) (hz : z < 0) (hu : u ≤ A) : cut A z u < A :=
  lt_of_le_of_lt (min_le_right _ _) (max_lt h (by linarith))

theorem pair_exact {A z u : ℝ} (hA : 0 ≤ A) (hz : z ≤ u) :
    pair A z u = block 0 (cut A z u) z + block (cut A z u) A u := by
  obtain ⟨hl, hr⟩ := cut_bounds hA z u
  have hc : Continuous (fun x : ℝ => min ((x-z)^2) ((x-u)^2)) := by fun_prop
  unfold pair
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (cut A z u))
    (hc.intervalIntegrable (cut A z u) A), ← block_eq, ← block_eq]
  congr 1
  · apply integral_congr_Ioo_of_le hl
    intro x hx
    have hp := lt_of_lt_of_le hx.2 (min_le_right A (max 0 ((z+u)/2)))
    have hmid := (lt_max_iff.mp hp).resolve_left (not_lt.mpr hx.1.le)
    exact min_eq_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z+u-2*x by linarith)])
  · apply integral_congr_Ioo_of_le hr
    intro x hx
    have hp := (min_lt_iff.mp hx.1).resolve_left (not_lt.mpr hx.2.le)
    have hmid := lt_of_le_of_lt (le_max_right 0 ((z+u)/2)) hp
    exact min_eq_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2*x-(z+u) by linarith)])

theorem outer_unused {A z v : ℝ} (hA : 0 ≤ A) (hz : z ≤ 0) (hv : v ≤ z) :
    pair A z v = block 0 A z := by
  unfold pair
  rw [← block_eq]
  apply integral_congr_Ioo_of_le hA
  intro x hx
  exact min_eq_left (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith) 2)

theorem drop_far {A z u v : ℝ} (hA : 0 ≤ A) (hz : z ≤ 0) (hv : v ≤ z) :
    triple A z u v = pair A z u := by
  unfold triple pair
  apply integral_congr_Ioo_of_le hA
  intro x hx
  have h : (x-z)^2 ≤ (x-v)^2 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith) 2
  dsimp only
  rw [← min_assoc, min_eq_left (le_trans (min_le_left _ _) h)]

theorem push_bound {A z u s : ℝ} (h : s = cut A z u) (hs : 0 ≤ s) (ha : s < A)
    (hu : u = (s+A)/2) : s * (s - 2*z) ≤ A^2/8 := by
  rcases hs.eq_or_lt with e|e
  · rw [← e, zero_mul]
    positivity
  have hraw : s = (z+u)/2 := by
    rw [h] at ha e
    unfold cut at ha e h
    have hl := (min_lt_iff.mp ha).resolve_left (lt_irrefl _)
    rw [min_eq_right hl.le] at h
    exact h.trans (max_eq_right ((lt_max_iff.mp (lt_of_lt_of_le e (min_le_right _ _))).resolve_left
      (lt_irrefl _)).le)
  have hz : s-2*z = A-2*s := by linarith
  rw [hz]
  nlinarith [sq_nonneg (A-4*s)]

theorem stationary {a b : ℝ} (ha : 0 < a)
    (h : ∀ x : ℝ, 0 ≤ a*x^2 + b*x) : b = 0 := by
  by_contra hn
  have hv := h (-b/(2*a))
  have he : a * (-b/(2*a))^2 + b * (-b/(2*a)) = -b^2 / (4*a) := by
    field_simp
    ring
  rw [he] at hv
  exact (not_lt.mpr hv) (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hn))
    (by positivity))

#print axioms cut
#print axioms cut_bounds
#print axioms cut_lt
#print axioms pair_exact
#print axioms outer_unused
#print axioms drop_far
#print axioms push_bound
#print axioms stationary
end IntervalGap
