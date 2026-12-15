import DirectionStrict

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

variable {x y u v : ℝ}

theorem F_mono (hx : 0 < x) (h : x ≤ y) : F x ≤ F y := by
  apply (div_le_div_iff₀ hx (hx.trans_le h)).mpr
  have p := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, show x + (y-x) = y by ring] at p
  have q := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos x)] at q
  linarith only [mul_le_mul_of_nonneg_left p hx.le,
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr h)]

theorem raise_first (hx : 0 < x) (h : x ≤ u) (hu : u ≤ y) : phi x y ≤ phi u y := by
  rcases h.eq_or_lt with e | e
  · rw [e]
  have h0 : Feasible 0 := by
    intro a b ha hab
    simpa only [L, zero_mul, add_zero] using (first_pos ha hab.le).le
  simpa only [add_sub_cancel, add_sub_cancel_left, zero_mul, add_zero] using
    (segment_strict h0 hx (e.trans_le hu) (sub_pos.mpr e) (by linarith)).le

theorem balance_step (hx : 0 < x) (h : x ≤ u) (hu : u ≤ v) (he : x+y = u+v) :
    phi x y ≤ phi u v := by
  rcases h.eq_or_lt with e | e
  · rw [e, show y = v by linarith]
  have hm : Feasible (-1) := fun _ _ ha hab => (minus_one ha hab).le
  have hh := (segment_strict (x := x) (y := y) hm hx (by linarith)
    (sub_pos.mpr e) (by linarith)).le
  rwa [show x+(u-x) = u by ring, show y+ -1*(u-x) = v by linarith] at hh

theorem extend_second {k : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : y ≤ v)
    (h : k ≤ phi x y) (hk : k ≤ x) : k ≤ phi x v := by
  have he := F_mono hy hv
  rw [phi, le_div_iff₀ (add_pos (F_pos hx) (F_pos hy))] at h
  rw [phi, le_div_iff₀ (add_pos (F_pos hx) (F_pos (hy.trans_le hv)))]
  linarith only [h, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_right hv (F_pos hx).le]

theorem diagonal (hx : 0 < x) (h : x ≤ y) : phi x x ≤ phi y y := by
  have hx' := F_pos hx
  have hy' := F_pos (hx.trans_le h)
  rw [phi, phi, div_le_div_iff₀ (add_pos hx' hx') (add_pos hy' hy')]
  linarith only [F_mono hx h, mul_le_mul_of_nonneg_right h (mul_pos hx' hy').le]

/-- A common lower bound valid for all admissible choices of the larger size. -/
theorem envelope (hx : 0 < x) (hxy : x ≤ y) (hx' : x ≤ u) (hu : u ≤ v)
    (hs : x+y ≤ u+v) (hk : phi x y ≤ u) : phi x y ≤ phi u v := by
  rcases le_total y v with h | h
  · rcases le_total u y with h' | h'
    · exact extend_second (hx.trans_le hx') (hx.trans_le hxy) h (raise_first hx hx' h') hk
    · exact extend_second (hx.trans_le hx') (hx.trans_le hx') hu
        ((raise_first hx hxy le_rfl).trans (diagonal (hx.trans_le hxy) h')) hk
  · have he : x ≤ x+y-v := by linarith
    exact (balance_step hx he (by linarith : x+y-v ≤ v) (by ring)).trans
      (raise_first (hx.trans_le he) (by linarith) hu)

#print axioms F_mono
#print axioms raise_first
#print axioms balance_step
#print axioms extend_second
#print axioms diagonal
#print axioms envelope
end SeriesAllocation
