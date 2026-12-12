import SliceBasic

namespace TernarySlice

/-- The three nontrivial vertices, with positive denominators cleared. -/
structure Vertices (k e v F U W R : ℝ) : Prop where
  P : e * (W-R) ≤ k*F
  Q : e * (v-R) ≤ (k-v)*F
  S : (e+2*v) * (U-R) ≤ k * (F + 2*(U-v))

variable {k e v F U W R p d : ℝ}

theorem Vertices.combine (h : Vertices k e v F U W R)
    (hk : v < k) (hv : 0 ≤ v) (he : 0 ≤ e) (hf : 0 ≤ F) (hu : v ≤ U)
    (hp : 0 ≤ p) (hp' : p ≤ 2) (hd : 0 ≤ d) (hb : k*d ≤ e+p*v) :
    p*v ≤ F + max (p-d) 0 * U - max (d-p) 0 * W + d*R := by
  have hk0 : 0 < k := by linarith
  have hkv : 0 < k-v := by linarith
  have ha := sub_nonneg.mpr hu
  rcases le_total d p with hdp | hdp
  · rw [max_eq_left (sub_nonneg.mpr hdp), max_eq_right (sub_nonpos.mpr hdp)]
    by_cases hr : v ≤ R
    · linarith [mul_nonneg (sub_nonneg.mpr hdp) ha,
        mul_nonneg hd (sub_nonneg.mpr hr)]
    have hr' : 0 ≤ v-R := by linarith
    rcases le_total (v*(v-R)) ((k-v)*(U-v)) with hsl | hsl
    · apply le_of_mul_le_mul_left _ hkv
      linarith only [h.Q, mul_le_mul_of_nonneg_right hb hr',
        mul_le_mul_of_nonneg_left hsl (sub_nonneg.mpr hdp)]
    · apply le_of_mul_le_mul_left _ hk0
      linarith only [h.S, mul_le_mul_of_nonneg_right hb (show 0 ≤ U-R by linarith),
        mul_le_mul_of_nonneg_left hsl (show 0 ≤ 2-p by linarith)]
  · rw [max_eq_right (sub_nonpos.mpr hdp), max_eq_left (sub_nonneg.mpr hdp)]
    rcases he.eq_or_lt with h0 | hpos
    · have hd0 : d = 0 := by
        have : d * (k-v) ≤ 0 := by linarith [mul_le_mul_of_nonneg_right hdp hv]
        exact le_antisymm (nonpos_of_mul_nonpos_left this hkv) hd
      have hp0 : p = 0 := by linarith
      simpa [hd0, hp0] using hf
    · apply le_of_mul_le_mul_left _ hpos
      linarith only [mul_le_mul_of_nonneg_left h.P (sub_nonneg.mpr hdp),
        mul_le_mul_of_nonneg_left h.Q hp, mul_le_mul_of_nonneg_right hb hf]

theorem vertices_far (hk : 7/3 ≤ k) (he : 0 ≤ e) (he' : e ≤ 1/4)
    (hv0 : 0 ≤ v) (hv : v ≤ 1) (hf : 0 ≤ F) (hu : v ≤ U) (hr : v ≤ R)
    (P : e*(W-R) ≤ k*F) : Vertices k e v F U W R := by
  refine ⟨P, ?_, ?_⟩
  · linarith [mul_nonneg he (sub_nonneg.mpr hr),
      mul_nonneg (show 0 ≤ k-v by linarith) hf]
  · by_cases hx : R ≤ U
    · linarith [mul_nonneg (show 0 ≤ 2*k-e-2*v by linarith) (sub_nonneg.mpr hx),
        mul_nonneg (show 0 ≤ k by linarith) hf,
        mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr hr)]
    · linarith [mul_nonneg (show 0 ≤ e+2*v by linarith) (show 0 ≤ R-U by linarith),
        mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ F+2*(U-v) by linarith)]

end TernarySlice
