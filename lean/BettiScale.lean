import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section

namespace BettiGap

def outer (p x : ℝ) : ℝ := if p ≤ 1 then x else x ^ p⁻¹

def single (p x : ℝ) := outer p (x ^ p)

def pair (p x : ℝ) := outer p (x ^ p + 1)

theorem outer_zero {p : ℝ} (hp : 0 ≤ p) : outer p 0 = 0 := by
  rcases hp.eq_or_lt with rfl | h
  · simp [outer]
  · simp [outer, Real.zero_rpow (inv_ne_zero h.ne')]

theorem outer_one (p : ℝ) : outer p 1 = 1 := by
  simp [outer]

-- Comparing x^(p-1) at 2 and 3 handles p = 0 as well.
private theorem small_step {p : ℝ} (h : p < 1) : (3 : ℝ) ^ p < 2 ^ p + 1 := by
  have a := Real.rpow_lt_rpow_of_neg (x := 2) (y := 3) (by norm_num) (by norm_num)
    (sub_neg.mpr h)
  have b := Real.rpow_lt_one_of_one_lt_of_neg (x := 3) (by norm_num) (sub_neg.mpr h)
  rw [Real.rpow_sub_one (by norm_num : (3 : ℝ) ≠ 0),
    Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)] at a
  rw [Real.rpow_sub_one (by norm_num : (3 : ℝ) ≠ 0)] at b
  linarith only [a, b]

private theorem large_step {p : ℝ} (h : 1 < p) : (2 : ℝ) ^ p + 1 < 3 ^ p := by
  have a := Real.rpow_lt_rpow (x := 2) (y := 3) (by norm_num) (by norm_num) (sub_pos.mpr h)
  have b := Real.one_lt_rpow (x := 3) (by norm_num) (sub_pos.mpr h)
  rw [Real.rpow_sub_one (by norm_num : (3 : ℝ) ≠ 0),
    Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)] at a
  rw [Real.rpow_sub_one (by norm_num : (3 : ℝ) ≠ 0)] at b
  linarith only [a, b]

-- The secant on [2, b+1] lies between those on [2, 3] and [b, b+1].
private theorem pair_step {p : ℝ} (h : 1 < p) :
    ((3 : ℝ) ^ p + 1) ^ p⁻¹ ≤ (2 ^ p + 1) ^ p⁻¹ + 1 := by
  have hp : 0 < p := zero_lt_one.trans h
  let b : ℝ := (2 ^ p + 1) ^ p⁻¹
  have hb : 2 < b := (Real.lt_rpow_inv_iff_of_pos (by norm_num) (by positivity) hp).2
    (lt_add_one _)
  have he : b ^ p = 2 ^ p + 1 := Real.rpow_inv_rpow (by positivity) hp.ne'
  have hx : (2 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have hz : b + 1 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have hc := convexOn_rpow h.le
  have hs := (hc.secant_mono_aux2 hx hz (by norm_num : (2 : ℝ) < 3) (by linarith)).trans
    (hc.secant_mono_aux3 hx hz hb (lt_add_one b))
  rw [show (3 : ℝ) - 2 = 1 by norm_num, add_sub_cancel_left, div_one, div_one, he] at hs
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (Set.mem_Ici.mp hz) hp).2
  linarith only [hs]

theorem scalar {p : ℝ} (hp : 0 ≤ p) :
    single p 2 ≤ single p 3 ∧ single p 2 ≤ pair p 2 ∧ single p 3 ≤ pair p 3 ∧
    pair p 2 ≤ pair p 3 ∧ pair p 3 ≤ single p 3 + 1 ∧ pair p 3 ≤ pair p 2 + 1 ∧
    (single p 3 = pair p 2 ↔ p = 1) := by
  have hm : (2 : ℝ) ^ p ≤ 3 ^ p := Real.rpow_le_rpow (by norm_num) (by norm_num) hp
  rcases lt_trichotomy p 1 with h | rfl | h
  · simp only [single, pair, outer, ite_eq_left h.le]
    have hs := small_step h
    exact ⟨hm, (lt_add_one _).le, (lt_add_one _).le, add_le_add_left hm _, le_rfl,
      add_le_add_left hs.le _, iff_of_false hs.ne h.ne⟩
  · norm_num [single, pair, outer]
  · have hpos := zero_lt_one.trans h
    simp only [single, pair, outer, ite_eq_right h.not_ge,
      Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 2) hpos.ne',
      Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 3) hpos.ne']
    have hs : ((2 : ℝ) ^ p + 1) ^ p⁻¹ < 3 :=
      (Real.rpow_inv_lt_iff_of_pos (by positivity) (by norm_num) hpos).2 (large_step h)
    have ht := pair_step h
    refine ⟨by norm_num, ?_, ?_, ?_, ht.trans (add_le_add_left hs.le _), ht,
      iff_of_false hs.ne' h.ne'⟩
    · exact (Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity) hpos).2 (lt_add_one _).le
    · exact (Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity) hpos).2 (lt_add_one _).le
    · exact Real.rpow_le_rpow (by positivity) (add_le_add_left hm _) (by positivity)

end BettiGap
