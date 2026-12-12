import CubicParam
import CubicBasic
import Mathlib.Tactic.Linarith

namespace BinomialRows.Cubic

def profile (B : ℕ) (a b : Param) (i : ℕ) : ℕ :=
  (32 * (B : ℤ) + 1 + blend a b ((i : ℤ) - 8 * (B : ℤ))).toNat

theorem level_zero {B : ℕ} {a : Param} (ha : Valid B a) : level a 0 = 0 := by
  have hv : 2 * (a.v : ℤ) < a.h := by exact_mod_cast ha.2.2.2.2
  simpa [level] using Int.ediv_eq_zero_of_lt (by omega) hv

theorem center {B : ℕ} {a b : Param} (ha : Valid B a) : profile B a b (8 * B) = 32 * B + 1 := by
  simp [profile, blend, level_zero ha]
  omega

private lemma level_bounds {B : ℕ} {a : Param} (ha : Valid B a) {z M : ℤ}
    (hl : -M ≤ z) (hu : z ≤ M) : -(4 * M) ≤ level a z ∧ level a z ≤ 4 * M := by
  have hM : 0 ≤ M := by omega
  have ha' : (a.u : ℤ) < a.h := by exact_mod_cast ha.2.1
  have hv : 2 * (a.v : ℤ) < a.h := by exact_mod_cast ha.2.2.2.2
  have hh : (0 : ℤ) < a.h := by omega
  have hm := mul_le_mul_of_nonneg_left ha'.le hM
  have hq : -M ≤ ((a.u : ℤ) * z + 2 * (a.v : ℤ)) / a.h := by
    apply (Int.le_ediv_iff_mul_le hh).mpr
    linarith only [hm, mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg a.u),
      Int.natCast_nonneg a.v]
  have hq' : ((a.u : ℤ) * z + 2 * (a.v : ℤ)) / a.h < M + 1 := by
    apply (Int.ediv_lt_iff_lt_mul hh).mpr
    linarith only [hm, mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg a.u), hv]
  unfold level
  omega

private lemma level_growth {B : ℕ} {a : Param} (ha : Valid B a) (z : ℤ) :
    level a z + 3 ≤ level a (z + 1) := by
  have hh : (0 : ℤ) < a.h := by exact_mod_cast ha.1.trans ha.2.1
  have h : (a.u : ℤ) * z + 2 * (a.v : ℤ) ≤ (a.u : ℤ) * (z + 1) + 2 * (a.v : ℤ) := by
    rw [mul_add, mul_one]
    omega
  have := Int.ediv_le_ediv hh h
  unfold level
  omega

private lemma blend_growth {B : ℕ} {a b : Param} (ha : Valid B a) (hb : Valid B b) (z : ℤ) :
    blend a b z + 3 ≤ blend a b (z + 1) := by
  unfold blend
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [ite_eq_left hz.le, ite_eq_left (show z + 1 ≤ 0 by omega)]
    exact level_growth ha z
  · subst z
    simpa [level_zero ha, level_zero hb] using level_growth hb 0
  · rw [ite_eq_right (not_le.mpr hz), ite_eq_right (show ¬ z + 1 ≤ 0 by omega)]
    exact level_growth hb z

private lemma blend_bounds {B : ℕ} {a b : Param} (ha : Valid B a) (hb : Valid B b)
    (i : ℕ) (hi : i < 16 * B + 1) :
    -(32 * (B : ℤ)) ≤ blend a b ((i : ℤ) - 8 * (B : ℤ)) ∧
      blend a b ((i : ℤ) - 8 * (B : ℤ)) ≤ 32 * (B : ℤ) := by
  have hl : -(8 * (B : ℤ)) ≤ (i : ℤ) - 8 * (B : ℤ) := by omega
  have hu : (i : ℤ) - 8 * (B : ℤ) ≤ 8 * (B : ℤ) := by omega
  unfold blend
  split
  · have := level_bounds ha hl hu
    omega
  · have := level_bounds hb hl hu
    omega

theorem profile_cast {B : ℕ} {a b : Param} (ha : Valid B a) (hb : Valid B b)
    (i : ℕ) (hi : i < 16 * B + 1) :
    (profile B a b i : ℤ) = 32 * (B : ℤ) + 1 + blend a b ((i : ℤ) - 8 * (B : ℤ)) := by
  have := (blend_bounds ha hb i hi).1
  exact Int.toNat_of_nonneg (by omega)

theorem profile_spaced {B N : ℕ} {a b : Param} (ha : Valid B a) (hb : Valid B b)
    (hn : 64 * B + 2 ≤ N) : Spaced (16 * B + 1) N (profile B a b) := by
  constructor
  · intro i hi
    have := profile_cast ha hb i hi
    have h := blend_bounds ha hb i hi
    omega
  · intro i hi
    have h := profile_cast ha hb i (by omega)
    have h' := profile_cast ha hb (i + 1) hi
    have hg := blend_growth ha hb ((i : ℤ) - 8 * (B : ℤ))
    rw [show ((i + 1 : ℕ) : ℤ) - 8 * (B : ℤ) = (i : ℤ) - 8 * (B : ℤ) + 1 by omega] at h'
    omega

end BinomialRows.Cubic
