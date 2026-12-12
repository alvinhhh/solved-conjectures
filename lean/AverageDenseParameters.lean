import AverageDenseScalar
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Transport.Average

theorem dense_density_bound {η : ℝ} (hη : 0 < η) {T m n : ℕ}
    (hT : 1 ≤ η ^ 2 * T) (hm : 1 ≤ m) (_hmn : m ≤ n)
    (hregime : T * n ≤ m * (m - 1)) :
    (n : ℝ) / m ≤ η * Real.sqrt n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hregimeR : (T : ℝ) * n ≤ (m : ℝ) * (m - 1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm]
    exact_mod_cast hregime
  have hn : (n : ℝ) ≤ (η * m) ^ 2 := by
    calc
      (n : ℝ) ≤ (η ^ 2 * T) * n := by nlinarith only [hT, hn0]
      _ = η ^ 2 * ((T : ℝ) * n) := by ring
      _ ≤ η ^ 2 * ((m : ℝ) * (m - 1)) :=
        mul_le_mul_of_nonneg_left hregimeR (sq_nonneg η)
      _ ≤ (η * m) ^ 2 := by
        nlinarith only [mul_nonneg (sq_nonneg η) hm0.le]
  have hs : Real.sqrt n ≤ η * m :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hη.le hm0.le, hn⟩
  apply (div_le_iff₀ hm0).mpr
  calc
    (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn0).symm
    _ ≤ (η * m) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg n)
    _ = _ := by ring

theorem U_le_mul_sqrt {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n) :
    U m n ≤ (m : ℝ) * Real.sqrt n := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : (n : ℝ) * ((m : ℝ) * (m - 1)) ≤ ((m : ℝ) * Real.sqrt n) ^ 2 := by
    calc
      (n : ℝ) * ((m : ℝ) * (m - 1)) ≤ n * (m : ℝ) ^ 2 := by
        gcongr
        nlinarith only [hm0]
      _ = _ := by rw [mul_pow, Real.sq_sqrt hn0]; ring
  have hu := (U_sq hm hn).trans hs
  have hp : 0 ≤ (m : ℝ) * Real.sqrt n := by positivity
  nlinarith only [hu, hp]

end Transport.Average
