import SevenGram
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Explicit squares for both certificates at a fixed first triple. -/

namespace SevenCoupons

noncomputable section
open Finset

def feature (a : ℕ → ℤ) (x y : Triple) : ℝ := a (meet x y)

def innerVec (a : ℕ → ℤ) (x y : Triple) (i : Point) : ℝ :=
  feature a x y * coord x.val y i

def outerVec (a : ℕ → ℤ) (x y : Triple) (j : Point) : ℝ :=
  feature a x y * coord (rest x) y j

def tensor (x y : Triple) (ij : Point × Point) : ℝ :=
  has y ij.1 * outerVec oneOnly x y ij.2

def K (row : ℕ → ℕ → ℕ → ℕ → ℤ) (x y z : Triple) : ℝ :=
  row (meet x y) (meet x z) (meet y z) (common x y z)

theorem inner_dot (w : ℕ → ℤ) (x y z : Triple) :
    dotOn x.val (innerVec w x y) (innerVec w x z) =
    feature w x y * feature w x z *
      (3 * (inside (meet x y) (meet x z) (common x y z) : ℝ)) := by
  unfold innerVec
  rw [dot_scale, dot_inside]

theorem outer_dot (w : ℕ → ℤ) (x y z : Triple) :
    dotOn (rest x) (outerVec w x y) (outerVec w x z) =
    feature w x y * feature w x z *
      (4 * (outside (meet x y) (meet x z) (meet y z) (common x y z) : ℝ)) := by
  unfold outerVec
  rw [dot_scale, dot_outside]

theorem tensor_dot (x y z : Triple) :
    dotOn (x.val ×ˢ rest x) (tensor x y) (tensor x z) =
      (common x y z : ℝ) * dotOn (rest x) (outerVec oneOnly x y) (outerVec oneOnly x z) := by
  have he : (common x y z : ℝ) = dotOn x.val (has y) (has z) := (dot_has x.val y z).symm
  rw [he]
  unfold dotOn tensor
  rw [sum_product, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem omit_squares (x : Triple) :
    K omitRow x = fun y z =>
      2916 * (feature eta x y * feature eta x z) +
      972 * dotOn x.val (innerVec oneOnly x y) (innerVec oneOnly x z) +
      (729/4) * dotOn (x.val ×ˢ rest x) (tensor x y) (tensor x z) := by
  funext y z
  rw [inner_dot, tensor_dot, outer_dot]
  simp only [K, omitRow, feature, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  ring

theorem draw_squares (x : Triple) :
    K drawRow x = fun y z =>
      4 * (feature alpha x y * feature alpha x z) +
      32 * dotOn x.val (innerVec innerWeight x y) (innerVec innerWeight x z) +
      (5/4) * dotOn (rest x) (outerVec outerWeight x y) (outerVec outerWeight x z) := by
  funext y z
  rw [inner_dot, outer_dot]
  simp only [K, drawRow, feature, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

theorem omit_decomp (p : Law) (x : Triple) :
    quad p (K omitRow x) =
      2916 * (avg p (feature eta x))^2 +
      972 * energy p x.val (innerVec oneOnly x) +
      (729/4) * energy p (x.val ×ˢ rest x) (tensor x) := by
  rw [omit_squares]
  simp only [quad_add, quad_scale, quad_square, quad_dot]

theorem draw_decomp (p : Law) (x : Triple) :
    quad p (K drawRow x) =
      4 * (avg p (feature alpha x))^2 +
      32 * energy p x.val (innerVec innerWeight x) +
      (5/4) * energy p (rest x) (outerVec outerWeight x) := by
  rw [draw_squares]
  simp only [quad_add, quad_scale, quad_square, quad_dot]

theorem omit_nonnegative (p : Law) (x : Triple) : 0 ≤ quad p (K omitRow x) := by
  rw [omit_decomp]
  linarith only [sq_nonneg (avg p (feature eta x)),
    energy_nonneg p x.val (innerVec oneOnly x), energy_nonneg p (x.val ×ˢ rest x) (tensor x)]

theorem draw_nonnegative (p : Law) (x : Triple) : 0 ≤ quad p (K drawRow x) := by
  rw [draw_decomp]
  linarith only [sq_nonneg (avg p (feature alpha x)),
    energy_nonneg p x.val (innerVec innerWeight x), energy_nonneg p (rest x) (outerVec outerWeight x)]

theorem omit_zero (p : Law) (x : Triple) (h : quad p (K omitRow x) = 0) :
    avg p (feature eta x) = 0 ∧ energy p x.val (innerVec oneOnly x) = 0 ∧
    energy p (x.val ×ˢ rest x) (tensor x) = 0 := by
  rw [omit_decomp] at h
  have a := sq_nonneg (avg p (feature eta x))
  have b := energy_nonneg p x.val (innerVec oneOnly x)
  have c := energy_nonneg p (x.val ×ˢ rest x) (tensor x)
  refine ⟨sq_eq_zero_iff.mp ?_, ?_, ?_⟩ <;> linarith

theorem draw_zero (p : Law) (x : Triple) (h : quad p (K drawRow x) = 0) :
    avg p (feature alpha x) = 0 := by
  rw [draw_decomp] at h
  apply sq_eq_zero_iff.mp
  linarith only [h, sq_nonneg (avg p (feature alpha x)),
    energy_nonneg p x.val (innerVec innerWeight x), energy_nonneg p (rest x) (outerVec outerWeight x)]

end
end SevenCoupons
