import SevenRegions
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Centered incidence vectors on a triple and its complement. -/

namespace SevenCoupons

open Finset
noncomputable section

def has (y : Triple) (i : Point) : ℝ := if i ∈ y.val then 1 else 0

def coord (s : Finset Point) (y : Triple) (i : Point) : ℝ :=
  (s.card : ℝ) * has y i - (s ∩ y.val).card

def dotOn {ι : Type} (s : Finset ι) (f g : ι → ℝ) : ℝ := ∑ i ∈ s, f i * g i

theorem sum_has (s : Finset Point) (y : Triple) :
    ∑ i ∈ s, has y i = ((s ∩ y.val).card : ℝ) := by
  unfold has
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2

theorem dot_has (s : Finset Point) (y z : Triple) :
    dotOn s (has y) (has z) = ((s ∩ y.val ∩ z.val).card : ℝ) := by
  calc
    _ = ∑ i ∈ s, if i ∈ y.val then has z i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ y.val <;> simp [has, hi]
    _ = ∑ i ∈ s ∩ y.val, has z i := by
      rw [← sum_filter]
      congr 1
    _ = _ := sum_has _ _

theorem center_dot (s : Finset Point) (y z : Triple) :
    dotOn s (coord s y) (coord s z) = (s.card : ℝ) *
      (s.card * ((s ∩ y.val ∩ z.val).card : ℝ) -
        (s ∩ y.val).card * ((s ∩ z.val).card : ℝ)) := by
  let n := (s.card : ℝ)
  let a := ((s ∩ y.val).card : ℝ)
  let b := ((s ∩ z.val).card : ℝ)
  calc
    _ = ∑ i ∈ s, (n*n*(has y i * has z i) - n*b*has y i - n*a*has z i + a*b) := by
      apply sum_congr rfl
      intro i _
      dsimp [coord, n, a, b]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
        ← mul_sum, ← mul_sum, sum_has, sum_has, sum_const, nsmul_eq_mul]
      have hd := dot_has s y z
      unfold dotOn at hd
      rw [hd]
      dsimp [n,a,b]
      ring

def rest (x : Triple) : Finset Point := univ \ x.val

theorem rest_four (x : Triple) : (rest x).card = 4 := by
  unfold rest
  rw [card_sdiff_of_subset (subset_univ _), all_seven, x.property]

theorem rest_count (x : Triple) (s : Finset Point) :
    ((rest x ∩ s).card : ℝ) = (s.card : ℝ) - (x.val ∩ s).card := by
  have he : rest x ∩ s = s \ x.val := by
    ext i
    simp [rest, and_comm]
  rw [he, card_sdiff, Nat.cast_sub (card_le_card inter_subset_right)]

theorem dot_inside (x y z : Triple) :
    dotOn x.val (coord x.val y) (coord x.val z) =
      3 * (inside (meet x y) (meet x z) (common x y z) : ℝ) := by
  rw [center_dot, x.property]
  simp [inside, meet, common]

theorem dot_outside (x y z : Triple) :
    dotOn (rest x) (coord (rest x) y) (coord (rest x) z) =
      4 * (outside (meet x y) (meet x z) (meet y z) (common x y z) : ℝ) := by
  rw [center_dot, rest_four, inter_assoc, rest_count, rest_count, rest_count,
    y.property, z.property]
  simp [outside, meet, common, inter_assoc]

end
end SevenCoupons
