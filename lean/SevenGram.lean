import SevenCenter
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Expectations of products under independent sampling. -/

namespace SevenCoupons

noncomputable section
open Finset

abbrev Law := Triple → ℝ
abbrev Kernel := Triple → Triple → ℝ

def avg (p f : Law) : ℝ := ∑ x, p x * f x

def quad (p : Law) (K : Kernel) : ℝ := avg p fun y => avg p (K y)

def energy {ι : Type} (p : Law) (s : Finset ι) (f : Triple → ι → ℝ) : ℝ :=
  ∑ i ∈ s, (avg p (fun y => f y i)) ^ 2

theorem avg_pos (p f : Law) (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avg p f := sum_nonneg fun x _ => mul_nonneg (hp x) (hf x)

theorem avg_zero (p f : Law) (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x)
    (hz : avg p f = 0) (x : Triple) (hx : 0 < p x) : f x = 0 := by
  have hs := (sum_eq_zero_iff_of_nonneg
    (s := (univ : Finset Triple)) (f := fun y => p y * f y)
    (fun i _ => mul_nonneg (hp i) (hf i))).mp hz x (mem_univ _)
  exact (mul_eq_zero.mp hs).resolve_left hx.ne'

theorem energy_nonneg {ι : Type} (p : Law) (s : Finset ι) (f : Triple → ι → ℝ) :
    0 ≤ energy p s f := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_zero {ι : Type} (p : Law) (s : Finset ι) (f : Triple → ι → ℝ)
    (hz : energy p s f = 0) (i : ι) (hi : i ∈ s) :
    avg p (fun y => f y i) = 0 := by
  have hs := (sum_eq_zero_iff_of_nonneg
    (s := s) (f := fun j => (avg p (fun y => f y j)) ^ 2)
    (fun j _ => sq_nonneg _)).mp hz i hi
  exact sq_eq_zero_iff.mp hs

theorem avg_add (p f g : Law) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (p f g : Law) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_scale (p : Law) (c : ℝ) (f : Law) :
    avg p (fun x => c * f x) = c * avg p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_const (p : Law) (hp : ∑ x, p x = 1) (c : ℝ) :
    avg p (fun _ => c) = c := by
  rw [avg, ← sum_mul, hp, one_mul]

theorem quad_add (p : Law) (K L : Kernel) :
    quad p (fun y z => K y z + L y z) = quad p K + quad p L := by
  simp only [quad, avg_add]

theorem quad_scale (p : Law) (c : ℝ) (K : Kernel) :
    quad p (fun y z => c * K y z) = c * quad p K := by
  simp only [quad, avg_scale]

theorem quad_square (p f : Law) :
    quad p (fun y z => f y * f z) = (avg p f) ^ 2 := by
  unfold quad
  simp only [avg_scale]
  unfold avg
  simp only [← mul_assoc]
  rw [← sum_mul, sq]

theorem avg_sum {ι : Type} (p : Law) (s : Finset ι) (f : Triple → ι → ℝ) :
    avg p (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg p (fun x => f x i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem quad_dot {ι : Type} (p : Law) (s : Finset ι) (f : Triple → ι → ℝ) :
    quad p (fun y z => dotOn s (f y) (f z)) = energy p s f := by
  unfold dotOn energy quad
  simp only [avg_sum]
  exact sum_congr rfl fun i _ => quad_square p (fun y => f y i)

theorem dot_scale {ι : Type} (s : Finset ι) (a b : ℝ) (f g : ι → ℝ) :
    dotOn s (fun i => a * f i) (fun i => b * g i) = a*b*dotOn s f g := by
  unfold dotOn
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end
end SevenCoupons
