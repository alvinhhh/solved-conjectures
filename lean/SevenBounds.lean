import SevenVectors

/-! Three independent draws. The laws below may assign probability zero to any triple. -/

namespace SevenCoupons

open Finset
noncomputable section

abbrev Event := Triple → Triple → Triple → ℝ

def cube (p : Law) (f : Event) : ℝ := avg p fun x => quad p (f x)

def rotations (f : Event) : Event := fun x y z => f x y z + f y z x + f z x y

def omitted : Event := fun x y z => if common x y z = 0 then 1 else 0

def drawn : Event := fun x y z => if joined x y z = 7 then 1 else 0

def certO : Event := K omitRest

def certD : Event := K drawRest

theorem cube_rotate (p : Law) (f : Event) :
    cube p (fun x y z => f y z x) = cube p f := by
  simp only [cube, quad, avg, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  ring

theorem cube_add (p : Law) (f g : Event) :
    cube p (fun x y z => f x y z + g x y z) = cube p f + cube p g := by
  simp only [cube, quad_add, avg_add]

theorem cube_rotations (p : Law) (f : Event) : cube p (rotations f) = 3 * cube p f := by
  unfold rotations
  rw [cube_add, cube_add, cube_rotate p f, cube_rotate p (fun x y z => f y z x),
    cube_rotate p f]
  ring

theorem cube_scale_sub (p : Law) (total : ∑ x, p x = 1) (f g : Event) (c d : ℝ) :
    cube p (fun x y z => c - d * f x y z - g x y z) =
      c - d * cube p f - cube p g := by
  simp only [cube, quad, avg_sub, avg_scale, avg_const p total]

theorem cube_pos (p : Law) (hp : ∀ x, 0 ≤ p x) (f : Event) (hf : ∀ x y z, 0 ≤ f x y z) :
    0 ≤ cube p f := avg_pos p _ hp fun x => avg_pos p _ hp fun y => avg_pos p _ hp (hf x y)

theorem cube_zero (p : Law) (hp : ∀ x, 0 ≤ p x) (f : Event) (hf : ∀ x y z, 0 ≤ f x y z)
    (hs : cube p f = 0) (x y z : Triple) (hx : 0 < p x) (hy : 0 < p y) (hz : 0 < p z) :
    f x y z = 0 := by
  have h₁ := avg_zero p (fun a => quad p (f a)) hp
    (fun a => avg_pos p _ hp fun b => avg_pos p _ hp (hf a b)) hs x hx
  have h₂ := avg_zero p (fun b => avg p (f x b)) hp
    (fun b => avg_pos p _ hp (hf x b)) h₁ y hy
  exact avg_zero p _ hp (hf x y) h₂ z hz

theorem rotations_K (row : ℕ → ℕ → ℕ → ℕ → ℤ) (x y z : Triple) :
    rotations (K row) x y z =
    (cycleTotal row (meet x y) (meet x z) (meet y z) (common x y z) : ℝ) := by
  unfold rotations K cycleTotal
  rw [meet_comm y x, meet_comm z x, meet_comm z y, common_cycle x y z, ← common_cycle z x y]
  simp only [Int.cast_add]

theorem omit_pt : certO = fun x y z =>
    8748 - 11664 * omitted x y z - rotations (K omitRow) x y z := by
  funext x y z
  rw [rotations_K]
  simp [certO, K, omitRest, omitted]

theorem draw_pt : certD = fun x y z =>
    3888 - 11664 * drawn x y z - rotations (K drawRow) x y z := by
  funext x y z
  rw [rotations_K]
  have hh : 9 + common x y z = 7 + meet x y + meet x z + meet y z ↔ joined x y z = 7 := by
    have := joined_size x y z
    omega
  simp [certD, K, drawRest, drawn, hh]

theorem certO_pos (x y z : Triple) : 0 ≤ certO x y z := by
  unfold certO K
  exact_mod_cast (row_bounds x y z).1

theorem certD_pos (x y z : Triple) : 0 ≤ certD x y z := by
  unfold certD K
  exact_mod_cast (row_bounds x y z).2

theorem omit_identity (p : Law) (total : ∑ x, p x = 1) :
    cube p certO = 8748 - 11664 * cube p omitted - 3 * cube p (K omitRow) := by
  rw [omit_pt, cube_scale_sub p total, cube_rotations]

theorem draw_identity (p : Law) (total : ∑ x, p x = 1) :
    cube p certD = 3888 - 11664 * cube p drawn - 3 * cube p (K drawRow) := by
  rw [draw_pt, cube_scale_sub p total, cube_rotations]

theorem three_draw_bounds (p : Law) (hp : ∀ x, 0 ≤ p x) (total : ∑ x, p x = 1) :
    cube p omitted ≤ 3 / 4 ∧ cube p drawn ≤ 1 / 3 := by
  constructor
  · have h : 0 ≤ cube p (K omitRow) := avg_pos p _ hp (omit_nonnegative p)
    linarith only [h, omit_identity p total, cube_pos p hp certO certO_pos]
  · have h : 0 ≤ cube p (K drawRow) := avg_pos p _ hp (draw_nonnegative p)
    linarith only [h, draw_identity p total, cube_pos p hp certD certD_pos]

end
end SevenCoupons
