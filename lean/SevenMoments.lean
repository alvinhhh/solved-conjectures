import SevenBounds

/-! Equality forces zero slack on the entire support and vanishing first moments. -/

namespace SevenCoupons
noncomputable section
open Finset

structure Distribution (p : Law) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

def supportZero (p : Law) (f : Event) : Prop :=
  ∀ x y z, 0 < p x → 0 < p y → 0 < p z → f x y z = 0

def mass (x y : Triple) : ℝ := if x = y then 1 else 0

def apart (x y : Triple) : ℝ := if meet x y = 0 then 1 else 0

def group (x y : Triple) : ℝ := if meet x y = 1 then 1 else 0

theorem avg_active (p f g : Law) (hp : Distribution p)
    (ha : ∀ y, 0 < p y → f y = g y) : avg p f = avg p g := by
  apply sum_congr rfl
  intro y _
  rcases (hp.nonneg y).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  · rw [ha y h]

theorem avg_mass (p : Law) (x : Triple) : avg p (mass x) = p x := by
  simp [avg, mass]

theorem avg_exists (p f : Law) (hp : Distribution p) (hf : 0 < avg p f) :
    ∃ y, 0 < p y ∧ 0 < f y := by
  by_contra! h
  refine hf.not_ge (sum_nonpos ?_)
  intro i _
  rcases (hp.nonneg i).eq_or_lt with hi|hi
  · simp [← hi]
  · exact mul_nonpos_of_nonneg_of_nonpos hi.le (h i hi)

theorem avg_at (p f : Law) (hp : Distribution p) (hf : ∀ y, 0 ≤ f y)
    (y : Triple) (hy : 0 < p y) (he : 0 < f y) : 0 < avg p f := by
  exact (mul_pos hy he).trans_le
    (single_le_sum (f := fun i => p i * f i) (fun i _ => mul_nonneg (hp.nonneg i) (hf i))
      (mem_univ y))

theorem equality_omit (p : Law) (hp : Distribution p) (he : cube p omitted = 3 / 4) :
    supportZero p certO ∧
    ∀ x, 0 < p x → avg p (feature eta x) = 0 ∧
      energy p x.val (innerVec oneOnly x) = 0 ∧
      energy p (x.val ×ˢ rest x) (tensor x) = 0 := by
  have hq : 0 ≤ cube p (K omitRow) := avg_pos p _ hp.nonneg (omit_nonnegative p)
  have hs := cube_pos p hp.nonneg certO certO_pos
  have hi := omit_identity p hp.total
  have hc : cube p certO = 0 := by linarith
  have hk : cube p (K omitRow) = 0 := by linarith
  refine ⟨cube_zero p hp.nonneg certO certO_pos hc, fun x hx => omit_zero p x ?_⟩
  exact avg_zero p _ hp.nonneg (omit_nonnegative p) hk x hx

theorem equality_draw (p : Law) (hp : Distribution p) (he : cube p drawn = 1 / 3) :
    supportZero p certD ∧ ∀ x, 0 < p x → avg p (feature alpha x) = 0 := by
  have hq : 0 ≤ cube p (K drawRow) := avg_pos p _ hp.nonneg (draw_nonnegative p)
  have hs := cube_pos p hp.nonneg certD certD_pos
  have hi := draw_identity p hp.total
  have hc : cube p certD = 0 := by linarith
  have hk : cube p (K drawRow) = 0 := by linarith
  refine ⟨cube_zero p hp.nonneg certD certD_pos hc, fun x hx => draw_zero p x ?_⟩
  exact avg_zero p _ hp.nonneg (draw_nonnegative p) hk x hx

theorem group_inner (x y : Triple) (i : Point) :
    innerVec oneOnly x y i = 3 * (group x y * has y i) - group x y := by
  unfold innerVec feature coord group oneOnly
  change (↑(if meet x y = 1 then (1 : ℤ) else 0) : ℝ) *
    ((x.val.card : ℝ) * has y i - (meet x y : ℝ)) = _
  rw [x.property]
  by_cases h : meet x y = 1 <;> simp [h]

theorem group_tensor (x y : Triple) (i j : Point) :
    tensor x y (i, j) = 4 * (group x y * has y i * has y j) -
      2 * (group x y * has y i) := by
  change has y i * (feature oneOnly x y *
    ((rest x).card * has y j - ((rest x ∩ y.val).card : ℝ))) = _
  rw [rest_four, rest_count, y.property]
  unfold group feature oneOnly meet
  by_cases h : (x.val ∩ y.val).card = 1
  · simp [h]
    ring
  · simp [h]

theorem extend_single (p : Law) (hp : Distribution p) (he : cube p omitted = 3 / 4)
    (x y : Triple) (hx : 0 < p x) (hy : 0 < p y) (ha : meet x y = 1)
    (i j : Point) (hi : i ∈ x.val) (hj : j ∉ x.val) :
    ∃ z, 0 < p z ∧ meet x z = 1 ∧ i ∈ z.val ∧ j ∈ z.val := by
  have hh := (equality_omit p hp he).2 x hx
  have h₁ := energy_zero _ _ _ hh.2.1 i hi
  have hm : (i, j) ∈ x.val ×ˢ rest x := by simp [hi, hj, rest]
  have h₂ := energy_zero _ _ _ hh.2.2 (i,j) hm
  simp only [group_inner, avg_sub, avg_scale] at h₁
  simp only [group_tensor, avg_sub, avg_scale] at h₂
  have h₃ := avg_at p (group x) hp (fun a => by unfold group; split <;> norm_num)
    y hy (by simp [group, ha])
  have h₄ : 0 < avg p (fun z => group x z * has z i * has z j) := by
    linarith only [h₁, h₂, h₃]
  obtain ⟨z,hz,hpos⟩ := avg_exists _ _ hp h₄
  refine ⟨z,hz,?_,?_,?_⟩
  · by_contra hn
    simp [group, hn] at hpos
  · by_contra hn
    simp [has, hn] at hpos
  · by_contra hn
    simp [has, hn] at hpos

end
end SevenCoupons
