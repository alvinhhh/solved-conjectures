import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The domino optimization (step B4 of the OP-4472 lower bound)

Dominoes `0, …, n-1` are laid out in order.  Domino `j` has mass `m j ≥ 0` and height `g j`.
The mass strictly before `j` is `∑ i ∈ range j, m i`, the mass strictly after it is
`∑ i ∈ Ico (j + 1) n, m i`, and the total mass is `∑ i ∈ range n, m i`.

From the cap `g j ≤ P`, the prefix constraint `g j ≤ β₁ + bef j` and the suffix constraint
`g j ≤ β₂ + aft j` we derive

  `4 (2h - 1) ∑ m j * g j ≤ (β₁ + β₂ + 2 (h - 1) P + A)²`     (`domino_optimization`)

for every real `h ≥ 1`.  No integral is used: the area under `min (P, β₁ + s, β₂ + A - s)` is
replaced by a potential made of squared positive parts, which telescopes along the dominoes.
-/

namespace DominoRate

open Finset

/-! ### The potential -/

/-- One domino of mass `m` whose deficit `d` dominates both ramps `p` and `q`
(with `p + q ≤ m`, so the two ramps do not overlap outside this domino). -/
theorem step (p q m d : ℝ) (hm : 0 ≤ m) (hpq : p + q ≤ m) (hd : 0 ≤ d)
    (hp : p ≤ d) (hq : q ≤ d) :
    (max p 0) ^ 2 + (max q 0) ^ 2 ≤
      (max (p - m) 0) ^ 2 + (max (q - m) 0) ^ 2 + 2 * m * d := by
  have hmd : 0 ≤ m * d := mul_nonneg hm hd
  rcases le_total p 0 with hp0 | hp0 <;> rcases le_total q 0 with hq0 | hq0
  · rw [max_eq_right hp0, max_eq_right hq0]
    nlinarith [sq_nonneg (max (p - m) 0), sq_nonneg (max (q - m) 0)]
  · rw [max_eq_right hp0, max_eq_left hq0]
    rcases le_total q m with hqm | hqm
    · rw [max_eq_right (by linarith : q - m ≤ 0)]
      nlinarith [sq_nonneg (max (p - m) 0), mul_le_mul hqm hq hq0 hm]
    · rw [max_eq_left (by linarith : 0 ≤ q - m)]
      nlinarith [sq_nonneg (max (p - m) 0), mul_nonneg hm (sub_nonneg.2 hq), mul_nonneg hm hm]
  · rw [max_eq_left hp0, max_eq_right hq0]
    rcases le_total p m with hpm | hpm
    · rw [max_eq_right (by linarith : p - m ≤ 0)]
      nlinarith [sq_nonneg (max (q - m) 0), mul_le_mul hpm hp hp0 hm]
    · rw [max_eq_left (by linarith : 0 ≤ p - m)]
      nlinarith [sq_nonneg (max (q - m) 0), mul_nonneg hm (sub_nonneg.2 hp), mul_nonneg hm hm]
  · rw [max_eq_left hp0, max_eq_left hq0, max_eq_right (by linarith : p - m ≤ 0),
      max_eq_right (by linarith : q - m ≤ 0)]
    nlinarith [mul_le_mul_of_nonneg_left hp hp0, mul_le_mul_of_nonneg_left hq hq0,
      mul_le_mul_of_nonneg_right hpq hd]

/-- The area between the cap and the two ramps over a base of length `A`: the left ramp has
depth `x` at the left end, the right ramp has depth `y` at the right end, both have slope one.
For `x + y ≤ A` this equals `∫₀ᴬ max (0, x - s, y - (A - s)) ds`. -/
noncomputable def gap (x y A : ℝ) : ℝ :=
  ((max x 0) ^ 2 - (max (x - A) 0) ^ 2 + (max y 0) ^ 2 - (max (y - A) 0) ^ 2) / 2

theorem gap_step (x y S mn dn : ℝ) (hm : 0 ≤ mn) (hxy : x + y ≤ S + mn) (hd : 0 ≤ dn)
    (hx : x - S ≤ dn) (hy : y ≤ dn) :
    gap x y (S + mn) ≤ gap x (y - mn) S + mn * dn := by
  have h := step (x - S) y mn dn hm (by linarith) hd hx hy
  have e1 : x - (S + mn) = x - S - mn := by ring
  have e2 : y - (S + mn) = y - mn - S := by ring
  unfold gap
  rw [e1, e2]
  linarith

theorem gap_nonneg (x y A : ℝ) (hA : 0 ≤ A) : 0 ≤ gap x y A := by
  have hx : max (x - A) 0 ≤ max x 0 := max_le_max (by linarith) le_rfl
  have hy : max (y - A) 0 ≤ max y 0 := max_le_max (by linarith) le_rfl
  have hx0 : 0 ≤ max (x - A) 0 := le_max_right _ _
  have hy0 : 0 ≤ max (y - A) 0 := le_max_right _ _
  unfold gap
  nlinarith [mul_le_mul hx hx hx0 (le_trans hx0 hx), mul_le_mul hy hy hy0 (le_trans hy0 hy)]

theorem gap_eq (x y A : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ A) :
    gap x y A = (x ^ 2 + y ^ 2) / 2 := by
  unfold gap
  rw [max_eq_right (by linarith : x - A ≤ 0), max_eq_right (by linarith : y - A ≤ 0),
    max_eq_left hx, max_eq_left hy]
  ring

/-! ### Telescoping along the dominoes -/

/-- Deficit form.  If every deficit `d j ≥ 0` dominates the left ramp `x - bef j` and the right
ramp `y - aft j`, and the ramps fit (`x + y ≤ A`), the total weighted deficit is at least `gap`. -/
theorem deficit_ge (m d : ℕ → ℝ) : ∀ (n : ℕ) (x y : ℝ),
    (∀ j < n, 0 ≤ m j) → (∀ j < n, 0 ≤ d j) →
    (∀ j < n, x - ∑ i ∈ range j, m i ≤ d j) →
    (∀ j < n, y - ∑ i ∈ Ico (j + 1) n, m i ≤ d j) →
    x + y ≤ ∑ i ∈ range n, m i →
    gap x y (∑ i ∈ range n, m i) ≤ ∑ j ∈ range n, m j * d j := by
  intro n
  induction n with
  | zero =>
    intro x y _ _ _ _ _
    simp only [gap, range_zero, sum_empty, sub_zero]
    linarith
  | succ n ih =>
    intro x y hm hd hx hy hxy
    rw [sum_range_succ] at hxy
    have hyn := hy n (Nat.lt_succ_self n)
    rw [Ico_self, sum_empty, sub_zero] at hyn
    have ih' := ih x (y - m n)
      (fun j hj => hm j (Nat.lt_succ_of_lt hj))
      (fun j hj => hd j (Nat.lt_succ_of_lt hj))
      (fun j hj => hx j (Nat.lt_succ_of_lt hj))
      (fun j hj => by
        have h1 := hy j (Nat.lt_succ_of_lt hj)
        rw [sum_Ico_succ_top (Nat.succ_le_of_lt hj)] at h1
        linarith)
      (by linarith)
    have hs := gap_step x y (∑ i ∈ range n, m i) (m n) (d n) (hm n (Nat.lt_succ_self n)) hxy
      (hd n (Nat.lt_succ_self n)) (hx n (Nat.lt_succ_self n)) hyn
    rw [sum_range_succ, sum_range_succ]
    linarith

/-- Mass before, on and after domino `j` adds up to the total mass. -/
theorem mass_split (m : ℕ → ℝ) (n j : ℕ) (hj : j < n) :
    ∑ i ∈ range j, m i + m j + ∑ i ∈ Ico (j + 1) n, m i = ∑ i ∈ range n, m i := by
  rw [sum_Ico_eq_sub m (Nat.succ_le_of_lt hj), sum_range_succ]
  ring

/-! ### Area estimates -/

/-- General area estimate: under a cap `a` with `2a ≤ β₁ + β₂ + A`, the weighted sum is at
most the rectangle `a * A` minus the two corner triangles, measured exactly by `gap`. -/
theorem sum_le_area (m g : ℕ → ℝ) (n : ℕ) (a b₁ b₂ : ℝ)
    (hm : ∀ j < n, 0 ≤ m j) (hcap : ∀ j < n, g j ≤ a)
    (hpre : ∀ j < n, g j ≤ b₁ + ∑ i ∈ range j, m i)
    (hsuf : ∀ j < n, g j ≤ b₂ + ∑ i ∈ Ico (j + 1) n, m i)
    (h2 : 2 * a ≤ b₁ + b₂ + ∑ i ∈ range n, m i) :
    ∑ j ∈ range n, m j * g j ≤
      a * (∑ i ∈ range n, m i) - gap (a - b₁) (a - b₂) (∑ i ∈ range n, m i) := by
  have key : gap (a - b₁) (a - b₂) (∑ i ∈ range n, m i) ≤ ∑ j ∈ range n, m j * (a - g j) :=
    deficit_ge m (fun j => a - g j) n (a - b₁) (a - b₂) hm
      (fun j hj => sub_nonneg.2 (hcap j hj))
      (fun j hj => by
        have h1 := hpre j hj
        show a - b₁ - ∑ i ∈ range j, m i ≤ a - g j
        linarith)
      (fun j hj => by
        have h1 := hsuf j hj
        show a - b₂ - ∑ i ∈ Ico (j + 1) n, m i ≤ a - g j
        linarith)
      (by linarith)
  have e : ∑ j ∈ range n, m j * (a - g j) =
      (∑ j ∈ range n, m j) * a - ∑ j ∈ range n, m j * g j := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  rw [e] at key
  linarith

/-- Capped regime (`v ≥ 0` in the written proof): `I ≤ P A - p₁²/2 - p₂²/2`
with `pᵢ = P - βᵢ ≥ 0` and `p₁ + p₂ ≤ A`. -/
theorem sum_le_capped_area (m g : ℕ → ℝ) (n : ℕ) (P b₁ b₂ : ℝ)
    (hm : ∀ j < n, 0 ≤ m j) (hcap : ∀ j < n, g j ≤ P)
    (hpre : ∀ j < n, g j ≤ b₁ + ∑ i ∈ range j, m i)
    (hsuf : ∀ j < n, g j ≤ b₂ + ∑ i ∈ Ico (j + 1) n, m i)
    (h₁ : b₁ ≤ P) (h₂ : b₂ ≤ P)
    (hv : (P - b₁) + (P - b₂) ≤ ∑ i ∈ range n, m i) :
    ∑ j ∈ range n, m j * g j ≤
      P * (∑ i ∈ range n, m i) - ((P - b₁) ^ 2 + (P - b₂) ^ 2) / 2 := by
  have h := sum_le_area m g n P b₁ b₂ hm hcap hpre hsuf (by linarith)
  rw [gap_eq _ _ _ (sub_nonneg.2 h₁) (sub_nonneg.2 h₂) hv] at h
  exact h

/-- Trapezoid estimate: under a cap `0 ≤ a` with `2a ≤ u = β₁ + β₂ + A`, the weighted sum is
at most the area `a (u - a)` of the trapezoid of height `a` over a base of length `u`. -/
theorem sum_le_trapezoid (m g : ℕ → ℝ) (n : ℕ) (a b₁ b₂ : ℝ)
    (ha : 0 ≤ a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hm : ∀ j < n, 0 ≤ m j) (hcap : ∀ j < n, g j ≤ a)
    (hpre : ∀ j < n, g j ≤ b₁ + ∑ i ∈ range j, m i)
    (hsuf : ∀ j < n, g j ≤ b₂ + ∑ i ∈ Ico (j + 1) n, m i)
    (h2 : 2 * a ≤ b₁ + b₂ + ∑ i ∈ range n, m i) :
    ∑ j ∈ range n, m j * g j ≤ a * (b₁ + b₂ + ∑ i ∈ range n, m i - a) := by
  have hA : 0 ≤ ∑ i ∈ range n, m i := sum_nonneg (fun j hj => hm j (mem_range.1 hj))
  have h := sum_le_area m g n a b₁ b₂ hm hcap hpre hsuf h2
  have hg : a * (a - b₁ - b₂) ≤ gap (a - b₁) (a - b₂) (∑ i ∈ range n, m i) := by
    by_cases hc : b₁ ≤ a ∧ b₂ ≤ a
    · rw [gap_eq _ _ _ (sub_nonneg.2 hc.1) (sub_nonneg.2 hc.2) (by linarith)]
      nlinarith [sq_nonneg b₁, sq_nonneg b₂]
    · have h0 := gap_nonneg (a - b₁) (a - b₂) (∑ i ∈ range n, m i) hA
      have hneg : a - b₁ - b₂ ≤ 0 := by
        by_contra hcon
        exact hc ⟨by linarith, by linarith⟩
      nlinarith [mul_nonneg ha (neg_nonneg.2 hneg)]
  nlinarith

/-- Each height is at most half of `u = β₁ + β₂ + A`. -/
theorem height_le_half (m g : ℕ → ℝ) (n : ℕ) (b₁ b₂ : ℝ)
    (hm : ∀ j < n, 0 ≤ m j)
    (hpre : ∀ j < n, g j ≤ b₁ + ∑ i ∈ range j, m i)
    (hsuf : ∀ j < n, g j ≤ b₂ + ∑ i ∈ Ico (j + 1) n, m i) :
    ∀ j < n, g j ≤ (b₁ + b₂ + ∑ i ∈ range n, m i) / 2 := by
  intro j hj
  have h1 := hpre j hj
  have h2 := hsuf j hj
  have h3 := mass_split m n j hj
  have h4 := hm j hj
  linarith

/-- Uncapped regime (`v < 0` in the written proof): the full tent, `I ≤ u²/4`. -/
theorem sum_le_tent (m g : ℕ → ℝ) (n : ℕ) (b₁ b₂ : ℝ)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hm : ∀ j < n, 0 ≤ m j)
    (hpre : ∀ j < n, g j ≤ b₁ + ∑ i ∈ range j, m i)
    (hsuf : ∀ j < n, g j ≤ b₂ + ∑ i ∈ Ico (j + 1) n, m i) :
    ∑ j ∈ range n, m j * g j ≤ (b₁ + b₂ + ∑ i ∈ range n, m i) ^ 2 / 4 := by
  have hA : 0 ≤ ∑ i ∈ range n, m i := sum_nonneg (fun j hj => hm j (mem_range.1 hj))
  have h := sum_le_trapezoid m g n ((b₁ + b₂ + ∑ i ∈ range n, m i) / 2) b₁ b₂
    (by linarith) hb₁ hb₂ hm (height_le_half m g n b₁ b₂ hm hpre hsuf) hpre hsuf (by linarith)
  nlinarith

/-! ### The optimization -/

/-- Both regimes of the optimization at once: a trapezoid of height `a ∈ [0, P]` over a base
`u` satisfies `4 (2h - 1) a (u - a) ≤ (u + 2 (h - 1) P)²`.  The regimes are `a = P` (capped,
where the difference is the square `(u - 2hP)²`) and `a = u / 2 ≤ P` (tent). -/
theorem trapezoid_opt (h P u a : ℝ) (hh : 1 ≤ h) (ha : 0 ≤ a) (haP : a ≤ P) :
    4 * (2 * h - 1) * (a * (u - a)) ≤ (u + 2 * (h - 1) * P) ^ 2 := by
  have h1 : 0 ≤ (2 * h - 1) * ((h - 1) * (P - a) * a) :=
    mul_nonneg (by linarith)
      (mul_nonneg (mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 haP)) ha)
  nlinarith [sq_nonneg (u + 2 * (h - 1) * P - 2 * (2 * h - 1) * a)]

/-- Capped regime of the written proof, as an identity:
`Y² - 4 (2h - 1) (P v + P²) = (v - 2 (h - 1) P)²` with `Y = 2 h P + v`. -/
theorem capped_identity (h P v : ℝ) :
    (2 * h * P + v) ^ 2 - 4 * (2 * h - 1) * (P * v + P ^ 2) = (v - 2 * (h - 1) * P) ^ 2 := by
  ring

/-- Tent regime of the written proof: `(2h - 1) u² ≤ (u + 2 (h - 1) P)²` for `0 ≤ u ≤ 2P`. -/
theorem tent_opt (h P u : ℝ) (hh : 1 ≤ h) (hu : 0 ≤ u) (huP : u ≤ 2 * P) :
    (2 * h - 1) * u ^ 2 ≤ (u + 2 * (h - 1) * P) ^ 2 := by
  have h := trapezoid_opt h P u (u / 2) hh (by linarith) (by linarith)
  nlinarith

/-- **B4.**  Ordered dominoes `0, …, n-1` with masses `m j ≥ 0` and heights `g j` obeying the
cap `g j ≤ P`, the prefix constraint `g j ≤ β₁ + bef j` and the suffix constraint
`g j ≤ β₂ + aft j`, where `β₁, β₂ ≥ 0`.  Then for every real `h ≥ 1`

  `4 (2h - 1) ∑ m j * g j ≤ (β₁ + β₂ + 2 (h - 1) P + A)²`.

Neither `0 ≤ P` nor `βᵢ ≤ P` nor `0 ≤ g j` is assumed. -/
theorem domino_optimization (m g : ℕ → ℝ) (n : ℕ) (h P b₁ b₂ : ℝ)
    (hh : 1 ≤ h) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hm : ∀ j < n, 0 ≤ m j) (hcap : ∀ j < n, g j ≤ P)
    (hpre : ∀ j < n, g j ≤ b₁ + ∑ i ∈ range j, m i)
    (hsuf : ∀ j < n, g j ≤ b₂ + ∑ i ∈ Ico (j + 1) n, m i) :
    4 * (2 * h - 1) * ∑ j ∈ range n, m j * g j ≤
      (b₁ + b₂ + 2 * (h - 1) * P + ∑ i ∈ range n, m i) ^ 2 := by
  have hA : 0 ≤ ∑ i ∈ range n, m i := sum_nonneg (fun j hj => hm j (mem_range.1 hj))
  by_cases hP : P < 0
  · have hs : ∑ j ∈ range n, m j * g j ≤ 0 :=
      sum_nonpos (fun j hj => by
        have h1 := hm j (mem_range.1 hj)
        have h2 := hcap j (mem_range.1 hj)
        nlinarith)
    nlinarith [sq_nonneg (b₁ + b₂ + 2 * (h - 1) * P + ∑ i ∈ range n, m i),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * h - 1) (neg_nonneg.2 hs)]
  · have hP0 : 0 ≤ P := not_lt.1 hP
    have ha : 0 ≤ min P ((b₁ + b₂ + ∑ i ∈ range n, m i) / 2) := le_min hP0 (by linarith)
    have haP : min P ((b₁ + b₂ + ∑ i ∈ range n, m i) / 2) ≤ P := min_le_left _ _
    have hau : min P ((b₁ + b₂ + ∑ i ∈ range n, m i) / 2) ≤
        (b₁ + b₂ + ∑ i ∈ range n, m i) / 2 := min_le_right _ _
    have hhalf := height_le_half m g n b₁ b₂ hm hpre hsuf
    have ht := sum_le_trapezoid m g n (min P ((b₁ + b₂ + ∑ i ∈ range n, m i) / 2)) b₁ b₂
      ha hb₁ hb₂ hm (fun j hj => le_min (hcap j hj) (hhalf j hj)) hpre hsuf (by linarith)
    have h1 := mul_le_mul_of_nonneg_left ht (by linarith : (0 : ℝ) ≤ 4 * (2 * h - 1))
    have h2 := trapezoid_opt h P (b₁ + b₂ + ∑ i ∈ range n, m i)
      (min P ((b₁ + b₂ + ∑ i ∈ range n, m i) / 2)) hh ha haP
    have e : b₁ + b₂ + ∑ i ∈ range n, m i + 2 * (h - 1) * P =
        b₁ + b₂ + 2 * (h - 1) * P + ∑ i ∈ range n, m i := by ring
    rw [e] at h2
    exact le_trans h1 h2

/-- **B4** with nonnegative heights in place of `0 ≤ β₁, β₂`: the first domino gives `β₁ ≥ 0`
and the last one gives `β₂ ≥ 0`, exactly as in the written proof. -/
theorem domino_optimization_of_nonneg (m g : ℕ → ℝ) (n : ℕ) (h P b₁ b₂ : ℝ)
    (hh : 1 ≤ h) (hm : ∀ j < n, 0 ≤ m j) (hg : ∀ j < n, 0 ≤ g j)
    (hcap : ∀ j < n, g j ≤ P)
    (hpre : ∀ j < n, g j ≤ b₁ + ∑ i ∈ range j, m i)
    (hsuf : ∀ j < n, g j ≤ b₂ + ∑ i ∈ Ico (j + 1) n, m i) :
    4 * (2 * h - 1) * ∑ j ∈ range n, m j * g j ≤
      (b₁ + b₂ + 2 * (h - 1) * P + ∑ i ∈ range n, m i) ^ 2 := by
  cases n with
  | zero =>
    rw [range_zero, sum_empty, sum_empty, mul_zero]
    exact sq_nonneg _
  | succ k =>
    have hb₁ : 0 ≤ b₁ := by
      have h1 := hpre 0 (Nat.succ_pos k)
      have h2 := hg 0 (Nat.succ_pos k)
      rw [range_zero, sum_empty, add_zero] at h1
      linarith
    have hb₂ : 0 ≤ b₂ := by
      have h1 := hsuf k (Nat.lt_succ_self k)
      have h2 := hg k (Nat.lt_succ_self k)
      rw [Ico_self, sum_empty, add_zero] at h1
      linarith
    exact domino_optimization m g (k + 1) h P b₁ b₂ hh hb₁ hb₂ hm hcap hpre hsuf

/-- **Inequality (6), first half.**  If moreover every domino has `m j * g j = W / 2`, then
`(2h - 1) · 2W · n ≤ Y²`, where `n = |G|` is the number of dominoes. -/
theorem domino_count (m g : ℕ → ℝ) (n : ℕ) (h P b₁ b₂ W : ℝ)
    (hh : 1 ≤ h) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hm : ∀ j < n, 0 ≤ m j) (hcap : ∀ j < n, g j ≤ P)
    (hpre : ∀ j < n, g j ≤ b₁ + ∑ i ∈ range j, m i)
    (hsuf : ∀ j < n, g j ≤ b₂ + ∑ i ∈ Ico (j + 1) n, m i)
    (hW : ∀ j < n, m j * g j = W / 2) :
    (2 * h - 1) * (2 * W * n) ≤ (b₁ + b₂ + 2 * (h - 1) * P + ∑ i ∈ range n, m i) ^ 2 := by
  have h1 := domino_optimization m g n h P b₁ b₂ hh hb₁ hb₂ hm hcap hpre hsuf
  have e : ∑ j ∈ range n, m j * g j = n * (W / 2) := by
    rw [sum_congr rfl (fun j hj => hW j (mem_range.1 hj)), sum_const, card_range, nsmul_eq_mul]
  rw [e] at h1
  linarith

/-- **Inequality (6).**  With `0 ≤ P` and any `V ≥ Y`: `(2h - 1) · 2W · n ≤ V²`. -/
theorem domino_count_le (m g : ℕ → ℝ) (n : ℕ) (h P b₁ b₂ W V : ℝ)
    (hh : 1 ≤ h) (hP : 0 ≤ P) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hm : ∀ j < n, 0 ≤ m j) (hcap : ∀ j < n, g j ≤ P)
    (hpre : ∀ j < n, g j ≤ b₁ + ∑ i ∈ range j, m i)
    (hsuf : ∀ j < n, g j ≤ b₂ + ∑ i ∈ Ico (j + 1) n, m i)
    (hW : ∀ j < n, m j * g j = W / 2)
    (hV : b₁ + b₂ + 2 * (h - 1) * P + ∑ i ∈ range n, m i ≤ V) :
    (2 * h - 1) * (2 * W * n) ≤ V ^ 2 := by
  have hA : 0 ≤ ∑ i ∈ range n, m i := sum_nonneg (fun j hj => hm j (mem_range.1 hj))
  have h1 := domino_count m g n h P b₁ b₂ W hh hb₁ hb₂ hm hcap hpre hsuf hW
  have hY : 0 ≤ b₁ + b₂ + 2 * (h - 1) * P + ∑ i ∈ range n, m i := by
    have h2 : 0 ≤ (h - 1) * P := mul_nonneg (sub_nonneg.2 hh) hP
    linarith
  nlinarith [mul_le_mul hV hV hY (le_trans hY hV)]

/-- **Inequality (6)** for a natural number `h ≥ 1`, the form used in the written proof. -/
theorem domino_count_nat (m g : ℕ → ℝ) (n h : ℕ) (P b₁ b₂ W V : ℝ)
    (hh : 1 ≤ h) (hP : 0 ≤ P) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hm : ∀ j < n, 0 ≤ m j) (hcap : ∀ j < n, g j ≤ P)
    (hpre : ∀ j < n, g j ≤ b₁ + ∑ i ∈ range j, m i)
    (hsuf : ∀ j < n, g j ≤ b₂ + ∑ i ∈ Ico (j + 1) n, m i)
    (hW : ∀ j < n, m j * g j = W / 2)
    (hV : b₁ + b₂ + 2 * ((h : ℝ) - 1) * P + ∑ i ∈ range n, m i ≤ V) :
    (2 * (h : ℝ) - 1) * (2 * W * n) ≤ V ^ 2 :=
  domino_count_le m g n h P b₁ b₂ W V (by exact_mod_cast hh) hP hb₁ hb₂ hm hcap hpre hsuf hW hV

end DominoRate

#print axioms DominoRate.step
#print axioms DominoRate.gap
#print axioms DominoRate.gap_step
#print axioms DominoRate.gap_nonneg
#print axioms DominoRate.gap_eq
#print axioms DominoRate.deficit_ge
#print axioms DominoRate.mass_split
#print axioms DominoRate.sum_le_area
#print axioms DominoRate.sum_le_capped_area
#print axioms DominoRate.sum_le_trapezoid
#print axioms DominoRate.height_le_half
#print axioms DominoRate.sum_le_tent
#print axioms DominoRate.trapezoid_opt
#print axioms DominoRate.capped_identity
#print axioms DominoRate.tent_opt
#print axioms DominoRate.domino_optimization
#print axioms DominoRate.domino_optimization_of_nonneg
#print axioms DominoRate.domino_count
#print axioms DominoRate.domino_count_le
#print axioms DominoRate.domino_count_nat
