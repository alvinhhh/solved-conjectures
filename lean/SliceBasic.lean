import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Normalized periodic functions and the Fourier coefficient factor. -/
namespace TernarySlice

noncomputable def E (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x)
noncomputable def center (x : ℝ) : ℤ := ⌊x / 3 + 1 / 2⌋
noncomputable def u (x : ℝ) : ℝ := min 1 |x - 3 * (center x : ℝ)|
noncomputable def w (x : ℝ) : ℝ := u (3*x) / 3
noncomputable def K (T M : ℝ) : ℝ := 3 / 2 * T * (1 - T / M)
noncomputable def spread (x y z : ℝ) : ℝ := max (max x y) z - min (min x y) z

variable {x y z T M : ℝ}

theorem E_nonneg (x : ℝ) : 0 ≤ E x :=
  mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

theorem E_le (x : ℝ) : E x ≤ 1/4 := by
  unfold E
  linarith [sq_nonneg (Int.fract x - 1/2)]

theorem E_period (x : ℝ) (m : ℤ) : E (x + m) = E x := by
  simp [E]

theorem E_unit (hx : 0 ≤ x) (hx' : x ≤ 1) : E x = x * (1-x) := by
  rcases hx'.eq_or_lt with h | h
  · subst x
    simp [E]
  · unfold E
    rw [Int.fract_eq_self.mpr ⟨hx,h⟩]

theorem E_neg (x : ℝ) : E (-x) = E x := by
  by_cases h : Int.fract x = 0
  · have he : x = (⌊x⌋ : ℝ) := sub_eq_zero.mp h
    have hp : E (-x) = E 0 := by
      convert E_period 0 (-⌊x⌋) using 2
      push_cast
      linarith
    rw [hp]; simp [E, h]
  · unfold E
    rw [Int.fract_neg h]
    ring

theorem E_lower (x : ℝ) : x - x^2 + 2 * max 0 (-x) ≤ E x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left (by linarith : -x ≤ 0)]
    rcases le_total x 1 with t | t
    · rw [E_unit h t]; linarith
    · nlinarith [E_nonneg x]
  · rw [max_eq_right (by linarith : 0 ≤ -x), ← E_neg]
    rcases le_total (-x) 1 with t | t
    · rw [E_unit (by linarith) t]; linarith
    · nlinarith [E_nonneg (-x)]

theorem E_add (x y : ℝ) : E (x + y) ≤ E x + E y := by
  have hx := Int.fract_nonneg x
  have hy := Int.fract_nonneg y
  have lx := Int.fract_lt_one x
  have ly := Int.fract_lt_one y
  have h : E (x+y) = E (Int.fract x + Int.fract y) := by
    convert E_period (Int.fract x + Int.fract y) (⌊x⌋ + ⌊y⌋) using 2
    unfold Int.fract
    push_cast
    ring
  rw [h]
  rcases le_total (Int.fract x + Int.fract y) 1 with h₁ | h₁
  · rw [E_unit (by linarith) h₁]
    unfold E
    linarith [mul_nonneg hx hy]
  · rw [show E (Int.fract x + Int.fract y) = E (Int.fract x + Int.fract y - 1) by
          simpa using E_period (Int.fract x + Int.fract y - 1) 1,
        E_unit (by linarith) (by linarith)]
    unfold E
    linarith [mul_nonneg (sub_nonneg.mpr lx.le) (sub_nonneg.mpr ly.le)]

theorem centered (x : ℝ) : |x - 3 * (center x : ℝ)| ≤ 3/2 := by
  unfold center
  exact abs_le.mpr (by constructor <;> linarith [Int.floor_le (x/3 + 1/2),
    Int.lt_floor_add_one (x/3 + 1/2)])

theorem center_min (x : ℝ) (m : ℤ) :
    |x - 3 * (center x : ℝ)| ≤ |x - 3 * (m : ℝ)| := by
  rcases lt_trichotomy (center x) m with h | h | h
  · have h' : ((center x : ℝ) + 1) ≤ m := by exact_mod_cast Int.add_one_le_of_lt h
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp (centered x)).2, neg_le_abs (x-3*(m:ℝ))]
  · rw [h]
  · have h' : (m : ℝ) + 1 ≤ center x := by exact_mod_cast Int.add_one_le_of_lt h
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp (centered x)).1, le_abs_self (x-3*(m:ℝ))]

theorem u_nonneg (x : ℝ) : 0 ≤ u x := le_min (by norm_num) (abs_nonneg _)
theorem u_le (x : ℝ) : u x ≤ 1 := min_le_left _ _
theorem u_dist (x : ℝ) (m : ℤ) : u x ≤ |x - 3 * (m : ℝ)| :=
  (min_le_right _ _).trans (center_min x m)

theorem u_add (x y : ℝ) : u (x+y) ≤ u x + u y := by
  by_cases hx : 1 ≤ |x - 3 * (center x : ℝ)|
  · have H : u x = 1 := min_eq_left hx
    linarith [u_nonneg y, u_le (x+y)]
  by_cases hy : 1 ≤ |y - 3 * (center y : ℝ)|
  · have H : u y = 1 := min_eq_left hy
    linarith [u_nonneg x, u_le (x+y)]
  apply (u_dist (x+y) (center x + center y)).trans
  unfold u
  rw [min_eq_right (le_of_not_ge hx), min_eq_right (le_of_not_ge hy), Int.cast_add,
    show x+y-3*((center x : ℝ)+center y) = (x-3*(center x : ℝ))+(y-3*(center y : ℝ)) by ring]
  exact abs_add_le _ _

theorem w_le (x : ℝ) : w x ≤ 1/3 := by unfold w; linarith [u_le (3*x)]

theorem w_dist (x : ℝ) (m : ℤ) : w x ≤ |x - (m : ℝ)| := by
  have h := u_dist (3*x) m
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)] at h
  unfold w
  linarith

theorem K_lower {a : ℝ} (hM : 9 ≤ M) (ht : a ≤ T) (ht' : 2*T ≤ M) :
    3/2 * a * (1 - a/9) ≤ K T M := by
  have h : 0 < M := by linarith
  unfold K
  field_simp
  linarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ M-T-a by linarith),
    mul_nonneg (sq_nonneg a) (show 0 ≤ M-9 by linarith)]

theorem K_half (hM : 9 ≤ M) (ht : 0 ≤ T) (ht' : 2*T ≤ M) :
    3/4 * T ≤ K T M := by
  have h : 0 < M := by linarith
  unfold K
  field_simp
  linarith [mul_nonneg ht (show 0 ≤ M-2*T by linarith)]

end TernarySlice
