import FourBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Rectangle step: AM-GM plus the symmetry `x ↦ x + vec h` bounds the rectangle
sum by the weighted opposite sum, with equality for the Klein Latin hypercube. -/

noncomputable section
namespace FourPerm

variable {d : ℕ} {A : X d → ℝ}

private theorem shift_twice (x v : X d) : x + v + v = x := by
  rw [add_assoc, X_twice, add_zero]

private theorem coord_sum_add (x y : X d) :
    ∑ i, (x + y) i = ∑ i, x i + ∑ i, y i := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]

private theorem rect_rhs :
    ∑ x : X d, A x ^ 2 * opposite A x =
      ∑ h : Dir d, ∑ t : Mask d, ∑ x : X d,
        A x ^ 2 * (A (x + frag h t) * A (x + vec h + frag h t)) := by
  simp only [opposite, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_comm

private theorem rect_term (p : Poly A) (h : Dir d) (t : Mask d) :
    ∑ x : X d, pair A h x * pair A h (x + frag h t) ≤
      ∑ x : X d, A x ^ 2 * (A (x + frag h t) * A (x + vec h + frag h t)) := by
  have hsym : ∑ x : X d, A (x + vec h) ^ 2 * (A (x + frag h t) * A (x + vec h + frag h t)) =
      ∑ x : X d, A x ^ 2 * (A (x + frag h t) * A (x + vec h + frag h t)) := by
    refine Fintype.sum_bijective (fun x : X d => x + vec h)
      (Function.Involutive.bijective fun x => shift_twice x (vec h)) _ _ ?_
    intro x
    show A (x + vec h) ^ 2 * (A (x + frag h t) * A (x + vec h + frag h t)) =
      A (x + vec h) ^ 2 * (A (x + vec h + frag h t) * A (x + vec h + vec h + frag h t))
    rw [shift_twice x (vec h), mul_comm (A (x + frag h t))]
  have hle : ∑ x : X d, (pair A h x * pair A h (x + frag h t) +
        pair A h x * pair A h (x + frag h t)) ≤
      ∑ x : X d, (A x ^ 2 * (A (x + frag h t) * A (x + vec h + frag h t)) +
        A (x + vec h) ^ 2 * (A (x + frag h t) * A (x + vec h + frag h t))) := by
    refine Finset.sum_le_sum ?_
    intro x _
    have e : x + frag h t + vec h = x + vec h + frag h t := add_right_comm _ _ _
    simp only [pair]
    rw [e]
    have hn := mul_nonneg (p.1 (x + frag h t)) (p.1 (x + vec h + frag h t))
    nlinarith [mul_nonneg hn (sq_nonneg (A x - A (x + vec h)))]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
  linarith [hsym]

theorem rect_bound (p : Poly A) : (∑ h : Dir d, ∑ x : X d, ∑ t : Mask d, pair A h x * pair A h (x + frag h t)) ≤ ∑ x : X d, A x ^ 2 * opposite A x := by
  rw [rect_rhs (A := A)]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun t _ => rect_term p h t

private theorem latin_ne_zero {x : X d} (hx : latin x ≠ 0) : ∑ i, x i = 0 := by
  by_contra hc
  exact hx (by simp [latin, hc])

private theorem latin_shift {x v : X d} (hv : ∑ i, v i = 0) :
    latin (x + v) = latin x := by
  unfold latin
  rw [coord_sum_add, hv, add_zero]

private theorem latin_term (h : Dir d) (t : Mask d) (x : X d) :
    pair latin h x * pair latin h (x + frag h t) =
      latin x ^ 2 * (latin (x + frag h t) * latin (x + vec h + frag h t)) := by
  have e : x + frag h t + vec h = x + vec h + frag h t := add_right_comm _ _ _
  simp only [pair]
  rw [e]
  by_cases h1 : latin (x + frag h t) * latin (x + vec h + frag h t) = 0
  · rw [h1, mul_zero, mul_zero]
  · have ha : latin (x + frag h t) ≠ 0 := fun h0 => h1 (by rw [h0, zero_mul])
    have hb : latin (x + vec h + frag h t) ≠ 0 := fun h0 => h1 (by rw [h0, mul_zero])
    have sa := latin_ne_zero ha
    have sb := latin_ne_zero hb
    rw [coord_sum_add] at sa
    rw [coord_sum_add, coord_sum_add, add_right_comm, sa, zero_add] at sb
    rw [latin_shift (x := x) sb]
    ring

theorem rect_eq (d : ℕ) : (∑ h : Dir d, ∑ x : X d, ∑ t : Mask d, pair latin h x * pair latin h (x + frag h t)) = ∑ x : X d, latin x ^ 2 * opposite latin x := by
  rw [rect_rhs (A := (latin : X d → ℝ))]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => latin_term h t x

end FourPerm

#print axioms FourPerm.rect_bound
#print axioms FourPerm.rect_eq
