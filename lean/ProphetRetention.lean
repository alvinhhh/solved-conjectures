import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for a value-dependent arrival order

The first lemma groups a finite experiment by the set of labels of value one.
The policy is allowed to decide whether to take a one using that entire set.
For random policies fix the private coins before applying the lemma.
-/

noncomputable section
namespace ProphetRetention
open Finset
open scoped Classical

/-- On a prefix class of probability w, the event of a later large value has
    probability mass at most u*w/(1-p), where u = n*q. -/
theorem continuation {L p u w z : ℝ} (hL : 0 ≤ L) (hp : p < 1) (hpu : p ≤ u)
    (hw : 0 ≤ w) (hz : (1-p)*z ≤ u*w) (hscale : L*u = 1-u) : L*z ≤ w := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  calc
    (1-p)*(L*z) = L*((1-p)*z) := by ring
    _ ≤ L*(u*w) := mul_le_mul_of_nonneg_left hz hL
    _ = (1-u)*w := by rw [← mul_assoc, hscale]
    _ ≤ (1-p)*w := mul_le_mul_of_nonneg_right (sub_le_sub_left hpu 1) hw

/-- A general payoff bound for every policy that sees the ones first.
    'hit' is the indicator of at least one large value. The premise on each
    class is the conditional union bound, with denominators cleared. -/
theorem prefix_bound {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    (seen : Ω → A) (accept : A → Bool) (w gain hit : Ω → ℝ)
    {L p u : ℝ} (hL : 0 ≤ L) (hp : p < 1) (hpu : p ≤ u) (hscale : L*u = 1-u)
    (hw : ∀ t, 0 ≤ w t) (ht : ∑ t, w t = 1)
    (prefixPay : ∀ t, gain t ≤ if accept (seen t) then 1 else L * hit t)
    (unionBound : ∀ s, (1-p) * (∑ t with seen t = s, w t * hit t) ≤
      u * (∑ t with seen t = s, w t)) :
    ∑ t, w t * gain t ≤ 1 := by
  have hf (s : A) : (∑ t with seen t = s, w t * gain t) ≤ ∑ t with seen t = s, w t := by
    cases he : accept s with
    | true =>
      apply sum_le_sum
      intro t h
      have hpay := prefixPay t
      rw [(mem_filter.mp h).2, he] at hpay
      simpa using mul_le_mul_of_nonneg_left hpay (hw t)
    | false =>
      refine le_trans ?_ (continuation hL hp hpu (sum_nonneg fun t _ => hw t)
        (unionBound s) hscale)
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro t h
      have hpay := prefixPay t
      rw [(mem_filter.mp h).2, he] at hpay
      calc
        w t * gain t ≤ w t * (L * hit t) := mul_le_mul_of_nonneg_left (by simpa using hpay) (hw t)
        _ = L * (w t * hit t) := by ring
  rw [← ht, ← Finset.sum_fiberwise univ seen (fun t => w t * gain t),
    ← Finset.sum_fiberwise univ seen w]
  exact sum_le_sum fun s _ => hf s

/-- Passing the two tail tests suffices for all nondecreasing utilities on
    zero, one and the large value. -/
theorem fixed_tail {a b lo hi z h c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hlo : c*z ≤ lo) (hhi : c*h ≤ hi) :
    c * (a*z + (b-a)*h) ≤ a*lo + (b-a)*hi := by
  calc
    c * (a*z + (b-a)*h) = a*(c*z) + (b-a)*(c*h) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hlo ha)
      (mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hab))

/-- The prophet lower bound from the pairwise union estimate and the miss probability. -/
theorem prophet_lower {L u h miss : ℝ} (hL : 1 ≤ L) (hscale : L*u = 1-u)
    (hit : u*(1-u/2) ≤ h) (hm : miss ≤ u/2) :
    2-3*u ≤ 1+(L-1)*h-miss := by
  have hprod := mul_le_mul_of_nonneg_left hit (sub_nonneg.mpr hL)
  have heq : (L-1)*(u*(1-u/2)) = (1-2*u)*(1-u/2) := by
    rw [← mul_assoc, sub_mul, hscale]
    ring
  rw [heq] at hprod
  nlinarith [sq_nonneg u]

/-- Both inequalities of the three-valued family in one finite model.
    The fixed-order utility has values 0,a,b and target probabilities z,h.
    The upper estimate is for the identity utility and the order based on values. -/
theorem separation {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    (seen : Ω → A) (accept : A → Bool) (w gain hit : Ω → ℝ)
    {L p u : ℝ} (hL : 1 ≤ L) (hp : p < 1) (hpu : p ≤ u) (hscale : L*u = 1-u)
    (hw : ∀ t, 0 ≤ w t) (ht : ∑ t, w t = 1)
    (prefixPay : ∀ t, gain t ≤ if accept (seen t) then 1 else L * hit t)
    (unionBound : ∀ s, (1-p) * (∑ t with seen t = s, w t * hit t) ≤
      u * (∑ t with seen t = s, w t))
    {a b lo hi h miss c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hlo : c*(1-miss) ≤ lo) (hhi : c*h ≤ hi)
    (hh : u*(1-u/2) ≤ h) (hm : miss ≤ u/2)
    (hu : 0 ≤ 2-3*u) :
    c*(a*(1-miss) + (b-a)*h) ≤ a*lo + (b-a)*hi ∧
    (2-3*u)*(∑ t, w t * gain t) ≤ 1+(L-1)*h-miss := by
  refine ⟨fixed_tail ha hab hlo hhi, ?_⟩
  have h' := prefix_bound seen accept w gain hit (by linarith : 0 ≤ L) hp hpu
    hscale hw ht prefixPay unionBound
  calc
    _ ≤ (2-3*u)*1 := mul_le_mul_of_nonneg_left h' hu
    _ ≤ _ := by rw [mul_one]; exact prophet_lower hL hscale hh hm

/-- Strict slack for the mixture of a median and a lower quartile test.
    z is the prophet tail, y the tail attained by the mixture, and m the
    least positive pass probability. Each alternative is one threshold range. -/
theorem strict_tail {m y z : ℝ} (hm : 0 < m) (hm' : m ≤ 1/2)
    (hz : 0 ≤ z) (hz' : z ≤ 1)
    (bounds : (1-m/4)/2 + (m/4)*(3/4) ≤ y ∨
      (z ≤ 3/4 ∧ (1-m/4)/2 ≤ y) ∨ (1-m/4)*z ≤ 2*(1-m)*y) :
    1/2 < (1/2 + m/16) ∧ (1/2 + m/16)*z ≤ y := by
  refine ⟨by linarith, ?_⟩
  rcases bounds with h | ⟨h1,h2⟩ | h
  · nlinarith [mul_le_mul_of_nonneg_left hz' (show 0 ≤ 1/2 + m/16 by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1/2 + m/16 by linarith)]
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(1-m) by linarith)
    calc
      _ = (2*(1-m)*(1/2 + m/16))*z := by ring
      _ ≤ (1-m/4)*z := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg m]) hz
      _ ≤ _ := h

end ProphetRetention

#print axioms ProphetRetention.continuation
#print axioms ProphetRetention.prefix_bound
#print axioms ProphetRetention.fixed_tail
#print axioms ProphetRetention.prophet_lower
#print axioms ProphetRetention.separation
#print axioms ProphetRetention.strict_tail
