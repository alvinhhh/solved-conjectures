import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Set Filter Real
open scoped Topology

/-- Increasing coordinate for a nonzero power. For negative exponents reflect the output. -/
def axis (r x : ℝ) : ℝ := if 0 < r then exp (r*x) else -exp (r*x)

/-- Secant slope of a distribution function H on the horizontal scale V. -/
def chord (V H : ℝ → ℝ) (a b : ℝ) : ℝ := (H b - H a) / (V b - V a)

/-- Convex up to a mode and concave thereafter, including a mode at a range boundary. -/
def Modal (V H : ℝ → ℝ) : Prop :=
  (∀ a b c, a < b → b < c → chord V H a b ≤ chord V H b c) ∨
  (∀ a b c, a < b → b < c → chord V H b c ≤ chord V H a b) ∨
  ∃ m : ℝ,
    (∀ a b c, a < b → b < c → c ≤ m → chord V H a b ≤ chord V H b c) ∧
    (∀ a b c, a < b → b < c → m ≤ a → chord V H b c ≤ chord V H a b)

/-- A distribution with log coordinate CDF H, tested at a set of powers. -/
def Powers (H : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ∀ r ∈ E, r ≠ 0 → Modal (axis r) H

def window (H : ℝ → ℝ) (h x : ℝ) : ℝ := H (x+h) - H x

/-- Log-concavity on the positive set with an interval as positive set. -/
def LC (f : ℝ → ℝ) : Prop :=
  ∀ x y z, x < y → y < z → 0 < f x → 0 < f z →
    0 < f y ∧ (y-x)*(log (f z) - log (f y)) ≤ (z-y)*(log (f y) - log (f x))

def LogWindows (H : ℝ → ℝ) : Prop := ∀ h : ℝ, 0 < h → LC (window H h)

def NoDip (f : ℝ → ℝ) : Prop :=
  ∀ x y z, x < y → y < z → f x ≤ f y ∨ f z ≤ f y

theorem strict_axis {r : ℝ} (hr : r ≠ 0) : StrictMono (axis r) := by
  intro x y hxy
  rcases hr.lt_or_gt with hn | hp
  · simp only [axis, ite_eq_right hn.not_gt, neg_lt_neg_iff, exp_lt_exp]
    exact mul_lt_mul_of_neg_left hxy hn
  · simp only [axis, ite_eq_left hp, exp_lt_exp]
    exact mul_lt_mul_of_pos_left hxy hp

theorem continuous_axis (r : ℝ) : Continuous (axis r) := by
  unfold axis
  split_ifs <;> fun_prop

theorem scale (r x h : ℝ) : axis r (x+h) = exp (r*h) * axis r x := by
  unfold axis
  rw [mul_add, exp_add]
  split_ifs <;> ring

theorem split_chord {V H : ℝ → ℝ} (hv : StrictMono V)
    {a b c : ℝ} (ab : a < b) (bc : b < c) :
    (chord V H a b ≤ chord V H a c ↔ chord V H a b ≤ chord V H b c) ∧
    (chord V H a c ≤ chord V H b c ↔ chord V H a b ≤ chord V H b c) ∧
    (chord V H a c ≤ chord V H a b ↔ chord V H b c ≤ chord V H a b) ∧
    (chord V H b c ≤ chord V H a c ↔ chord V H b c ≤ chord V H a b) := by
  have ha := sub_pos.mpr (hv ab)
  have hb := sub_pos.mpr (hv bc)
  have hc := sub_pos.mpr (hv (ab.trans bc))
  simp only [chord, div_le_div_iff₀ ha hb, div_le_div_iff₀ hb ha,
    div_le_div_iff₀ ha hc, div_le_div_iff₀ hc hb, div_le_div_iff₀ hc ha,
    div_le_div_iff₀ hb hc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linear_combination h

theorem tilt_chord {r h : ℝ} (hr : r ≠ 0) (hh : 0 < h) (H : ℝ → ℝ) (x y : ℝ) :
    chord (axis r) H x (x+h) ≤ chord (axis r) H y (y+h) ↔
    window H h x * exp (r*y) ≤ window H h y * exp (r*x) := by
  have d : 0 < axis r h - axis r 0 := sub_pos.mpr (strict_axis hr hh)
  have eq (a : ℝ) : axis r (a+h) - axis r a = exp (r*a) * (axis r h - axis r 0) := by
    rw [add_comm a, scale r h a, mul_sub, ← scale r 0 a, zero_add]
  unfold chord window
  rw [eq x, eq y, div_le_div_iff₀ (mul_pos (exp_pos _) d) (mul_pos (exp_pos _) d),
    ← mul_assoc, ← mul_assoc, mul_le_mul_iff_left₀ d]


end PowerLaw

#print axioms PowerLaw.axis
#print axioms PowerLaw.chord
#print axioms PowerLaw.Modal
#print axioms PowerLaw.Powers
#print axioms PowerLaw.window
#print axioms PowerLaw.LC
#print axioms PowerLaw.LogWindows
#print axioms PowerLaw.NoDip
#print axioms PowerLaw.strict_axis
#print axioms PowerLaw.continuous_axis
#print axioms PowerLaw.scale
#print axioms PowerLaw.split_chord
#print axioms PowerLaw.tilt_chord
