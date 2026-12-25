import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace StableModes

open Set Filter Real
open scoped Topology

/-- The function never takes the strict signs minus, plus, minus, in that order. -/
def NoMinusPlusMinus (u : ℝ → ℝ) : Prop :=
  ∀ ⦃x y z⦄, x < y → y < z → u x < 0 → 0 < u y → 0 ≤ u z

def diff (c h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := exp (c*h) * f (x+h) - f x

/-- The two half-line profiles can differ. The value at zero belongs to the right. -/
structure Seed (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  left : MonotoneOn f (Iio 0)
  right : AntitoneOn f (Ici 0)
  cross : ∀ y z h, 0 ≤ y → y ≤ z → 0 ≤ h → f (y+h) * f z ≤ f y * f (z+h)

theorem seed_sign {f : ℝ → ℝ} (hf : Seed f) {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) :
    NoMinusPlusMinus (diff c h f) := by
  intro x y z xy yz neg pos
  have hn := sub_neg.mp neg
  have hp := sub_pos.mp pos
  have ep := exp_pos (c*h)
  have hx : 0 ≤ x+h := by
    by_contra! bad
    have inc := hf.left (show x ∈ Iio 0 from lt_trans (lt_add_of_pos_right x hh) bad)
      bad (lt_add_of_pos_right x hh).le
    exact hn.not_ge (inc.trans (le_mul_of_one_le_left (hf.nonneg _)
      (Real.one_le_exp_iff.mpr (mul_nonneg hc hh.le))))
  have hy : 0 ≤ y := by
    by_contra! bad
    have inc := hf.left (show x ∈ Iio 0 from xy.trans bad) bad xy.le
    have dec := hf.right hx (show y+h ∈ Ici 0 from hx.trans (add_le_add_left xy.le h))
      (add_le_add_left xy.le h)
    exact hp.not_ge ((mul_le_mul_of_nonneg_left dec ep.le).trans (hn.le.trans inc))
  apply sub_nonneg.mpr
  by_contra! bad
  have zp := (mul_nonneg ep.le (hf.nonneg _)).trans_lt bad
  have a := mul_lt_mul_of_pos_right hp zp
  have b := mul_le_mul_of_nonneg_left (hf.cross y z h hy yz.le hh.le) ep.le
  have d := mul_le_mul_of_nonneg_left bad.le (hf.nonneg y)
  linarith

open scoped BigOperators

/-- Finite nonnegative sums of decreasing exponentials, including an empty sum. -/
def mix {ι : Type*} [Fintype ι] (w p : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, w i * exp (-(p i)*x)

theorem mix_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (p : ι → ℝ) (x : ℝ) : 0 ≤ mix w p x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (exp_pos _).le

theorem mix_down {ι : Type*} [Fintype ι] {w p : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) : Antitone (mix w p) := by
  intro x y xy
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left xy (neg_nonpos.mpr (hp i)))) (hw i)

/-- Log-convexity of an exponential mixture by symmetrizing two finite sums. -/
theorem mix_cross {ι : Type*} [Fintype ι] {w : ι → ℝ} (p : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {y z h : ℝ} (yz : y ≤ z) (hh : 0 ≤ h) :
    mix w p (y+h) * mix w p z ≤ mix w p y * mix w p (z+h) := by
  let u (i : ι) (x : ℝ) := w i * exp (-(p i)*x)
  have fac (i : ι) (x d : ℝ) : u i (x+d) = u i x * exp (-(p i)*d) := by
    simp only [u, mul_add, exp_add, mul_assoc]
  have pair (i j : ι) :
      u i (y+h) * u j z + u j (y+h) * u i z ≤
      u i y * u j (z+h) + u j y * u i (z+h) := by
    have good (i j : ι) (le : p i ≤ p j) :
        u i (y+h) * u j z + u j (y+h) * u i z ≤
        u i y * u j (z+h) + u j y * u i (z+h) := by
      have a : u i y * u j z ≤ u j y * u i z := by
        have m := exp_le_exp.mpr (show -p i*y + -p j*z ≤ -p j*y + -p i*z by
          nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr yz)])
        rw [exp_add, exp_add] at m
        unfold u
        linarith [mul_le_mul_of_nonneg_left m (mul_nonneg (hw i) (hw j))]
      have e := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) hh)
      rw [fac i y h, fac j y h, fac j z h, fac i z h]
      linarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr e)]
    rcases le_total (p i) (p j) with le|le
    · exact good i j le
    · linarith [good j i le]
  have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => pair i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at q
  change (∑ i, u i (y+h)) * (∑ i, u i z) ≤ (∑ i, u i y) * (∑ i, u i (z+h))
  linarith

theorem mix_seed {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u p : ι → ℝ} {w q : κ → ℝ} (hu : ∀ i, 0 ≤ u i) (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i) :
    Seed (fun x => if x < 0 then mix u p (-x) else mix w q x) := by
  constructor
  · intro x
    split_ifs
    · exact mix_nonneg hu _ _
    · exact mix_nonneg hw _ _
  · intro x hx y hy xy
    simp only [ite_eq_left (show x < 0 from hx), ite_eq_left (show y < 0 from hy)]
    exact mix_down hu hp (neg_le_neg xy)
  · intro x hx y hy xy
    simp only [ite_eq_right (not_lt.mpr (show 0 ≤ x from hx)),
      ite_eq_right (not_lt.mpr (show 0 ≤ y from hy))]
    exact mix_down hw hq xy
  · intro y z h hy yz hh
    simp only [ite_eq_right hy.not_gt, ite_eq_right (hy.trans yz).not_gt,
      ite_eq_right (add_nonneg hy hh).not_gt, ite_eq_right (add_nonneg (hy.trans yz) hh).not_gt]
    exact mix_cross q hw yz hh


end StableModes

#print axioms StableModes.NoMinusPlusMinus
#print axioms StableModes.diff
#print axioms StableModes.Seed
#print axioms StableModes.seed_sign
#print axioms StableModes.mix
#print axioms StableModes.mix_nonneg
#print axioms StableModes.mix_down
#print axioms StableModes.mix_cross
#print axioms StableModes.mix_seed
