import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace IntegerMask
open Finset

structure Prior where
  S : Finset ℤ
  nonempty : S.Nonempty
  p : ℤ → ℝ
  pos : ∀ x ∈ S, 0 ≤ p x
  norm : ∑ x ∈ S, p x = 1

def charge (q : ℤ → ℝ) (i : ℤ) := |(i:ℝ)| * q i

def cost (q : ℤ → ℝ) := ∑' i, charge q i

structure Feasible (q : ℤ → ℝ) (c : ℝ) : Prop where
  pos : ∀ i, 0 ≤ q i
  sm : Summable q
  norm : ∑' i, q i = 1
  finite : Summable (charge q)
  bound : cost q ≤ c

def best (P : Prior) (q : ℤ → ℝ) (y : ℤ) :=
  P.S.sup' P.nonempty (fun x => P.p x * q (y-x))

def value (P : Prior) (q : ℤ → ℝ) := ∑' y, best P q y

variable {q v w : ℤ → ℝ} {P : Prior}

theorem le_best (P : Prior) (q : ℤ → ℝ) {x : ℤ} (h : x ∈ P.S) (y : ℤ) :
    P.p x * q (y-x) ≤ best P q y := le_sup' (fun z => P.p z * q (y-z)) h

private def total (P : Prior) (q : ℤ → ℝ) (y : ℤ) :=
  ∑ x ∈ P.S, P.p x * q (y-x)

private theorem total_sum (P : Prior) (h : Summable q) :
    HasSum (total P q) (∑' i, q i) := by
  have hsum (x : ℤ) (_ : x ∈ P.S) :
      HasSum (fun y => P.p x * q (y-x)) (P.p x * ∑' i, q i) := by
    have hg := h.comp_injective (Equiv.subRight x).injective
    have ht := hg.hasSum
    rw [show ∑' i, (q ∘ Equiv.subRight x) i = ∑' i, q i from
      (Equiv.subRight x).tsum_eq q] at ht
    exact ht.mul_left _
  have ht := hasSum_sum hsum
  rw [← sum_mul, P.norm, one_mul] at ht
  exact ht

theorem best_summable (P : Prior) (hq : ∀ i, 0 ≤ q i) (h : Summable q) :
    Summable (best P q) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (total_sum P h).summable
  · intro y
    obtain ⟨x,hx⟩ := P.nonempty
    exact (mul_nonneg (P.pos x hx) (hq _)).trans (le_best P q hx y)
  · intro y
    exact sup'_le _ _ fun i hi =>
      single_le_sum (f := fun x => P.p x * q (y-x))
        (fun x hx => mul_nonneg (P.pos x hx) (hq _)) hi

theorem value_mono (P : Prior) (hq : ∀ i, 0 ≤ q i) (h : Summable q)
    (hv : Summable v) (le : ∀ i, q i ≤ v i) : value P q ≤ value P v := by
  refine (best_summable P hq h).tsum_le_tsum ?_
    (best_summable P (fun i => (hq i).trans (le i)) hv)
  intro y
  exact sup'_le _ _ fun x hx =>
    (mul_le_mul_of_nonneg_left (le _) (P.pos x hx)).trans (le_best P v hx y)

/-- Majorize a candidate by a scaled combination and an arbitrary nonnegative
error. Each unit of error mass costs at most one unit of success. -/
theorem value_estimate (P : Prior) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : ∀ i, 0 ≤ q i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (sq : Summable q) (sv : Summable v) (sw : Summable w)
    {e : ℤ → ℝ} (he : ∀ i, 0 ≤ e i) (se : Summable e)
    (le : ∀ i, w i ≤ a*q i + b*v i + e i) :
    value P w ≤ a*value P q + b*value P v + ∑' i, e i := by
  have upper := (((best_summable P hq sq).hasSum.mul_left a).add
    ((best_summable P hv sv).hasSum.mul_left b)).add (total_sum P se)
  refine hasSum_le ?_ (best_summable P hw sw).hasSum upper
  intro y
  refine sup'_le _ _ fun x hx => ?_
  calc
    _ ≤ P.p x * (a*q (y-x) + b*v (y-x) + e (y-x)) :=
      mul_le_mul_of_nonneg_left (le _) (P.pos x hx)
    _ = a*(P.p x*q (y-x)) + b*(P.p x*v (y-x)) + P.p x*e (y-x) := by ring
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_best P q hx y) ha)
      (mul_le_mul_of_nonneg_left (le_best P v hx y) hb))
        (single_le_sum (f := fun j => P.p j*e (y-j))
          (fun j hj => mul_nonneg (P.pos j hj) (he _)) hx)

end IntegerMask

#print axioms IntegerMask.Prior
#print axioms IntegerMask.charge
#print axioms IntegerMask.cost
#print axioms IntegerMask.Feasible
#print axioms IntegerMask.best
#print axioms IntegerMask.value
#print axioms IntegerMask.le_best
#print axioms IntegerMask.best_summable
#print axioms IntegerMask.value_mono
#print axioms IntegerMask.value_estimate
