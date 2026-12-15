import SingletonModel

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

variable {ι : Type*} [DecidableEq ι]

def Pins (x : ι → ℝ) (a : ι) : Prop :=
  ∀ z : ι → ℝ, (∀ S : Finset ι, wt x S = 0 → wt z S = 0) →
    ∀ i, z i = -(z a) * x i

def weights (x : ι → ℝ) (i : ι) := |x i|
def signed (x w : ι → ℝ) (i : ι) := if x i < 0 then -w i else w i

variable [Fintype ι]

def flipSet (x : ι → ℝ) (S : Finset ι) :=
  univ.filter fun i => if i ∈ S then 0 ≤ x i else x i < 0

def threshold (x : ι → ℝ) := wt (weights x) (flipSet x ∅)
def rank (x : ι → ℝ) := capped (weights x) (threshold x)

theorem flip_diff (x w : ι → ℝ) (S : Finset ι) :
    wt w (flipSet x S) - wt w (flipSet x ∅) = wt (signed x w) S := by
  have he : wt (signed x w) S = ∑ i : ι, if i ∈ S then signed x w i else 0 := by
    rw [← sum_filter]
    simp [wt]
  rw [he]
  unfold flipSet wt
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rcases lt_or_ge (x i) 0 with h | h
    · simp [signed, hi, h, not_le.mpr h]
    · simp [signed, hi, h, not_lt.mpr h]
  · simp [hi]

theorem flip_tight {x : ι → ℝ} {S : Finset ι} (h : wt x S = 0) :
    wt (weights x) (flipSet x S) = threshold x := by
  have he : signed x (weights x) = x := by
    funext i
    rcases lt_or_ge (x i) 0 with hi | hi
    · simp [signed, weights, hi, abs_of_neg hi]
    · simp [signed, weights, not_lt.mpr hi, abs_of_nonneg hi]
  apply sub_eq_zero.mp
  rw [threshold, flip_diff, he, h]

theorem threshold_nonneg (x : ι → ℝ) : 0 ≤ threshold x :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem rank_poly (x : ι → ℝ) : Poly (rank x) :=
  capped_poly (fun _ => abs_nonneg _) (threshold_nonneg x)

theorem summand_zero {x : ι → ℝ} {g h : Finset ι → ℝ}
    (hg : Poly g) (hh : Poly h) (he : ∀ S, rank x S = g S + h S)
    (S : Finset ι) (hs : wt x S = 0) :
    wt (signed x (fun i => h {i})) S = 0 := by
  have ht (T : Finset ι) (heq : wt (weights x) T = threshold x) :
      wt (fun i => h {i}) T = h univ :=
    (additive hg hh he heq.le).symm.trans
      (saturated (fun _ => abs_nonneg _) hg hh he heq.ge)
  rw [← flip_diff, ht _ (flip_tight hs), ht _ rfl, sub_self]

#print axioms Pins
#print axioms weights
#print axioms signed
#print axioms flipSet
#print axioms threshold
#print axioms rank
#print axioms flip_diff
#print axioms flip_tight
#print axioms threshold_nonneg
#print axioms rank_poly
#print axioms summand_zero
end SingletonRatio
