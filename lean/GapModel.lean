import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IntervalGap
open Set intervalIntegral

/-- Squared error on one interval with a fixed reconstruction value. -/
def block (a b z : ℝ) := (b-a)^3/12 + (b-a)*(z-(a+b)/2)^2

def pair (A z u : ℝ) := ∫ x in (0:ℝ)..A, min ((x-z)^2) ((x-u)^2)
def triple (A z u v : ℝ) :=
  ∫ x in (0:ℝ)..A, min ((x-z)^2) (min ((x-u)^2) ((x-v)^2))

/-- The intervals are [b-L,b] and [c,c+R], with constant densities α and β. -/
def lossTwo (L R b c α β z u : ℝ) :=
  α * pair L (b-z) (b-u) + β * pair R (z-c) (u-c)

def lossThree (L R b c α β z u v : ℝ) :=
  α * triple L (b-z) (b-u) (b-v) + β * triple R (z-c) (u-c) (v-c)

def GapTwo (L R b c α β : ℝ) : Prop :=
  ∃ z u, z ∈ Ioo b c ∧ u ≠ z ∧ ∀ z' u',
    lossTwo L R b c α β z u ≤ lossTwo L R b c α β z' u'

def GapThree (L R b c α β : ℝ) : Prop :=
  ∃ z u v, z ∈ Ioo b c ∧ u ∈ Icc (b-L) b ∧ v ∈ Icc c (c+R) ∧
    ∀ z' u' v', lossThree L R b c α β z u v ≤ lossThree L R b c α β z' u' v'

theorem block_eq (a b z : ℝ) : (∫ x in a..b, (x-z)^2) = block a b z := by
  rw [integral_comp_sub_right (fun x : ℝ => x^2) z, integral_pow]
  unfold block
  norm_num
  ring

theorem block_min {a b : ℝ} (h : a ≤ b) (z : ℝ) :
    (b-a)^3/12 ≤ block a b z := by
  unfold block
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

theorem block_pos {a b : ℝ} (h : a ≤ b) (z : ℝ) :
    0 ≤ block a b z :=
  le_trans (by have := sub_nonneg.mpr h; positivity) (block_min h z)

theorem block_unique {a b z : ℝ} (h : a < b)
    (he : block a b z ≤ block a b ((a+b)/2)) : z = (a+b)/2 := by
  by_contra hn
  have hp := mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  unfold block at he
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
  linarith

theorem fixed_assignment {A s z u : ℝ} {f : ℝ → ℝ} (hc : Continuous f)
    (hs : 0 ≤ s) (hA : s ≤ A)
    (hz : ∀ x ∈ Icc 0 s, f x ≤ (x-z)^2)
    (hu : ∀ x ∈ Icc s A, f x ≤ (x-u)^2) :
    (∫ x in (0:ℝ)..A, f x) ≤ block 0 s z + block s A u := by
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s A), ← block_eq, ← block_eq]
  apply add_le_add
  · exact integral_mono_on hs (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x => (x-z)^2)).intervalIntegrable _ _) hz
  · exact integral_mono_on hA (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x => (x-u)^2)).intervalIntegrable _ _) hu

theorem pair_le {A s : ℝ} (hs : 0 ≤ s) (hA : s ≤ A) (z u : ℝ) :
    pair A z u ≤ block 0 s z + block s A u :=
  fixed_assignment (by fun_prop) hs hA (fun _ _ => min_le_left _ _) (fun _ _ => min_le_right _ _)

theorem triple_le {A s : ℝ} (hs : 0 ≤ s) (hA : s ≤ A) (z u v : ℝ) :
    triple A z u v ≤ block 0 s z + block s A u :=
  fixed_assignment (by fun_prop) hs hA (fun _ _ => min_le_left _ _)
    (fun _ _ => le_trans (min_le_right _ _) (min_le_left _ _))

theorem triple_swap (A z u v : ℝ) : triple A z u v = triple A z v u := by
  unfold triple
  apply integral_congr
  intro x _
  simp only [min_comm ((x-u)^2) ((x-v)^2)]

#print axioms block
#print axioms lossTwo
#print axioms lossThree
#print axioms pair
#print axioms triple
#print axioms GapTwo
#print axioms GapThree
#print axioms block_eq
#print axioms block_min
#print axioms block_pos
#print axioms block_unique
#print axioms fixed_assignment
#print axioms pair_le
#print axioms triple_le
#print axioms triple_swap
end IntervalGap
