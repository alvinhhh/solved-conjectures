import SSIDefs
import Mathlib.Algebra.BigOperators.Pi

noncomputable section
namespace SSI
open Finset

variable {α : Type} [DecidableEq α] {K : Type} [CommRing K]

theorem mass_insert (x : α → K) {U : Finset α} {i : α} (hi : i ∉ U) (S : Finset α) :
    mass (insert i U) x S = (if i ∈ S then x i else 1 - x i) * mass U x S := by
  unfold mass
  rw [prod_insert hi]

theorem mass_ignore (x : α → K) {U : Finset α} {i : α} (hi : i ∉ U) (S : Finset α) :
    mass U x (insert i S) = mass U x S := by
  unfold mass
  refine prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := by rintro rfl; exact hi hj
  simp only [mem_insert, hji, false_or]

theorem mass_pair (x : α → K) {U : Finset α} {i : α} (hi : i ∉ U)
    (f : Finset α → K) :
    (∑ S ∈ (insert i U).powerset, mass (insert i U) x S * f S) =
      ∑ S ∈ U.powerset, mass U x S * ((1-x i) * f S + x i * f (insert i S)) := by
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hiS : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  rw [mass_insert x hi, mass_insert x hi, ite_eq_right hiS, ite_eq_left (mem_insert_self i S),
    mass_ignore x hi]
  ring

theorem mass_sum (U : Finset α) (x : α → K) :
    (∑ S ∈ U.powerset, mass U x S) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [mass]
  | @insert i U hi ih =>
    have h := mass_pair x hi (fun _ => 1)
    simp only [mul_one, sub_add_cancel] at h
    exact h.trans ih

theorem mass_nonneg (x : α → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (U S : Finset α) : 0 ≤ mass U x S := by
  unfold mass
  refine prod_nonneg fun i _ => ?_
  split
  · exact (hx i).1
  · exact sub_nonneg.mpr (hx i).2

variable [Fintype α]

theorem avg_one (x : α → ℝ) : avg x (fun _ => 1) = 1 := by
  simpa only [avg, mul_one] using mass_sum univ x

theorem avg_mono (x : α → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {f g : Game α} (h : ∀ S, f S ≤ g S) : avg x f ≤ avg x g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (mass_nonneg x hx univ S)

theorem avg_pair (x : α → ℝ) (f : Game α) (i : α) :
    avg x f = ∑ S ∈ (univ.erase i).powerset, mass (univ.erase i) x S *
      ((1-x i) * f S + x i * f (insert i S)) := by
  have h := mass_pair x (notMem_erase i univ) f
  rw [insert_erase (mem_univ i)] at h
  exact h

theorem avg_diff (x : α → ℝ) (f : Game α) (i : α) :
    avg x (diff i f) = ∑ S ∈ (univ.erase i).powerset, mass (univ.erase i) x S *
      (f (insert i S) - f S) := by
  rw [avg_pair x _ i]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
  simp only [diff, erase_eq_of_notMem hi, erase_insert hi, insert_idem]
  ring

theorem score_one (x : α → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1)
    (i : α) (f : Game α) :
    avg x (diff i f) = avg x (fun S => Z x i S * f S) := by
  rw [avg_diff, avg_pair x _ i]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
  have h0 := (hx i).1.ne'
  have h1 := (sub_pos.mpr (hx i).2).ne'
  simp only [Z, ite_eq_right hi, ite_eq_left (mem_insert_self i S)]
  rw [← mul_assoc (1 - x i), mul_neg, mul_div_cancel₀ _ h1,
    ← mul_assoc (x i), mul_div_cancel₀ _ h0]
  ring

theorem score (x : α → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1)
    (B : Finset α) (f : Game α) :
    avg x (D B f) = avg x (fun S => (∑ i ∈ B, Z x i S) * f S) := by
  have h := sum_congr (s₁ := B) rfl fun i _ => score_one x hx i f
  simp only [avg, D, sum_apply, mul_sum, sum_mul] at h ⊢
  rw [sum_comm, h, sum_comm]

end SSI

#print axioms SSI.mass_insert
#print axioms SSI.mass_ignore
#print axioms SSI.mass_pair
#print axioms SSI.mass_sum
#print axioms SSI.mass_nonneg
#print axioms SSI.avg_one
#print axioms SSI.avg_mono
#print axioms SSI.avg_pair
#print axioms SSI.avg_diff
#print axioms SSI.score_one
#print axioms SSI.score
