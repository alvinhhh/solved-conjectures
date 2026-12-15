import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

variable {ι : Type*} [DecidableEq ι]

structure Poly (f : Finset ι → ℝ) : Prop where
  zero : f ∅ = 0
  mono : ∀ ⦃S T : Finset ι⦄, S ⊆ T → f S ≤ f T
  submod : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T

def Reduced (f : Finset ι → ℝ) (a : ι) : Prop :=
  ∀ g h : Finset ι → ℝ, Poly g → Poly h → (∀ S, f S = g S + h S) →
    (∀ S, a ∉ S → h (insert a S) = h S) → ∀ S, h S = 0

def Extreme (f : Finset ι → ℝ) : Prop :=
  (∃ S, 0 < f S) ∧ ∀ g h : Finset ι → ℝ, Poly g → Poly h → (∀ S, f S = g S + h S) →
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ∀ S, h S = r*f S

def wt (w : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, w i

def capped (w : ι → ℝ) (C : ℝ) (S : Finset ι) := min C (wt w S)

variable {f g h : Finset ι → ℝ} {w : ι → ℝ} {C : ℝ}

theorem capped_poly (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ C) : Poly (capped w C) := by
  have hm {S T : Finset ι} (h : S ⊆ T) : wt w S ≤ wt w T :=
    sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw i)
  refine ⟨by simp [capped, wt, min_eq_right hc], fun _ _ h => min_le_min le_rfl (hm h), ?_⟩
  intro S T
  have hi : wt w (S ∪ T) + wt w (S ∩ T) = wt w S + wt w T := sum_union_inter
  unfold capped
  rcases le_total C (wt w S) with a | a
  · rw [min_eq_left a]
    exact add_le_add (min_le_left _ _) (min_le_min le_rfl (hm (inter_subset_right)))
  rcases le_total C (wt w T) with b | b
  · rw [min_eq_left b, add_comm (min C (wt w S))]
    exact add_le_add (min_le_left _ _) (min_le_min le_rfl (hm (inter_subset_left)))
  rw [min_eq_right a, min_eq_right b, ← hi]
  exact add_le_add (min_le_right _ _) (min_le_right _ _)

theorem subadd (hf : Poly f) (S : Finset ι) : f S ≤ ∑ i ∈ S, f {i} := by
  induction S using Finset.induction_on with
  | empty => simp [hf.zero]
  | @insert i S hi ih =>
    have he := hf.submod {i} S
    rw [singleton_union, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hi),
      hf.zero, add_zero] at he
    rw [sum_insert hi]
    exact he.trans (add_le_add le_rfl ih)

theorem additive (hg : Poly g) (hh : Poly h) (he : ∀ S, capped w C S = g S + h S)
    {S : Finset ι} (hs : wt w S ≤ C) : h S = ∑ i ∈ S, h {i} := by
  have hsum : (∑ i ∈ S, g {i}) + (∑ i ∈ S, h {i}) ≤ wt w S := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← he]
    simpa only [capped, wt, sum_singleton] using min_le_right C (w i)
  have ht := he S
  rw [capped, min_eq_right hs] at ht
  exact le_antisymm (subadd hh S) (by linarith only [ht, hsum, subadd hg S])

theorem saturated [Fintype ι] (hw : ∀ i, 0 ≤ w i)
    (hg : Poly g) (hh : Poly h) (he : ∀ S, capped w C S = g S + h S)
    {S : Finset ι} (hs : C ≤ wt w S) : h S = h univ := by
  have hu : C ≤ wt w univ := hs.trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hw i))
  have h₁ := he S
  have h₂ := he univ
  rw [capped, min_eq_left hs] at h₁
  rw [capped, min_eq_left hu] at h₂
  exact le_antisymm (hh.mono (subset_univ _)) (by linarith only [h₁, h₂, hg.mono (subset_univ S)])

#print axioms Poly
#print axioms Reduced
#print axioms Extreme
#print axioms wt
#print axioms capped
#print axioms capped_poly
#print axioms subadd
#print axioms additive
#print axioms saturated
end SingletonRatio
