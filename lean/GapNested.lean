import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace PositiveGap

open Finset

private theorem gaps (s : Finset ℝ) (b : ℝ) (hb : ∀ x ∈ s, b ≤ x) :
    ∃ p : ℝ → ℝ, (∀ t, 0 ≤ p t) ∧
      ∀ x ∈ s, b + (∑ t ∈ s, if t ≤ x then p t else 0) = x := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => exact ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨p, hp, hsum⟩ := ih a (fun t ht => (ha t ht).le)
    have hba := hb a (mem_insert_self a s)
    have hnot : a ∉ s := fun h => (ha a h).false
    let q := fun t => if t = a then a - b else p t
    refine ⟨q, fun t => ?_, fun x hx => ?_⟩
    · unfold q
      split
      · exact sub_nonneg.mpr hba
      · exact hp t
    · have hax : a ≤ x := (mem_insert.mp hx).elim (fun h => h.ge) (fun h => (ha x h).le)
      have tail : (∑ t ∈ s, if t ≤ x then q t else 0) =
          ∑ t ∈ s, if t ≤ x then p t else 0 := by
        refine sum_congr rfl fun t ht => ?_
        simp only [q, ite_eq_right (ha t ht).ne']
      rw [sum_insert hnot, ite_eq_left hax, tail, show q a = a - b by simp [q],
        ← add_assoc, add_sub_cancel]
      rcases mem_insert.mp hx with rfl | h
      · rw [sum_eq_zero, add_zero]
        intro t ht
        exact ite_eq_right (ha t ht).not_ge
      · exact hsum x h

theorem nested {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (A : Finset ι) (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1)
    (ha : ∀ i ∈ A, c ≤ v i) :
    ∃ w : Finset ι → ℝ, (∀ T, 0 ≤ w T) ∧ (∑ T, w T = 1) ∧
      (∀ i, (∑ T : Finset ι, if i ∈ T then w T else 0) = v i) ∧
      (∀ i j, (∑ T : Finset ι, if i ∈ T ∧ j ∈ T then w T else 0) = min (v i) (v j)) ∧
      c ≤ ∑ T : Finset ι, if A ⊆ T then w T else 0 := by
  let s := insert 1 (insert c (univ.image v))
  have bounds : ∀ t ∈ s, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨zero_le_one, le_rfl⟩
    rcases mem_insert.mp ht with rfl | ht
    · exact hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact hv i
  have hmem (i : ι) : v i ∈ s :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem v (mem_univ i)))
  obtain ⟨p, hp, hsum⟩ := gaps s 0 (fun t ht => (bounds t ht).1)
  simp only [zero_add] at hsum
  let cut := fun t : ℝ => univ.filter (fun i => t ≤ v i)
  let w := fun T : Finset ι => ∑ t ∈ s, if cut t = T then p t else 0
  have push (P : Finset ι → Prop) [DecidablePred P] :
      (∑ T, if P T then w T else 0) = ∑ t ∈ s, if P (cut t) then p t else 0 := by
    rw [← sum_filter]
    unfold w
    rw [sum_comm]
    simp only [sum_ite_eq, mem_filter, mem_univ, true_and]
  have hpos (t : ℝ) (P : Prop) [Decidable P] : 0 ≤ if P then p t else 0 := by
    split
    · exact hp t
    · exact le_rfl
  refine ⟨w, fun T => sum_nonneg fun t _ => hpos t (cut t = T), ?_, ?_, ?_, ?_⟩
  · have total : (∑ T, w T) = ∑ t ∈ s, p t := by
      simpa only [ite_true] using push (fun _ => True)
    refine total.trans (Eq.trans ?_ (hsum 1 (mem_insert_self _ _)))
    exact sum_congr rfl fun t ht => (ite_eq_left (bounds t ht).2).symm
  · intro i
    rw [push (fun T => i ∈ T)]
    simpa only [cut, mem_filter, mem_univ, true_and] using hsum (v i) (hmem i)
  · intro i j
    have hm : min (v i) (v j) ∈ s := by
      rcases le_total (v i) (v j) with h | h
      · rw [min_eq_left h]
        exact hmem i
      · rw [min_eq_right h]
        exact hmem j
    rw [push (fun T => i ∈ T ∧ j ∈ T)]
    simpa only [cut, mem_filter, mem_univ, true_and, le_min_iff] using hsum _ hm
  · rw [push (fun T => A ⊆ T)]
    refine (hsum c (mem_insert_of_mem (mem_insert_self _ _))).symm.le.trans ?_
    refine sum_le_sum fun t _ => ?_
    by_cases h : t ≤ c
    · have hs : A ⊆ cut t := fun i hi => mem_filter.mpr ⟨mem_univ i, h.trans (ha i hi)⟩
      simp [h, hs]
    · rw [ite_eq_right h]
      exact hpos t (A ⊆ cut t)

#print axioms nested

end PositiveGap
