import TraceActive
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Apply the finite graph bound to each order of a word. Intervals are
indexed by position in the list to allow equal periods and equal endpoints. -/
namespace RationalPower.Circuits

open Finset

variable {α : Type*} [LinearOrder α]

def ClassData (w : ℕ → α) (n : ℕ) (ps : List (ℕ × ℕ))
    (X : Fin ps.length → ℕ → α) : Prop :=
  (∀ i, Primitive (X i) (ps.get i).1) ∧
  (∀ i k, i ≠ k → ∀ a b, ∃ t, X i (a+t) ≠ X k (b+t)) ∧
  ∀ i j, j < (ps.get i).2 → Visible w n j (X i)

noncomputable def multiplicity (ps : List (ℕ × ℕ)) (j : ℕ) : ℝ :=
  (ps.map (fun z => if z.1 ≤ j ∧ j < z.2 then (1 : ℝ) else 0)).sum

private def atOrder (ps : List (ℕ × ℕ)) (j : ℕ) : Finset (Fin ps.length) :=
  univ.filter fun i => (ps.get i).1 ≤ j ∧ j < (ps.get i).2

private theorem as_card (ps : List (ℕ × ℕ)) (j : ℕ) :
    multiplicity ps j = ((atOrder ps j).card : ℝ) := by
  let f := fun z : ℕ × ℕ => if z.1 ≤ j ∧ j < z.2 then (1 : ℝ) else 0
  calc
    multiplicity ps j = ((List.ofFn ps.get).map f).sum := by
      rw [List.ofFn_get]
      rfl
    _ = ∑ i : Fin ps.length, f (ps.get i) := by
      rw [List.map_ofFn, Fin.sum_ofFn]
      rfl
    _ = _ := by
      unfold f atOrder
      rw [← Finset.sum_filter]
      simp

theorem rank_and_disappearance (w : ℕ → α) (n : ℕ) (ps : List (ℕ × ℕ))
    (X : Fin ps.length → ℕ → α) (data : ClassData w n ps X) :
    (∀ j ∈ Ico 0 (n+1), multiplicity ps j ≤
      1 + (((Fac w n (j+1)).card : ℝ) - (Fac w n j).card)) ∧
    (∀ i ∈ Ico 0 (n+1), ((Fac w n (i+1)).card : ℝ) - (Fac w n i).card < 0 →
      ∀ j ∈ Ico i (n+1), multiplicity ps j = 0) := by
  obtain ⟨hp,hd,hv⟩ := data
  constructor
  · intro j hj
    have hjn := Nat.le_of_lt_succ (mem_Ico.mp hj).2
    have hr := active_rank w n j hjn (atOrder ps j) (fun i => (ps.get i).1) X
      (fun i _ => hp i) (fun i _ k _ => hd i k)
      (fun i hi => hv i j (mem_filter.mp hi).2.2)
      (fun i hi => (mem_filter.mp hi).2.1)
    have hcast : ((Fac w n j).card : ℝ) + (atOrder ps j).card ≤
        ((Fac w n (j+1)).card : ℝ) + 1 := by exact_mod_cast hr
    rw [as_card]
    linarith only [hcast]
  · intro i hi hneg j hj
    have he : atOrder ps j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      have he := (mem_filter.mp ha).2.2
      have hsize := visible_size (Nat.le_of_lt_succ (mem_Ico.mp hi).2)
        (hp a).1 (hp a).2.1 (hv a i (lt_of_le_of_lt (mem_Ico.mp hj).1 he))
      exact (not_le_of_gt hneg) (sub_nonneg.mpr (Nat.cast_le.mpr hsize))
    rw [as_card,he,card_empty,Nat.cast_zero]

end RationalPower.Circuits
