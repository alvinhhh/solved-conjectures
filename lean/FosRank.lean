import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

/-! Finite samples with distinct values have a unique observation of each rank.
The rank selectors are measurable on the entire sample space. -/

namespace Fos
open Finset

@[reducible] def ranked {n : ℕ} (y : Fin n → ℝ) (k : ℕ) (i : Fin n) : Prop :=
  ((Finset.univ : Finset (Fin n)).filter fun j => y j < y i).card + 1 = k

noncomputable def rankValue {n : ℕ} (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if ranked y k i then y i else 0

private theorem count_lt {n : ℕ} (y : Fin n → ℝ) {i j : Fin n} (h : y i < y j) :
    (univ.filter fun a => y a < y i).card < (univ.filter fun a => y a < y j).card := by
  apply card_lt_card
  constructor
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans h⟩
  · intro hsub
    exact lt_irrefl (y i) (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ i,h⟩))).2

private theorem count_inj {n : ℕ} (y : Fin n → ℝ) (hy : Function.Injective y)
    {i j : Fin n} (he : (univ.filter fun a => y a < y i).card =
      (univ.filter fun a => y a < y j).card) : i = j := by
  rcases lt_trichotomy (y i) (y j) with h | h | h
  · exact ((count_lt y h).ne he).elim
  · exact hy h
  · exact ((count_lt y h).ne he.symm).elim

theorem unique_rank {n : ℕ} (y : Fin n → ℝ) (hy : Function.Injective y) (k : ℕ)
    (hk : 1 ≤ k) (hn : k ≤ n) : ∃! i, ranked y k i := by
  have bound (i : Fin n) : (univ.filter fun j => y j < y i).card < n := by
    have hs : (univ.filter fun j => y j < y i) ⊂ (univ : Finset (Fin n)) :=
      ⟨filter_subset _ _, fun h => lt_irrefl (y i) (mem_filter.mp (h (mem_univ i))).2⟩
    simpa only [card_univ, Fintype.card_fin] using card_lt_card hs
  let f : Fin n → Fin n := fun i => ⟨_,bound i⟩
  have hf : Function.Injective f := fun _ _ he => count_inj y hy (congrArg Fin.val he)
  obtain ⟨i,hi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩).2
    ⟨k-1,by omega⟩
  have hc : (univ.filter fun j => y j < y i).card = k-1 := congrArg Fin.val hi
  have hr : ranked y k i := by unfold ranked; omega
  exact ⟨i,hr,fun _ hj => count_inj y hy (Nat.succ.inj (hj.trans hr.symm))⟩

theorem rank_value {n : ℕ} (y : Fin n → ℝ) (hy : Function.Injective y) (k : ℕ)
    (i : Fin n) (h : ranked y k i) : rankValue y k = y i := by
  rw [rankValue, sum_eq_single_of_mem i (mem_univ _), ite_eq_left h]
  intro j _ hne
  exact ite_eq_right (fun hj => hne (count_inj y hy (Nat.succ.inj (hj.trans h.symm))))

theorem rank_tail {n : ℕ} (y : Fin n → ℝ) (hy : Function.Injective y) (k : ℕ)
    (hk : 1 ≤ k) (hn : k ≤ n) (t : ℝ) :
    t < rankValue y k ↔ ((Finset.univ : Finset (Fin n)).filter fun j => y j ≤ t).card < k := by
  obtain ⟨i,hi,_⟩ := unique_rank y hy k hk hn
  rw [rank_value y hy k i hi]
  unfold ranked at hi
  constructor
  · intro ht
    have hs : (univ.filter fun j => y j ≤ t) ⊆ (univ.filter fun j => y j < y i) :=
      fun _ ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans_lt ht⟩
    have := card_le_card hs
    omega
  · intro h
    by_contra hn'
    have ht := le_of_not_gt hn'
    have hs : (univ.filter fun j => y j < y i) ⊂ (univ.filter fun j => y j ≤ t) := by
      constructor
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.le.trans ht⟩
      · intro hsub
        exact lt_irrefl (y i) (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ i,ht⟩))).2
    have := card_lt_card hs
    omega

theorem measurable_ranked (n k : ℕ) (i : Fin n) :
    MeasurableSet {y : Fin n → ℝ | ranked y k i} := by
  have hcount : Measurable (fun y : Fin n → ℝ =>
      ∑ j, if y j < y i then (1:ℕ) else 0) := by
    apply Finset.measurable_fun_sum
    intro j _
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const
  simpa only [ranked, sum_boole, Nat.cast_id] using
    measurableSet_eq_fun (hcount.add_const 1) (measurable_const (a := k))

theorem measurable_rankValue (n k : ℕ) :
    Measurable (fun y : Fin n → ℝ => rankValue y k) := by
  unfold rankValue
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurable_ranked n k i) (measurable_pi_apply i) measurable_const

end Fos

#print axioms Fos.unique_rank
#print axioms Fos.rank_value
#print axioms Fos.rank_tail
#print axioms Fos.measurable_ranked
#print axioms Fos.measurable_rankValue
