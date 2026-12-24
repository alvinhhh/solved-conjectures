import TriplingOrder

/-!
# Accounting for a comparator order

`value_eq` rewrites the value of an order row by row: the row bought at position `i`
contributes its window `[i, k+1)`.

`compare_value` bounds the value of any comparator order `Q` by the value of `P` plus, for
each position `i`, the best window `[i, k+1)` among the rewards that `P` has not yet bought.
Each reward collected by `Q` at time `t` is split into the part still unpurchased by `P`
(`left s P`) and the part of a row that `P` already holds at time `t`.
-/

namespace Tripling

open Finset

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
/-- The value of an order, summed row by row instead of time by time. -/
theorem value_eq (s : α → ℕ → ℝ) (P : Order α) (k : ℕ) :
    value s P k = ∑ i ∈ Ico 1 (k+1), window (s (P.pick i)) i (k+1) := by
  unfold value window
  refine sum_comm' fun t i => ?_
  simp only [mem_Icc, mem_Ico]
  omega

omit [Nonempty α] in
/-- What remains of a reward after removing the unpurchased part: the full reward if `P`
already holds the row, and nothing otherwise. -/
private theorem covered_eq (s : α → ℕ → ℝ) (P : Order α) (x : α) (t : ℕ) :
    s x t - left s P x t = if P.time x ≤ t then s x t else 0 := by
  unfold left
  split_ifs with h₁ h₂ h₂
  · omega
  · exact sub_self _
  · exact sub_zero _
  · omega

omit [Nonempty α] in
/-- At time `t`, the rows of the comparator prefix that `P` already holds inject into the
prefix of `P` of the same length, so their rewards are dominated by those of `P`. -/
private theorem covered_le (s : α → ℕ → ℝ) (hn : ∀ x t, 0 ≤ s x t) (P Q : Order α)
    {t : ℕ} (ht : t ≤ Fintype.card α) :
    ∑ j ∈ Icc 1 t, (s (Q.pick j) t - left s P (Q.pick j) t) ≤
      ∑ i ∈ Icc 1 t, s (P.pick i) t := by
  have hinj : Set.InjOn (fun j => P.time (Q.pick j))
      ((Icc 1 t).filter fun j => P.time (Q.pick j) ≤ t) := by
    intro a ha b hb hab
    have ha' : a ∈ Icc 1 (Fintype.card α) :=
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,
        (mem_Icc.mp (mem_filter.mp ha).1).2.trans ht⟩
    have hb' : b ∈ Icc 1 (Fintype.card α) :=
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hb).1).1,
        (mem_Icc.mp (mem_filter.mp hb).1).2.trans ht⟩
    have hpick : Q.pick a = Q.pick b := by
      have h := congrArg P.pick hab
      simpa only [P.pick_time] using h
    calc a = Q.time (Q.pick a) := (Q.time_pick a ha').symm
      _ = Q.time (Q.pick b) := by rw [hpick]
      _ = b := Q.time_pick b hb'
  calc ∑ j ∈ Icc 1 t, (s (Q.pick j) t - left s P (Q.pick j) t)
      = ∑ j ∈ Icc 1 t, if P.time (Q.pick j) ≤ t then s (Q.pick j) t else 0 :=
        sum_congr rfl fun j _ => covered_eq s P (Q.pick j) t
    _ = ∑ j ∈ (Icc 1 t).filter (fun j => P.time (Q.pick j) ≤ t), s (Q.pick j) t :=
        (sum_filter _ _).symm
    _ = ∑ j ∈ (Icc 1 t).filter (fun j => P.time (Q.pick j) ≤ t),
          s (P.pick (P.time (Q.pick j))) t :=
        sum_congr rfl fun j _ => by rw [P.pick_time]
    _ = ∑ i ∈ ((Icc 1 t).filter fun j => P.time (Q.pick j) ≤ t).image
          (fun j => P.time (Q.pick j)), s (P.pick i) t :=
        (sum_image (f := fun i => s (P.pick i) t) hinj).symm
    _ ≤ ∑ i ∈ Icc 1 t, s (P.pick i) t := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hn _ _
        intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        exact mem_Icc.mpr ⟨(mem_Icc.mp (P.position _)).1, (mem_filter.mp hj).2⟩

/-- Any comparator order `Q` is worth at most the order `P` plus, position by position,
the best window still unpurchased by `P`. -/
theorem compare_value (s : α → ℕ → ℝ) (hn : ∀ x t, 0 ≤ s x t) (P Q : Order α) (k : ℕ)
    (hk : k ≤ Fintype.card α) :
    value s Q k ≤ value s P k + ∑ i ∈ Ico 1 (k+1), missed s P (k+1) i := by
  have hsplit : value s Q k = value (left s P) Q k +
      ∑ t ∈ Icc 1 k, ∑ j ∈ Icc 1 t, (s (Q.pick j) t - left s P (Q.pick j) t) := by
    unfold value
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hcov : ∑ t ∈ Icc 1 k, ∑ j ∈ Icc 1 t, (s (Q.pick j) t - left s P (Q.pick j) t) ≤
      value s P k := by
    unfold value
    exact sum_le_sum fun t ht => covered_le s hn P Q ((mem_Icc.mp ht).2.trans hk)
  have hleft : value (left s P) Q k ≤ ∑ i ∈ Ico 1 (k+1), missed s P (k+1) i := by
    rw [value_eq]
    refine sum_le_sum fun i _ => ?_
    unfold missed
    exact le_sup' (fun x => window (left s P x) i (k+1)) (mem_univ _)
  linarith

end Tripling

#print axioms Tripling.value_eq
#print axioms Tripling.compare_value
