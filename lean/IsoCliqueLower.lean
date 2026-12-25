import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# A bound for the sum of clique isolation numbers

A finite graph is specified by its vertex set and adjacency relation. Restricting
the vertex set gives the induced graph. The bound also holds without hypotheses
on adjacency, since every ordered pair of distinct clique vertices is adjacent.
-/

namespace CliqueIsolation

open Finset

variable {α : Type*}

/-- Every two distinct vertices of the clique are adjacent. -/
def IsClique (E : α → α → Prop) (C : Finset α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → E x y

/-- The closed neighborhood of a subset of vertices meets every clique of size `i`. -/
def Isolates (E : α → α → Prop) (V : Finset α) (i : ℕ) (D : Finset α) : Prop :=
  D ⊆ V ∧ ∀ C : Finset α, C ⊆ V → C.card = i → IsClique E C →
    ∃ x ∈ D, ∃ y ∈ C, x = y ∨ E x y

/-- The minimum size of a set isolating all cliques of size `i` is `n`. -/
def IsNumber (E : α → α → Prop) (V : Finset α) (i n : ℕ) : Prop :=
  (∃ D : Finset α, Isolates E V i D ∧ D.card = n) ∧
    ∀ D : Finset α, Isolates E V i D → n ≤ D.card

/-- A minimum exists at every positive clique size, even for the empty graph. -/
theorem exists_number (E : α → α → Prop) (V : Finset α) (i : ℕ) :
    ∃ n, IsNumber E V (i + 1) n := by
  classical
  let S := V.powerset.filter (Isolates E V (i + 1))
  have hV : Isolates E V (i + 1) V := by
    refine ⟨Subset.rfl, fun C hC hc _ => ?_⟩
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.card by rw [hc]; exact Nat.succ_pos _)
    exact ⟨x, hC hx, x, hx, Or.inl rfl⟩
  have hS : S.Nonempty := ⟨V, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hV⟩⟩
  obtain ⟨D, hD, hmin⟩ := S.exists_min_image card hS
  refine ⟨D.card, ⟨D, (mem_filter.mp hD).2, rfl⟩, fun B hB => ?_⟩
  exact hmin B (mem_filter.mpr ⟨mem_powerset.mpr hB.1, hB⟩)

/-- It suffices that each entry is a lower bound on every isolating set. -/
private theorem sum_lower_bounds (E : α → α → Prop) (V : Finset α) (k : ℕ) (a : ℕ → ℕ)
    (h : ∀ i < k, ∀ D : Finset α, Isolates E V (i + 1) D → a i ≤ D.card) :
    ∑ i ∈ range k, a i ≤ V.card := by
  classical
  induction V using Finset.strongInductionOn generalizing a with
  | _ V ih =>
    by_cases hV : V.Nonempty
    · let N := fun x => V.filter (fun y => x = y ∨ E x y)
      obtain ⟨v, hv, hmax⟩ := V.exists_max_image (fun x => (N x).card) hV
      have hN : N v ⊆ V := filter_subset _ _
      have hsmall : V \ N v ⊂ V := by
        refine ⟨sdiff_subset, fun hsub => ?_⟩
        exact (mem_sdiff.mp (hsub hv)).2 (mem_filter.mpr ⟨hv, Or.inl rfl⟩)
      -- Any clique avoiding the closed neighborhood is in the induced graph.
      have hrest : ∑ i ∈ range k, (a i - 1) ≤ (V \ N v).card := by
        refine ih _ hsmall (fun i => a i - 1) ?_
        intro i hi D hD
        suffices Isolates E V (i + 1) (insert v D) from
          Nat.sub_le_iff_le_add.mpr ((h i hi _ this).trans (card_insert_le v D))
        refine ⟨insert_subset hv (hD.1.trans sdiff_subset), fun C hC hc hcl => ?_⟩
        by_cases hit : ∃ y ∈ C, v = y ∨ E v y
        · exact ⟨v, mem_insert_self _ _, hit⟩
        have hsub : C ⊆ V \ N v := by
          intro y hy
          exact mem_sdiff.mpr ⟨hC hy, fun hm => hit ⟨y, hy, (mem_filter.mp hm).2⟩⟩
        obtain ⟨x, hx, hxC⟩ := hD.2 C hsub hc hcl
        exact ⟨x, mem_insert_of_mem hx, hxC⟩
      -- Every nonempty clique lies in the closed neighborhood of any of its vertices.
      have hzero : ∀ i < k, (N v).card ≤ i → a i = 0 := by
        intro i hi hbig
        have hempty : Isolates E V (i + 1) ∅ := by
          refine ⟨empty_subset _, fun C hC hc hcl => ?_⟩
          obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.card by rw [hc]; exact Nat.succ_pos _)
          have hsub : C ⊆ N x := by
            intro y hy
            exact mem_filter.mpr ⟨hC hy, or_iff_not_imp_left.mpr (hcl x hx y hy)⟩
          have hle := (card_le_card hsub).trans ((hmax x (hC hx)).trans hbig)
          rw [hc] at hle
          exact (Nat.not_succ_le_self i hle).elim
        exact Nat.eq_zero_of_le_zero (h i hi ∅ hempty)
      let I := (range k).filter (fun i => i < (N v).card)
      have hcount : I.card ≤ (N v).card := by
        rw [← card_range (N v).card]
        exact card_le_card (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      calc
        ∑ i ∈ range k, a i ≤ ∑ i ∈ range k, ((a i - 1) + if i < (N v).card then 1 else 0) := by
          refine sum_le_sum fun i hi => ?_
          split
          · omega
          · rw [hzero i (mem_range.mp hi) (by omega)]
        _ = (∑ i ∈ range k, (a i - 1)) + I.card := by
          rw [sum_add_distrib, ← sum_filter]
          simp [I]
        _ ≤ (V \ N v).card + (N v).card := Nat.add_le_add hrest hcount
        _ = V.card := card_sdiff_add_card_eq_card hN
    · have hzero : ∀ i ∈ range k, a i = 0 := by
        intro i hi
        apply Nat.eq_zero_of_le_zero
        refine h i (mem_range.mp hi) ∅ ⟨empty_subset _, fun C hC hc _ => ?_⟩
        exact (hV ((card_pos.mp (show 0 < C.card by rw [hc]; exact Nat.succ_pos _)).mono hC)).elim
      rw [sum_eq_zero hzero]
      exact Nat.zero_le _

/-- The sum of the first `k` clique isolation numbers is at most the graph order. -/
theorem sum_le_card (E : α → α → Prop) (V : Finset α) (k : ℕ) (a : ℕ → ℕ)
    (h : ∀ i < k, IsNumber E V (i + 1) (a i)) :
    ∑ i ∈ range k, a i ≤ V.card :=
  sum_lower_bounds E V k a fun i hi => (h i hi).2

end CliqueIsolation

#print axioms CliqueIsolation.IsClique
#print axioms CliqueIsolation.Isolates
#print axioms CliqueIsolation.IsNumber
#print axioms CliqueIsolation.exists_number
#print axioms CliqueIsolation.sum_le_card
