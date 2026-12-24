import TriplingResidual
import TriplingAccount
import TriplingGreedy
import TriplingCapacity
import TriplingSum

/-! A single order competes with every comparison order at every horizon. -/
noncomputable section
namespace Tripling
open Finset

variable {α : Type*} [Fintype α] [Nonempty α]

private theorem bound (s : α → ℕ → ℝ) (hn : ∀ x t, 0 ≤ s x t)
    (ha : ∀ x, AntitoneOn (s x) (Set.Ici 1)) (P Q : Order α) (hg : Greedy s P)
    {k : ℕ} (hpos : 1 ≤ k) (hk : k ≤ Fintype.card α) :
    value s Q k ≤ (10/3 : ℝ) * value s P k := by
  have hK : 2 ≤ k+1 := by omega
  have hs := suffix_sum (k+1) hK (envelope s P (k+1)) (missed s P (k+1))
    ((missed_anti s P hn _).antitoneOn _)
    (fun _ hi => missed_zero s P hi)
    (fun _ _ => envelope_nonneg s P hn _ _)
    ((envelope_anti s P _).antitoneOn _)
    (fun _ hi => recurrence s P hn ha hg hi (by omega))
    (fun h hh => capacity_prefix _ h hK hh)
  have hcap : (∑ i ∈ Ico 1 (k+1), capacity (k+1) i * envelope s P (k+1) i)
      ≤ value s P k := by
    rw [value_eq]
    exact sum_le_sum fun _ h => selected s P ha h hn
  linarith [compare_value s hn P Q k hk]

omit [Nonempty α] in
/-- Scores of the algorithm use zeroes outside the supplied time interval. -/
def padded (s : α → ℕ → ℝ) (x : α) (i : ℕ) : ℝ :=
  if i ∈ Icc 1 (Fintype.card α) then s x i else 0

omit [Nonempty α] in
theorem padded_value (s : α → ℕ → ℝ) (P : Order α) {k : ℕ} (hk : k ≤ Fintype.card α) :
    value (padded s) P k = value s P k := by
  refine sum_congr rfl fun t ht => sum_congr rfl fun i _ => ?_
  obtain ⟨_,_⟩ := mem_Icc.mp ht
  exact ite_eq_left (mem_Icc.mpr ⟨by omega, by omega⟩)

theorem greedy_bound (s : α → ℕ → ℝ)
    (hn : ∀ x, ∀ i ∈ Icc 1 (Fintype.card α), 0 ≤ s x i)
    (ha : ∀ x, AntitoneOn (s x) (Set.Icc 1 (Fintype.card α)))
    (P : Order α) (hg : Greedy (padded s) P) (Q : Order α)
    (k : ℕ) (hk : k ∈ Icc 1 (Fintype.card α)) :
    value s Q k ≤ (10/3 : ℝ) * value s P k := by
  have hnn : ∀ x i, 0 ≤ padded s x i := by
    intro x i
    unfold padded
    split
    · exact hn _ _ ‹_›
    · exact le_rfl
  have hdec : ∀ x, AntitoneOn (padded s x) (Set.Ici 1) := by
    intro x i hi j _ hij
    have h1 : 1 ≤ i := hi
    by_cases hj : j ∈ Icc 1 (Fintype.card α)
    · have hi' := mem_Icc.mpr (show 1 ≤ i ∧ i ≤ Fintype.card α from
        ⟨h1,hij.trans (mem_Icc.mp hj).2⟩)
      simpa only [padded, ite_eq_left hj, ite_eq_left hi'] using
        ha x (Set.mem_Icc.mpr (mem_Icc.mp hi')) (Set.mem_Icc.mpr (mem_Icc.mp hj)) hij
    · rw [show padded s x j = 0 from ite_eq_right hj]
      exact hnn _ _
  obtain ⟨hpos,hcard⟩ := mem_Icc.mp hk
  rw [← padded_value s Q hcard, ← padded_value s P hcard]
  exact bound _ hnn hdec P Q hg hpos hcard

/-- The tripling algorithm achieves a ratio of 10/3 for every instance.
The same order works for all prefix sizes and all comparison permutations. -/
theorem decreasing_selection (s : α → ℕ → ℝ)
    (hn : ∀ x, ∀ i ∈ Icc 1 (Fintype.card α), 0 ≤ s x i)
    (ha : ∀ x, AntitoneOn (s x) (Set.Icc 1 (Fintype.card α))) :
    ∃ P : Order α, Greedy (padded s) P ∧
      ∀ Q : Order α, ∀ k ∈ Icc 1 (Fintype.card α),
        value s Q k ≤ (10/3 : ℝ) * value s P k := by
  obtain ⟨P,hg⟩ := greedy_exists (padded s)
  exact ⟨P,hg,greedy_bound s hn ha P hg⟩

end Tripling

#print axioms Tripling.padded
#print axioms Tripling.padded_value
#print axioms Tripling.greedy_bound
#print axioms Tripling.decreasing_selection
