import ColourScalar
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Set.Pairwise.Basic

/-! Peel off one bounded zero-sum subset at a time. -/
namespace ColourPatch

open Finset

theorem scalar_partition {C : Type} [DecidableEq C] (a : C → ℤ) (k : ℕ) (s : Finset C)
    (ha : ∀ j ∈ s, -(k : ℤ) ≤ a j ∧ a j ≤ (k : ℤ))
    (hz : ∑ j ∈ s, a j = 0) :
    ∃ P : Finset (Finset C), P.biUnion id = s ∧ (P : Set (Finset C)).PairwiseDisjoint id ∧
      ∀ b ∈ P, b.card ≤ 2*k+1 ∧ ∑ j ∈ b, a j = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨∅, by simp⟩
    obtain ⟨b, hbs, hib, hb, hbz⟩ := scalar_block a s i k hi ha hz
    have hsub : s \ b ⊂ s := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨i, hi, fun h => (mem_sdiff.mp h).2 hib⟩
    have hrem := sum_sdiff (f := a) hbs
    obtain ⟨P, hp, hd, hall⟩ := ih (s \ b) hsub (fun j hj => ha j (mem_sdiff.mp hj).1)
      (by omega)
    refine ⟨insert b P, ?_, ?_, ?_⟩
    · rw [biUnion_insert, hp, union_comm]
      exact sdiff_union_of_subset hbs
    · rw [coe_insert]
      apply hd.insert
      intro d hdp _
      refine disjoint_left.mpr ?_
      intro j hjb hjd
      have hh : j ∈ P.biUnion id := mem_biUnion.mpr ⟨d, hdp, hjd⟩
      rw [hp] at hh
      exact (mem_sdiff.mp hh).2 hjb
    · intro d hd
      rcases mem_insert.mp hd with rfl | h
      · exact ⟨hb, hbz⟩
      · exact hall d h

theorem sum_range {C : Type} (a : C → ℤ) (b : Finset C) (k d : ℕ)
    (hb : b.card ≤ d) (ha : ∀ j ∈ b, -(k : ℤ) ≤ a j ∧ a j ≤ (k : ℤ)) :
    -((k*d : ℕ) : ℤ) ≤ ∑ j ∈ b, a j ∧ ∑ j ∈ b, a j ≤ ((k*d : ℕ) : ℤ) := by
  have h := Nat.mul_le_mul_left k hb
  have he : ∑ _j ∈ b, (k : ℤ) = ((k*b.card : ℕ) : ℤ) := by
    simp [mul_comm]
  have hn : ∑ _j ∈ b, -(k : ℤ) = -((k*b.card : ℕ) : ℤ) := by rw [sum_neg_distrib, he]
  have hu := Finset.sum_le_sum (s := b) (fun j hj => (ha j hj).2)
  have hl := Finset.sum_le_sum (s := b) (fun j hj => (ha j hj).1)
  omega

end ColourPatch
