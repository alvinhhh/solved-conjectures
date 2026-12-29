import ColourPartition
import ColourPatch
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A bounded sublist containing any prescribed index.

First partition the indices into short blocks balancing one coordinate.
Treat the blocks as new indices and balance the remaining coordinates.
The price for dropping a coordinate is an increase in the entry bound.
-/

namespace ColourPatch
open Finset

def blockBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => blockBound n (k*(2*k+1)) * (2*k+1)

theorem vector_block {V : Type} [DecidableEq V] (I : Finset V) :
    ∀ {C : Type} [DecidableEq C] (a : V → C → ℤ) (s : Finset C) (i : C) (k : ℕ),
    i ∈ s → (∀ v ∈ I, ∀ j ∈ s, -(k : ℤ) ≤ a v j ∧ a v j ≤ (k : ℤ)) →
    (∀ v ∈ I, ∑ j ∈ s, a v j = 0) →
    ∃ b ⊆ s, i ∈ b ∧ b.card ≤ blockBound I.card k ∧ ∀ v ∈ I, ∑ j ∈ b, a v j = 0 := by
  induction I using Finset.induction_on with
  | empty =>
    intro C _ a s i k hi _ _
    exact ⟨{i}, singleton_subset_iff.mpr hi, by simp [blockBound]⟩
  | @insert v I hv ih =>
    intro C _ a s i k hi ha hz
    obtain ⟨P, hP, hd, hp⟩ := scalar_partition (a v) k s
      (ha v (mem_insert_self _ _)) (hz v (mem_insert_self _ _))
    have hsub (b : Finset C) (hb : b ∈ P) : b ⊆ s := by
      intro j hj
      rw [← hP]
      exact mem_biUnion.mpr ⟨b, hb, hj⟩
    let z (w : V) (b : Finset C) := ∑ j ∈ b, a w j
    have hval (w : V) (hw : w ∈ I) (b : Finset C) (hb : b ∈ P) :
        -((k*(2*k+1) : ℕ) : ℤ) ≤ z w b ∧ z w b ≤ ((k*(2*k+1) : ℕ) : ℤ) :=
      sum_range (a w) b k (2*k+1) (hp b hb).1
        (fun j hj => ha w (mem_insert_of_mem hw) j (hsub b hb hj))
    have hzero (w : V) (hw : w ∈ I) : ∑ b ∈ P, z w b = 0 := by
      have h := hz w (mem_insert_of_mem hw)
      rw [← hP, sum_biUnion hd] at h
      exact h
    have hiP : i ∈ P.biUnion id := hP.symm ▸ hi
    obtain ⟨b, hb, hib⟩ := mem_biUnion.mp hiP
    obtain ⟨Q, hQP, hbQ, hcard, hsum⟩ := ih z P b (k*(2*k+1)) hb hval hzero
    have hdQ : (Q : Set (Finset C)).PairwiseDisjoint id :=
      fun _ hx _ hy hne => hd (hQP hx) (hQP hy) hne
    refine ⟨Q.biUnion id, ?_, mem_biUnion.mpr ⟨b, hbQ, hib⟩, ?_, ?_⟩
    · intro j hj
      obtain ⟨d, hd', hjd⟩ := mem_biUnion.mp hj
      exact hsub d (hQP hd') hjd
    · rw [card_insert_of_notMem hv, blockBound, card_biUnion hdQ]
      calc
        _ ≤ ∑ _d ∈ Q, (2*k+1) := sum_le_sum (fun d hd' => (hp d (hQP hd')).1)
        _ = Q.card * (2*k+1) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hcard
    · intro w hw
      rw [sum_biUnion hdQ]
      rcases mem_insert.mp hw with rfl | h
      · exact sum_eq_zero fun d hd' => (hp d (hQP hd')).2
      · exact hsum w h

variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]

def difference (X Y : C → Finset V) (v : V) (i : C) : ℤ :=
  (if v ∈ X i then 1 else 0) - (if v ∈ Y i then 1 else 0)

omit [Fintype V] [DecidableEq C] in
theorem sum_difference (X Y : C → Finset V) (s : Finset C) (v : V) :
    ∑ i ∈ s, difference X Y v i = (count s X v : ℤ) - (count s Y v : ℤ) := by
  simp only [difference, count, sum_sub_distrib, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

theorem bounded_blocks : smallBlocks V C (blockBound (Fintype.card V) 1) := by
  intro X Y s i hi h
  have hr (v : V) (_ : v ∈ univ) (j : C) (_ : j ∈ s) :
      -(1 : ℤ) ≤ difference X Y v j ∧ difference X Y v j ≤ 1 := by
    unfold difference
    split <;> split <;> decide
  have hz (v : V) (_ : v ∈ univ) : ∑ j ∈ s, difference X Y v j = 0 := by
    rw [sum_difference, h v, sub_self]
  obtain ⟨b, hb, hib, hc, he⟩ := vector_block univ (difference X Y) s i 1 hi hr hz
  refine ⟨b, hb, hib, by simpa using hc, ?_⟩
  intro v
  have heq := he v (mem_univ _)
  rw [sum_difference] at heq
  omega

end ColourPatch
