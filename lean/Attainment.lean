import Dimension
import Partial
import Outer

open Finset
namespace TernaryWitness

/-- The candidate triple count for a prescribed scale. -/
def proposed (l s t : ℕ) : ℕ :=
  let r := t % (3*l)
  s * (t-r) + r^2 - (3*l-s) * correction l r

/-- Includes the empty shift set and the singleton shift set. -/
def target (s t : ℕ) : ℕ :=
  if s ≤ 1 then s*t else proposed (3 ^ exponent s) s t

variable (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V]

/-- The additive form also certifies that the final subtraction in ℕ is exact. -/
theorem attain_balance {d l s t : ℕ} (hl : l = 3^d)
    (hs : l < s) (hs' : s ≤ 3*l) (hsV : s ≤ Fintype.card V) (ht : t ≤ Fintype.card V) :
    let r := t % (3*l)
    ∃ A B : Finset V, A.card = s ∧ B.card = t ∧
      triples A B + (3*l-s)*correction l r = s*(t-r) + r^2 := by
  obtain ⟨k, ⟨e⟩⟩ := coordinates V (d := d) (by omega)
  have hj : Fintype.card (Block d) = l := (block_card d).trans hl.symm
  have hh : Fintype.card (ZMod 3 × Block d) = 3*l := by
    rw [Fintype.card_prod, hj, ZMod.card]
  have hc : Fintype.card V = Fintype.card (Block k) * (3*l) := by
    rw [← Fintype.card_congr e.toEquiv, Fintype.card_prod, hh]
  have hp : 0 < 3*l := by rw [← hh]; exact Fintype.card_pos
  let r := t % (3*l)
  change ∃ A B : Finset V, A.card = s ∧ B.card = t ∧
    triples A B + (3*l-s)*correction l r = s*(t-r) + r^2
  rcases ht.eq_or_lt with he | hlt
  · have hr : r = 0 := by unfold r; rw [he, hc, Nat.mul_mod_left]
    obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := s)
      (by rw [card_univ]; exact hsV)
    refine ⟨A, univ, hA, card_univ.trans he.symm, ?_⟩
    simp [hr, triples, nB, correction, hA, he]
  have hq : t / (3*l) < Fintype.card (Block k) :=
    (Nat.div_lt_iff_lt_mul hp).mpr (hlt.trans_eq hc)
  obtain ⟨A, R, ha, hr, hinner⟩ :=
    inner (Block d) hj hs.le hs' (r := r) (Nat.mod_lt _ hp).le
  obtain ⟨C, B, hC, hB, houter⟩ := outer (Block k) A R hq
  have hdiv : t / (3*l) * (3*l) + r = t := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div _ _
  have hsub : t / (3*l) * (3*l) = t-r := by omega
  refine ⟨C.map e.toAddEquiv.toEquiv.toEmbedding, B.map e.toAddEquiv.toEquiv.toEmbedding,
    (card_map _).trans (hC.trans ha), ?_, ?_⟩
  · rw [card_map, hB, hh, hr, hdiv]
  · rw [transport e.toAddEquiv C B, houter, ha, hh, hsub, Nat.add_assoc, hinner]

theorem attain_scale {d l s t : ℕ} (hl : l = 3^d)
    (hs : l < s) (hs' : s ≤ 3*l) (hsV : s ≤ Fintype.card V) (ht : t ≤ Fintype.card V) :
    ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ triples A B = proposed l s t := by
  obtain ⟨A, B, ha, hb, h⟩ := attain_balance V hl hs hs' hsV ht
  refine ⟨A, B, ha, hb, ?_⟩
  unfold proposed
  dsimp only at h ⊢
  rw [← h, Nat.add_sub_cancel]

theorem attain {s t : ℕ} (hs : s ≤ Fintype.card V) (ht : t ≤ Fintype.card V) :
    ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ triples A B = target s t := by
  by_cases h : s ≤ 1
  · obtain ⟨B, _, hb⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := t)
      (by rw [card_univ]; exact ht)
    rw [target, ite_eq_left h]
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact ⟨∅, B, card_empty, hb, by simp [triples]⟩
    · exact ⟨{0}, B, card_singleton _, hb, by simp [triples, nB, hb]⟩
  rw [target, ite_eq_right h]
  obtain ⟨lo, hi⟩ := scale (s := s) (by omega)
  exact attain_scale V rfl lo hi hs ht

end TernaryWitness
