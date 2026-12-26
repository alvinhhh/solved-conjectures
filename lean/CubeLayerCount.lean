import CubeLayerPairs
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A double count removes the need to exhibit a global center. -/

namespace CubeLayer

open Finset

variable {n : ℕ} {M : Marks n} {T : Targets n}

/-- For a fixed index, flip its target on coordinate sides and any other
index on parity sides. The fixed bit is unchanged, so this is an involution. -/
theorem column_involution (hn : 5 ≤ n) (hs : Shape M T) (i : Fin n) :
    ∃ f : Vertex n → Vertex n, Function.Involutive f ∧
      ∀ y : Vertex n, i ∈ M (f y) ↔ i ∉ M y := by
  obtain ⟨j, hj, _, _, _⟩ := outside_four hn i i i i
  let a := fun b => (T i b).getD j
  let f := fun y : Vertex n => flip y (a (y i))
  have fixed (y : Vertex n) : f y i = y i := by
    apply flip_other
    cases ht : T i (y i) with
    | none => simpa [a, ht] using hj.symm
    | some k => simpa [a, ht] using (hs.2 _ _ _ ht).1.symm
  refine ⟨f, ?_, ?_⟩
  · intro y
    change flip (f y) (a (f y i)) = y
    rw [fixed]
    exact flip_twice _ _
  intro y
  cases ht : T i (y i) with
  | none =>
    obtain ⟨p, hp, h⟩ := hs.1 _ _ ht
    rw [h _ (fixed y), h _ rfl]
    have hne : parity (f y) ≠ parity y := parity_flip y _
    unfold parity at *
    omega
  | some k =>
    obtain ⟨_, v, h⟩ := hs.2 _ _ _ ht
    have eq : a (y i) = k := by simp [a, ht]
    have hf : f y k = !(y k) := by unfold f; rw [eq, flip_self]
    rw [h _ (fixed y), h _ rfl, hf]
    cases y k <;> cases v <;> decide

theorem half_column (hn : 5 ≤ n) (hs : Shape M T) (i : Fin n) :
    (univ.filter fun y : Vertex n => i ∈ M y).card +
      (univ.filter fun y : Vertex n => i ∈ M y).card = Fintype.card (Vertex n) := by
  obtain ⟨f, inv, swap⟩ := column_involution hn hs i
  have eq : (univ.filter fun y : Vertex n => i ∈ M y).card =
      (univ.filter fun y : Vertex n => i ∉ M y).card := by
    refine card_nbij' f f ?_ ?_ (fun y _ => inv y) (fun y _ => inv y)
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _, fun hm => (swap y).mp hm (mem_filter.mp hy).2⟩
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, (swap y).mpr (mem_filter.mp hy).2⟩
  have split := card_filter_add_card_filter_not (s := univ) (fun y : Vertex n => i ∈ M y)
  rw [← eq, card_univ] at split
  exact split

theorem count_by_index (M : Marks n) :
    (∑ y : Vertex n, (M y).card) =
      ∑ i : Fin n, (univ.filter fun y : Vertex n => i ∈ M y).card := by
  calc
    _ = ∑ y : Vertex n, ∑ i : Fin n, if i ∈ M y then 1 else 0 := by
      apply sum_congr rfl
      intro y _
      rw [← sum_filter, ← card_eq_sum_ones]
      have h : (univ.filter fun i => i ∈ M y) = M y := by ext i; simp
      rw [h]
    _ = ∑ i : Fin n, ∑ y : Vertex n, if i ∈ M y then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, ← card_eq_sum_ones]

theorem twice_total (hn : 5 ≤ n) (hs : Shape M T) :
    (∑ y : Vertex n, (M y).card) + (∑ y : Vertex n, (M y).card) =
      n * Fintype.card (Vertex n) := by
  rw [count_by_index, ← sum_add_distrib, sum_const_nat (fun i _ => half_column hn hs i),
    card_univ, Fintype.card_fin]

/-- The average mark count is `n / 2`. If every vertex misses a mark,
every vertex has at most two marks, which is impossible for `n ≥ 5`. -/
theorem exists_full (hn : 5 ≤ n) (hs : Shape M T) (hb : MarkBound M T) :
    ∃ x, Full M x := by
  by_contra h
  have small (y : Vertex n) : (M y).card ≤ 2 := by
    have missed : ¬ ∀ i, i ∈ M y := fun hy => h ⟨y, hy⟩
    obtain ⟨i, hi⟩ := not_forall.mp missed
    exact at_most_two hb hi
  have bound (s : Finset (Vertex n)) : (∑ y ∈ s, (M y).card) ≤ s.card * 2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert y s hy ih =>
      rw [sum_insert hy, card_insert_of_notMem hy]
      have hsmall := small y
      omega
  have h₁ := bound univ
  rw [card_univ] at h₁
  have h₂ := twice_total hn hs
  have h₃ := Nat.mul_le_mul_right (Fintype.card (Vertex n)) hn
  have hp : 0 < Fintype.card (Vertex n) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  omega

theorem forced_global_parity (hn : 5 ≤ n) (hs : Shape M T) (hb : MarkBound M T) :
    (∀ i b, T i b = none) ∧
    ∃ p : ℕ, p < 2 ∧ ∀ y i, i ∈ M y ↔ parity y = p := by
  obtain ⟨x, hx⟩ := exists_full hn hs hb
  exact ⟨all_parity hn hs hb hx, parity x, Nat.mod_lt _ (by decide), global_parity hn hs hb hx⟩

/-- Colored obstruction without a supplied full vertex or global center. -/
theorem no_configuration {C : Type*} {E : Edges n C} {R : LayerMarks n C}
    (hn : 5 ≤ n) (hs : Shape (marked R) T) (hp : Pairs R T)
    (hu : EdgeUnique E) (hf : FaceUnique E) (hforce : Forces E R) : False := by
  have hb := mark_bound hu hforce (degrees_of_pairs hn hs hp hf hforce)
  obtain ⟨x, hx⟩ := exists_full hn hs hb
  exact opposite_layer_contradiction hn hs hb (agree_of_forces hu hforce)
    (pairs_antipodal hp) (pairs_separated hs hp) hx

end CubeLayer

#print axioms CubeLayer.column_involution
#print axioms CubeLayer.half_column
#print axioms CubeLayer.count_by_index
#print axioms CubeLayer.twice_total
#print axioms CubeLayer.exists_full
#print axioms CubeLayer.forced_global_parity
#print axioms CubeLayer.no_configuration
