import CubeLayerCount
import CubeLayerIncidence

/-! Dimension-five specializations and a dimension-four boundary example. -/

namespace CubeLayer

open Finset

theorem five_impossible {E : Edges 5 (Fin 4)} {R : LayerMarks 5 (Fin 4)}
    {T : Targets 5} (hs : Shape (marked R) T) (hp : Pairs R T)
    (hu : EdgeUnique E) (hf : FaceUnique E) (hforce : Forces E R) : False :=
  no_configuration (by decide) hs hp hu hf hforce

theorem five_full_impossible {E : Edges 5 (Fin 4)} {R : LayerMarks 5 (Fin 4)}
    {T : Targets 5} {x : Vertex 5} (hs : Shape (marked R) T) (hp : Pairs R T)
    (hu : EdgeUnique E) (hf : FaceUnique E) (hforce : Forces E R)
    (hx : Full (marked R) x) : False :=
  obstruction_at_full (by decide) hs hp hu hf hforce hx

theorem five_uniform_impossible {E : Edges 5 (Fin 4)} {R : LayerMarks 5 (Fin 4)}
    {T : Targets 5} {x : Vertex 5} {c : Fin 4} (hs : Shape (marked R) T) (hp : Pairs R T)
    (hu : EdgeUnique E) (hf : FaceUnique E) (hforce : Forces E R)
    (he : Uniform E x c) : False :=
  obstruction (by decide) hs hp hu hf hforce he

theorem five_two_ordinary (j k l : Fin 5) (hjl : j ≠ l) (hkj : k ≠ j) (hkl : k ≠ l) :
    ¬ (ordinary (some k) {j, l}).card ≤ 1 := by
  intro h
  have hm := ((ordinary_small_iff k _).mp h).2 (card_pair hjl)
  simp [hkj, hkl] at hm

/-- At dimension five the uncolored parity hypotheses do have a model. -/
theorem five_parity_model (x : Vertex 5) :
    ∃ M : Marks 5, Shape M (fun _ _ => none) ∧
      MarkBound M (fun _ _ => none) ∧ Full M x := by
  let M : Marks 5 := fun y => if parity y = parity x then univ else ∅
  refine ⟨M, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i b _
    refine ⟨parity x, Nat.mod_lt _ (by decide), ?_⟩
    intro y _
    by_cases e : parity y = parity x <;> simp [M, e]
  · intro i b k h
    contradiction
  · intro y i hi
    by_cases e : parity y = parity x
    · simp [M, e] at hi
    simp [ordinary, M, e]
  intro i
  simp [M]

def bits4 (a b c d : Bool) : Vertex 4 := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem four_parity (x : Vertex 4) :
    parity x = 0 ↔ (x 0 = x 2 ↔ x 1 = x 3) := by
  have e : bits4 (x 0) (x 1) (x 2) (x 3) = x := by
    funext i
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  have h : ∀ a b c d : Bool, parity (bits4 a b c d) = 0 ↔ (a = c ↔ b = d) := by
    decide
  simpa only [e] using h (x 0) (x 1) (x 2) (x 3)

/-- Layers 0 and 1 mark even parity. Layers 2 and 3 compare their fixed bit
with bits 0 and 1 respectively. -/
def four_targets : Targets 4 := fun i _ =>
  if i = 2 then some 0 else if i = 3 then some 1 else none

def four_marks : Marks 4 := fun x =>
  if x 0 = x 2 then (if x 1 = x 3 then univ else {2})
  else (if x 1 = x 3 then {3} else {0, 1})

theorem four_shape : Shape four_marks four_targets := by
  constructor
  · intro i b ht
    have h : i = 0 ∨ i = 1 := by
      have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases e with rfl | rfl | rfl | rfl <;> simp [four_targets] at ht ⊢
    refine ⟨0, by decide, ?_⟩
    intro x _
    rw [four_parity]
    rcases h with rfl | rfl <;> by_cases a : x 0 = x 2 <;>
      by_cases d : x 1 = x 3 <;> simp [four_marks, a, d]
  intro i b k ht
  have h : (i = 2 ∧ k = 0) ∨ (i = 3 ∧ k = 1) := by
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases e with rfl | rfl | rfl | rfl <;> simp [four_targets] at ht ⊢ <;> exact ht.symm
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by decide, b, ?_⟩
    intro x hx
    rw [← hx]
    by_cases a : x 0 = x 2 <;> by_cases d : x 1 = x 3 <;> simp [four_marks, a, d]
  refine ⟨by decide, b, ?_⟩
  intro x hx
  rw [← hx]
  by_cases a : x 0 = x 2 <;> by_cases d : x 1 = x 3 <;> simp [four_marks, a, d]

theorem four_bound : MarkBound four_marks four_targets := by
  intro x
  by_cases a : x 0 = x 2 <;> by_cases d : x 1 = x 3 <;>
    simp only [four_marks, four_targets, a, d, ite_true, ite_false] <;> decide

/-- The conclusion about all layers through a full vertex fails in dimension
four for the exact shape and mark-count hypotheses alone. -/
theorem four_counterexample :
    ∃ (M : Marks 4) (T : Targets 4) (x : Vertex 4), Shape M T ∧ MarkBound M T ∧
      Full M x ∧ ∃ i, T i (x i) ≠ none := by
  refine ⟨four_marks, four_targets, fun _ => false, four_shape, four_bound, ?_, 2, by decide⟩
  intro i
  simp [four_marks]

end CubeLayer

#print axioms CubeLayer.five_impossible
#print axioms CubeLayer.five_full_impossible
#print axioms CubeLayer.five_uniform_impossible
#print axioms CubeLayer.five_two_ordinary
#print axioms CubeLayer.five_parity_model
#print axioms CubeLayer.bits4
#print axioms CubeLayer.four_parity
#print axioms CubeLayer.four_targets
#print axioms CubeLayer.four_marks
#print axioms CubeLayer.four_shape
#print axioms CubeLayer.four_bound
#print axioms CubeLayer.four_counterexample
