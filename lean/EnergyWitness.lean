import EnergyBase
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Graph parameters of the 40-vertex counterexample to N2b. -/

namespace Energy

open Finset SimpleGraph

theorem card_V : Fintype.card V = 40 := by
  simp [V, Fintype.card_prod]

/-- Choose an intermediate coordinate distinct from both endpoints. -/
private lemma spare (i : Fin 4) : ∃ j : Fin 4, 0 ≠ j ∧ j ≠ i := by
  by_cases h : i = 1
  · subst i
    exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, Ne.symm h⟩

private lemma reach_clique (a : Fin 3) :
    graph.Reachable (.inl (0, 0)) (.inr (a, 0)) := by
  by_cases ha : a = 1
  · subst a
    have h₀ : graph.Adj (.inl (0, 0)) (.inr (0, 0)) := by decide
    have h₁ : graph.Adj (.inr (0, 0)) (.inr (1, 0)) := by decide
    exact h₀.reachable.trans h₁.reachable
  · exact Adj.reachable ⟨rfl, rfl, ha⟩

theorem connected : graph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl (0, 0), ?_⟩
  rintro (⟨i, j⟩ | ⟨a, k⟩)
  · obtain ⟨u, hu, hi⟩ := spare i
    obtain ⟨v, hv, hj⟩ := spare j
    have h : graph.Adj (.inl (0, 0)) (.inl (u, v)) := ⟨hu, hv⟩
    exact h.reachable.trans (Adj.reachable ⟨hi, hj⟩)
  · by_cases hk : k = 0
    · subst k
      exact reach_clique a
    · exact (reach_clique a).trans (Adj.reachable (.inl ⟨rfl, Ne.symm hk⟩))

/-- Each residue of the coordinate sum modulo four gives a clique of
grid cells. Together with the three copies of K₈ these partition V. -/
private def part : V → Fin 4 ⊕ Fin 3
  | .inl (i, j) => .inl (i + j)
  | .inr (a, _) => .inr a

private lemma adj_of_same_part {x y : V} (hne : x ≠ y) (h : part x = part y) :
    graph.Adj x y := by
  rcases x with ⟨i, j⟩ | ⟨a, k⟩ <;> rcases y with ⟨u, v⟩ | ⟨b, l⟩ <;>
    simp only [part, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · change i ≠ u ∧ j ≠ v
    constructor
    · intro e
      subst u
      exact hne (by rw [add_left_cancel h])
    · intro e
      subst v
      exact hne (by rw [add_right_cancel h])
  · subst b
    exact Or.inl ⟨rfl, fun e => hne (by rw [show k = l from e])⟩

theorem indep_le {s : Finset V} (hs : graph.IsIndepSet (s : Set V)) : s.card ≤ 7 := by
  have hinj : Set.InjOn part (s : Set V) := by
    intro x hx y hy h
    by_contra hne
    exact hs hx hy hne (adj_of_same_part hne h)
  rw [← card_image_of_injOn hinj]
  simpa using (s.image part).card_le_univ

/-- Row 1 and vertex 1 of each clique avoid every cycle endpoint. -/
def pick : Fin 4 ⊕ Fin 3 → V
  | .inl j => .inl (1, j)
  | .inr a => .inr (a, 1)

private lemma pick_inj : Function.Injective pick := by
  rintro (j | a) (k | b) <;> simp [pick]

theorem seven_independent : graph.IsNIndepSet 7 (univ.image pick) := by
  constructor
  · intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    cases i <;> cases j <;> simp [pick, graph, adj] at hne ⊢
  · rw [card_image_of_injective _ pick_inj]
    simp

theorem indepNum_eq : graph.indepNum = 7 := by
  apply Nat.le_antisymm
  · obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := graph)
    rw [← hs.card_eq]
    exact indep_le hs.isIndepSet
  · rw [← seven_independent.card_eq]
    exact seven_independent.isIndepSet.card_le_indepNum

private lemma outer (a : Fin 3) : a ≠ 1 ↔ a = 0 ∨ a = 2 := by
  revert a
  decide

theorem degree_grid (x : Fin 4 × Fin 4) :
    graph.degree (.inl x) = 9 + if x = (0, 0) then 2 else 0 := by
  let cells := (univ.erase x.1) ×ˢ (univ.erase x.2)
  let ends : Finset (Fin 3 × Fin 8) := {(0, 0), (2, 0)}
  have h : graph.neighborFinset (.inl x) =
      cells.disjSum (if x = (0, 0) then ends else ∅) := by
    ext (y | ⟨a, k⟩) <;> rw [mem_neighborFinset]
    · simp [graph, adj, cells, ne_comm]
    · by_cases hx : x = (0, 0)
      · simp [graph, adj, hx, ends, outer]
        grind
      · simp [graph, adj, hx]
  rw [← card_neighborFinset_eq_degree, h, card_disjSum]
  split <;> simp [cells, ends, card_product, card_erase_of_mem]

/-- The two cycle neighbors of the chosen vertex in clique a. -/
private def links (a : Fin 3) : Finset V :=
  if a = 1 then {.inr (0, 0), .inr (2, 0)}
  else {.inl (0, 0), .inr (1, 0)}

private lemma links_card (a : Fin 3) : (links a).card = 2 := by
  unfold links
  split <;> simp

private lemma links_grid (a : Fin 3) (x : Fin 4 × Fin 4) :
    Sum.inl x ∈ links a ↔ x = (0, 0) ∧ a ≠ 1 := by
  by_cases h : a = 1 <;> simp [links, h]

private lemma links_clique (a b : Fin 3) (j : Fin 8) :
    Sum.inr (b, j) ∈ links a ↔
      j = 0 ∧ ((a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1)) := by
  by_cases h : a = 1
  · simp [links, h, outer]
    grind
  · simp [links, h, and_comm]

theorem degree_clique (a : Fin 3) (k : Fin 8) :
    graph.degree (.inr (a, k)) = 7 + if k = 0 then 2 else 0 := by
  let inside : Finset V := (∅ : Finset (Fin 4 × Fin 4)).disjSum ({a} ×ˢ univ.erase k)
  let outside := if k = 0 then links a else ∅
  have h : graph.neighborFinset (.inr (a, k)) = inside ∪ outside := by
    ext (x | ⟨b, j⟩) <;> rw [mem_neighborFinset]
    · by_cases hk : k = 0 <;>
        simp [graph, adj, inside, outside, hk, links_grid]
    · simp only [mem_union, inside, inr_mem_disjSum, mem_product, mem_singleton,
        mem_erase, mem_univ, and_true]
      by_cases hk : k = 0 <;> simp [graph, adj, outside, hk, links_clique, eq_comm]
  have hd : Disjoint inside outside := by
    rw [Finset.disjoint_left]
    rintro (x | ⟨b, j⟩) hx
    · simp [inside] at hx
    · simp only [inside, inr_mem_disjSum, mem_product, mem_singleton] at hx
      obtain ⟨rfl, _⟩ := hx
      by_cases hk : k = 0 <;> simp [outside, hk, links_clique]
  rw [← card_neighborFinset_eq_degree, h, card_union_of_disjoint hd]
  unfold outside
  split <;> simp [inside, card_erase_of_mem, links_card]

theorem card_edges : graph.edgeFinset.card = 160 := by
  have h := graph.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type (fun x : Fin 3 × Fin 8 =>
    graph.degree (.inr x))] at h
  simp only [degree_grid, degree_clique, sum_add_distrib, Fintype.sum_ite_eq',
    sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h
  omega

end Energy

#print axioms Energy.card_V
#print axioms Energy.connected
#print axioms Energy.indep_le
#print axioms Energy.pick
#print axioms Energy.seven_independent
#print axioms Energy.indepNum_eq
#print axioms Energy.degree_grid
#print axioms Energy.degree_clique
#print axioms Energy.card_edges
