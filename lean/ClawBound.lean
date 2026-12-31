import ClawCount
import ClawBranch

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace ClawStars
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : Graph V} {K : Family V} {w : V → ℕ}
variable {A : Finset V} {n d k : ℕ}

theorem First.cover (p : First G w K A) (cl : G.ClawFree) (closed : DownClosed K) :
    Cover K A (G.doubles A ∪ G.singles A) := by
  intro X hx ax v vx
  by_cases va : v ∈ A
  · exact mem_union_left _ va
  have pos : 0 < #(G.contacts v A) := by
    by_contra! h
    have ind : G.Independent (insert v A) := by
      apply p.ind.extend
      intro z za zv
      exact h.not_gt (card_pos.mpr ⟨z,Graph.mem_contacts.mpr ⟨za,zv⟩⟩)
    have b : Better w A (insert v A) :=
      Or.inl (by rw [card_insert_of_notMem va]; omega)
    exact p.exclude ind b (closed X hx _ (insert_subset vx ax))
  have cap := cl.cap p.ind v
  exact mem_union_right _ (mem_union.mpr (by
    rw [Graph.mem_doubles,Graph.mem_singles]
    omega))

theorem First.narrow (p : First G w K A) (cl : G.ClawFree) (o : Ordered G w K) :
    Narrow K A (G.doubles A) := by
  intro X ax bad
  obtain ⟨F,m⟩ := Graph.minimalChange_exists (o A p.mem p.ind X bad)
  refine ⟨F,m.sub,p.exclude m.independent m.improves,?_⟩
  have h := m.dense p.ind ax
  have j := cl.deficit p.ind (F \ A)
  have sub : F \ (A ∪ G.doubles A) ⊆ (F \ A) \ G.doubles A := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,fun y ↦ b (mem_union_left _ y)⟩,
      fun y ↦ b (mem_union_right _ y)⟩
  exact (card_le_card sub).trans (by omega)

theorem ordered_collapses (cl : G.ClawFree) (inj : Function.Injective w)
    (closed : DownClosed K) (o : Ordered G w K)
    (cost : ∀ A ∈ K, G.Independent A → #A + (∑ a ∈ A, #(G.N a)) / 2 ≤ d) :
    Collapses d K := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    rcases eq_empty_or_nonempty K with rfl|ne
    · exact .empty
    obtain ⟨A,p⟩ := first_exists inj closed ne G
    have fee := cost _ p.mem p.ind
    have b := G.budget A
    have peel : Peel K A d :=
      peel_bound closed (p.cover cl closed) (p.narrow cl o) (by omega)
    have ss : removeStar K A ⊂ K :=
      ⟨filter_subset _ _,fun e ↦ (mem_removeStar.mp (e p.mem)).2 Subset.rfl⟩
    exact peel (ih _ ss (closed.remove A) (o.drop p)
      (fun T t i ↦ cost T (mem_removeStar.mp t).1 i))

/-- The local bound holds with any uniform majorant of the independent-set costs. -/
theorem degree_sum_bound (cl : G.ClawFree) (n d : ℕ)
    (cost : ∀ A : Finset V, G.Independent A → #A < n →
      #A + (∑ a ∈ A, #(G.N a)) / 2 ≤ d) :
    Collapses d (G.complex n) := by
  let w := fun x : V ↦ (Fintype.equivFin V x).val
  have inj : Function.Injective w :=
    fun _ _ h ↦ (Fintype.equivFin V).injective (Fin.ext h)
  exact ordered_collapses cl inj (complex_closed G n) (complex_ordered G w n)
    (fun A h i ↦ cost A i (ind_lt h i))

theorem claw_free_bound (cl : G.ClawFree) (deg : G.Bounded k) (n : ℕ) :
    Collapses (n - 1 + (n - 1) * k / 2) (G.complex n) := by
  refine degree_sum_bound cl n _ fun A _ h ↦ ?_
  have q : #A ≤ n - 1 := by omega
  have bound : (∑ a ∈ A, #(G.N a)) ≤ (n - 1) * k := by
    calc
      _ ≤ ∑ _ ∈ A, k := sum_le_sum (fun a _ ↦ deg a)
      _ = #A * k := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right k q
  omega

theorem claw_free_even (cl : G.ClawFree) (deg : G.Bounded (2 * k)) (n : ℕ) :
    Collapses ((k + 1) * (n - 1)) (G.complex n) := by
  have e : n - 1 + (n - 1) * (2 * k) / 2 = (k + 1) * (n - 1) := by
    rw [Nat.mul_comm 2 k,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 2),
      Nat.add_mul,one_mul,Nat.mul_comm k (n - 1),Nat.add_comm]
  rw [← e]
  exact claw_free_bound cl deg n

end ClawStars
end
