import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite simple graph and its first-step inequalities for directed hitting times. -/
noncomputable section
namespace WalkExtrema
open Finset

/-- Vertex set and neighbor sets of a finite simple undirected graph.
The ambient type need not be finite. -/
structure Graph (α : Type*) where
  V : Finset α
  N : α → Finset α
  sub : ∀ x, N x ⊆ V
  flip : ∀ {x z}, z ∈ N x → x ∈ N z
  loop : ∀ x, x ∉ N x

namespace Graph
variable {α : Type*} [DecidableEq α] (G : Graph α)

/-- Every nonempty set disjoint from the target has an edge leaving it. -/
def Reaches (y : α) : Prop :=
  ∀ S ⊆ G.V, S.Nonempty → y ∉ S → ∃ z ∈ S, ∃ w ∈ G.N z, w ∉ S

def D (x : α) : ℕ := (G.N x).card

/-- Directed edge count from one set to another. -/
def edges (S T : Finset α) : ℕ := ∑ x ∈ S, (G.N x ∩ T).card

/-- Twice the number of edges in the induced graph. -/
def mass (S : Finset α) : ℕ := G.edges S S

/-- First-step equation after multiplication by the vertex degree. -/
def drift (h : α → ℝ) (x : α) : ℝ := ∑ z ∈ G.N x, (h x - h z - 1)

def Below (y : α) (h : α → ℝ) : Prop :=
  h y = 0 ∧ ∀ x ∈ G.V, x ≠ y → G.drift h x ≤ 0

def Solution (y : α) (h : α → ℝ) : Prop :=
  h y = 0 ∧ ∀ x ∈ G.V, x ≠ y → G.drift h x = 0

omit [DecidableEq α] in
lemma Solution.below {G : Graph α} {h : α → ℝ} {y : α} (e : G.Solution y h) :
    G.Below y h := ⟨e.1, fun x hx hxy => le_of_eq (e.2 x hx hxy)⟩

omit [DecidableEq α] in
lemma adj_ne {x z : α} (hz : z ∈ G.N x) : x ≠ z := by
  rintro rfl
  exact G.loop x hz

omit [DecidableEq α] in
lemma mem_of_adj {x z : α} (hz : z ∈ G.N x) : x ∈ G.V :=
  G.sub z (G.flip hz)

lemma edges_comm (S T : Finset α) : G.edges S T = G.edges T S := by
  have aux (A B : Finset α) :
      G.edges A B = ∑ x ∈ A, ∑ z ∈ B, if z ∈ G.N x then 1 else 0 := by
    apply sum_congr rfl
    intro x _
    rw [← sum_filter, show B.filter (· ∈ G.N x) = G.N x ∩ B by
      ext i
      simp [and_comm]]
    simp
  rw [aux, aux, sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  simp only [show z ∈ G.N x ↔ x ∈ G.N z from ⟨G.flip, G.flip⟩]

lemma edges_add {S T : Finset α} (hd : Disjoint S T) (U : Finset α) :
    G.edges (S ∪ T) U = G.edges S U + G.edges T U := by
  exact sum_union hd

lemma edges_add_right {S T : Finset α} (hd : Disjoint S T) (U : Finset α) :
    G.edges U (S ∪ T) = G.edges U S + G.edges U T := by
  rw [G.edges_comm, G.edges_add hd, G.edges_comm S U, G.edges_comm T U]

lemma mass_union {S T : Finset α} (hd : Disjoint S T) :
    G.mass (S ∪ T) = G.mass S + G.mass T + 2 * G.edges S T := by
  unfold mass
  rw [G.edges_add hd, G.edges_add_right hd, G.edges_add_right hd, G.edges_comm T S]
  omega

lemma mass_all : G.mass G.V = ∑ x ∈ G.V, G.D x := by
  unfold mass edges D
  exact sum_congr rfl fun x _ => by rw [inter_eq_left.mpr (G.sub x)]

lemma mass_cap (S : Finset α) : G.mass S + S.card ≤ S.card * S.card := by
  have hl : G.mass S + S.card = ∑ x ∈ S, ((G.N x ∩ S).card + 1) := by
    simp [mass, edges, sum_add_distrib]
  rw [hl]
  calc
    _ ≤ ∑ _x ∈ S, S.card := by
      apply sum_le_sum
      intro x hx
      have hh : insert x (G.N x ∩ S) ⊆ S :=
        insert_subset hx inter_subset_right
      simpa [card_insert_of_notMem, G.loop x] using card_le_card hh
    _ = _ := by simp

omit [DecidableEq α] in
lemma drift_expand (h : α → ℝ) (x : α) :
    G.drift h x = (G.D x : ℝ) * (h x - 1) - ∑ z ∈ G.N x, h z := by
  unfold drift D
  simp_rw [show ∀ z, h x - h z - 1 = h x - 1 - h z from fun z => by ring]
  rw [sum_sub_distrib]
  simp [mul_sub]

omit [DecidableEq α] in
lemma drift_shift (h : α → ℝ) (c : ℝ) (x : α) :
    G.drift (fun z => h z - c) x = G.drift h x := by
  apply sum_congr rfl
  intro z _
  ring

lemma exchange (S : Finset α) (f : α → α → ℝ) :
    ∑ x ∈ S, ∑ z ∈ G.N x ∩ S, f x z =
      ∑ z ∈ S, ∑ x ∈ G.N z ∩ S, f x z := by
  have aux (g : α → α → ℝ) :
      ∑ x ∈ S, ∑ z ∈ G.N x ∩ S, g x z =
      ∑ x ∈ S, ∑ z ∈ S, if z ∈ G.N x then g x z else 0 := by
    apply sum_congr rfl
    intro x _
    rw [← sum_filter, show S.filter (· ∈ G.N x) = G.N x ∩ S by
      ext i
      simp [and_comm]]
  rw [aux f, aux (fun z x => f x z), sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  simp only [show z ∈ G.N x ↔ x ∈ G.N z from ⟨G.flip, G.flip⟩]

lemma drift_cut (S : Finset α) (h : α → ℝ) :
    ∑ x ∈ S, G.drift h x =
      (∑ x ∈ S, ∑ z ∈ G.N x \ S, (h x - h z - 1)) - (G.mass S : ℝ) := by
  have hc : (G.mass S : ℝ) = ∑ x ∈ S, ∑ _z ∈ G.N x ∩ S, (1 : ℝ) := by
    simp [mass, edges]
  have hc' : (∑ x ∈ S, ∑ z ∈ G.N x ∩ S, (h x - h z - 1)) = -(G.mass S : ℝ) := by
    simp only [sum_sub_distrib]
    rw [G.exchange S (fun x _ => h x), hc]
    ring
  have split (x : α) : G.drift h x =
      (∑ z ∈ G.N x ∩ S, (h x - h z - 1)) +
      (∑ z ∈ G.N x \ S, (h x - h z - 1)) := by
    unfold drift
    rw [← sum_union (disjoint_iff_ne.mpr (by
      intro a ha b hb hab
      exact (mem_sdiff.mp hb).2 (hab ▸ (mem_inter.mp ha).2)))]
    congr 1
    ext z
    simp
    tauto
  simp_rw [split]
  rw [sum_add_distrib, hc']
  ring

lemma drift_all (h : α → ℝ) :
    ∑ x ∈ G.V, G.drift h x = -(G.mass G.V : ℝ) := by
  rw [G.drift_cut]
  have zero : (∑ x ∈ G.V, ∑ z ∈ G.N x \ G.V, (h x - h z - 1)) = 0 := by
    apply sum_eq_zero
    intro x _
    rw [sdiff_eq_empty_iff_subset.mpr (G.sub x), sum_empty]
  rw [zero, zero_sub]

lemma target_identity {h : α → ℝ} {y : α} (hy : y ∈ G.V) (hz : h y = 0) :
    (∑ z ∈ G.N y, h z) + (G.D y : ℝ) =
      (G.mass G.V : ℝ) + ∑ x ∈ G.V.erase y, G.drift h x := by
  have a := G.drift_all h
  rw [← add_sum_erase _ _ hy, G.drift_expand h y, hz] at a
  linarith

lemma target_sum {h : α → ℝ} {y : α} (hy : y ∈ G.V) (e : G.Solution y h) :
    (∑ z ∈ G.N y, h z) + (G.D y : ℝ) = (G.mass G.V : ℝ) := by
  rw [G.target_identity hy e.1, sum_eq_zero, add_zero]
  intro x hx
  exact e.2 x (mem_erase.mp hx).2 (mem_erase.mp hx).1

lemma target_le {h : α → ℝ} {y : α} (hy : y ∈ G.V) (e : G.Below y h) :
    (∑ z ∈ G.N y, h z) + (G.D y : ℝ) ≤ (G.mass G.V : ℝ) := by
  rw [G.target_identity hy e.1]
  apply add_le_of_nonpos_right
  apply sum_nonpos
  intro x hx
  exact e.2 x (mem_erase.mp hx).2 (mem_erase.mp hx).1

end Graph
end WalkExtrema
