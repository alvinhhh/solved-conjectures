import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.Abel

/-! Directed labels on the visible graph, and realizations by distinct,
nonzero, inverse-closed translations of a finite abelian group. -/

namespace TightCayley

variable {V D : Type}

/-- Every directed edge has one label. At a fixed tail a label has at
most one target. Reversal has a prescribed involution, possibly with fixed points. -/
structure Pattern (V D : Type) where
  rev : D → D
  flip : Function.Involutive rev
  arc : V → D → V → Prop
  reverse : ∀ {x s y}, arc x s y → arc y (rev s) x
  out : ∀ {x s y z}, arc x s y → arc x s z → y = z
  unique : ∀ {x s t y}, arc x s y → arc x t y → s = t
  simple : ∀ {x s}, ¬arc x s x

namespace Pattern

variable (P : Pattern V D)

def Connected : Prop :=
  ∀ (x : V) (C : V → Prop), C x →
    (∀ {u s v}, C u → P.arc u s v → C v) → ∀ y, C y

def Used (x : V) (s : D) : Prop := ∃ y, P.arc x s y

open scoped Classical in
noncomputable def directions [Fintype D] (x : V) : Finset D :=
  Finset.univ.filter (P.Used x)

@[simp] theorem mem_directions [Fintype D] (x : V) (s : D) :
    s ∈ P.directions x ↔ P.Used x s := by
  classical
  simp [directions]

def Regular [Fintype D] (k : ℕ) : Prop := ∀ x, (P.directions x).card = k

/-- The group label of a visible vertex and the group value of each direction. -/
structure Layout (H : Type) [AddCommGroup H] where
  pos : V → H
  dir : D → H
  pos_inj : Function.Injective pos
  dir_inj : Function.Injective dir
  dir_ne : ∀ s, dir s ≠ 0
  neg : ∀ s, dir (P.rev s) = -dir s
  exact_arc : ∀ x s y, P.arc x s y ↔ pos y = pos x + dir s

variable {P} {H : Type} [AddCommGroup H]

/-- The omitted set is independent. -/
def Layout.Boundary (L : P.Layout H) : Prop :=
  ∀ w, (¬∃ x, L.pos x = w) → ∀ s, ∃ y, L.pos y = w + L.dir s

theorem Layout.used_iff (L : P.Layout H) (x : V) (s : D) :
    P.Used x s ↔ ∃ y, L.pos y = L.pos x + L.dir s :=
  exists_congr (L.exact_arc x s)

theorem Layout.missing_disjoint (L : P.Layout H) (hw : L.Boundary)
    {x y : V} {s : D} (h : P.arc x s y) (t : D) (ht : ¬P.Used x t) :
    P.Used y t := by
  obtain ⟨z, hz⟩ := hw _ (mt (L.used_iff x t).mpr ht) s
  refine (L.used_iff y t).mpr ⟨z, ?_⟩
  rw [hz, (L.exact_arc x s y).mp h, add_right_comm]

theorem Layout.edge_union (L : P.Layout H) (hw : L.Boundary)
    {x y : V} {s : D} (h : P.arc x s y) :
    ∀ t, P.Used x t ∨ P.Used y t := by
  intro t
  exact or_iff_not_imp_left.mpr (L.missing_disjoint hw h t)

open scoped Classical

theorem Layout.edge_count [Fintype D] (L : P.Layout H) (hw : L.Boundary)
    {k : ℕ} (hr : P.Regular k) {x y : V} {s : D} (h : P.arc x s y) :
    Fintype.card D + (P.directions x ∩ P.directions y).card = k + k := by
  classical
  have he : P.directions x ∪ P.directions y = Finset.univ := by
    ext t
    simp [L.edge_union hw h t]
  have hu := Finset.card_union_add_card_inter (P.directions x) (P.directions y)
  rw [he, Finset.card_univ, hr x, hr y] at hu
  exact hu

theorem Layout.degree_bound [Fintype D] (L : P.Layout H) (hw : L.Boundary)
    {k : ℕ} (hr : P.Regular k) {x y : V} {s : D} (h : P.arc x s y) :
    Fintype.card D ≤ 2 * k := by
  have := L.edge_count hw hr h
  omega

theorem Layout.flip_used [Fintype D] (L : P.Layout H) (hw : L.Boundary)
    {k : ℕ} (hr : P.Regular k) (hd : Fintype.card D = 2 * k)
    {x y : V} {s : D} (h : P.arc x s y) (t : D) :
    P.Used y t ↔ ¬P.Used x t := by
  classical
  refine ⟨fun hy hx => ?_, L.missing_disjoint hw h t⟩
  have hc := L.edge_count hw hr h
  have hxy : t ∈ P.directions x ∩ P.directions y :=
    Finset.mem_inter.mpr ⟨(P.mem_directions x t).mpr hx, (P.mem_directions y t).mpr hy⟩
  have := Finset.card_pos.mpr ⟨t, hxy⟩
  omega

variable (P)

/-- Existence of a finite abelian Cayley realization with independent complement. -/
def Realizable : Prop :=
  ∃ (H : Type) (inst : AddCommGroup H), Finite H ∧
    ∃ L : @Layout V D P H inst, L.Boundary

end Pattern

end TightCayley
