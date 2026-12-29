import SpeciesCount
import Mathlib.Logic.Equiv.Fintype

/-!
# Realising normal diagrams by square zero-one matrices

The two block names at an index are the coordinates of one occupied cell.
Unused names are allowed. A common permutation acts on rows and columns.
-/

namespace NormalDiagram

open Equiv

variable {X Y V : Type}

def endpoint (a : V × V) (c : Bool) : V := if c then a.2 else a.1

@[instance_reducible] def cells (M : Set (V × V)) : Diagram M :=
  Setoid.ker fun p : M × Bool => endpoint p.1.val p.2

def Names (P : Diagram X) (M : Set (V × V)) (e : X ≃ M) : Prop :=
  ∀ i j c d, endpoint (e i).val c = endpoint (e j).val d ↔ P.r (i,c) (j,d)

theorem Names.carry_eq {P : Diagram X} {M : Set (V × V)} {e : X ≃ M}
    (h : Names P M e) : carry e P = cells M := by
  apply Setoid.ext
  rintro ⟨x,c⟩ ⟨y,d⟩
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  exact (carry_pair e P i j c d).trans (h i j c d).symm

theorem Names.test {P : Diagram X} {M : Set (V × V)} {e : X ≃ M}
    (h : Names P M e) (hn : Normal P) : Test (cells M) :=
  (cut_test _).mp (h.carry_eq ▸ hn.carry e)

theorem input_exists {M : Set (V × V)} (e : X ≃ M) (h : Test (cells M)) :
    ∃ P : Form X, Names P.val M e := by
  refine ⟨⟨carry e.symm (cells M),((cut_test _).mpr h).carry e.symm⟩,?_⟩
  intro i j c d
  rfl

theorem simple_edges (P : Form X) (i j : X) (h : ∀ c, P.val.r (i,c) (j,c)) : i = j :=
  (graph P.val).simple (presentation X P).property h

/-- Use a representative of each whole block as its name. -/
noncomputable def vertex (P : Diagram X) (p : X × Bool) : X × Bool :=
  (Quotient.mk P p).out

theorem vertex_eq (P : Diagram X) (p q : X × Bool) :
    vertex P p = vertex P q ↔ P.r p q := by
  constructor
  · intro h
    have h' := congrArg (Quotient.mk P) h
    rw [vertex,vertex,Quotient.out_eq,Quotient.out_eq] at h'
    exact Quotient.exact h'
  · intro h
    exact congrArg Quotient.out (Quotient.sound (s := P) h)

abbrev Bank (X : Type) := X × Bool

theorem output_exists (P : Form X) :
    ∃ (M : Set (Bank X × Bank X)) (e : X ≃ M), Names P.val M e := by
  let a : X → Bank X × Bank X := fun i => (vertex P.val (i,false),vertex P.val (i,true))
  have hi : Function.Injective a := by
    intro i j h
    apply simple_edges P
    intro c
    apply (vertex_eq _ _ _).mp
    cases c
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  refine ⟨Set.range a,Equiv.ofInjective a hi,?_⟩
  intro i j c d
  cases c <;> cases d <;> exact vertex_eq _ _ _

def RenameCells (M N : Set (V × V)) (s : Perm V) : Prop :=
  ∀ x y, (s x,s y) ∈ N ↔ (x,y) ∈ M

def edgeEquiv {M N : Set (V × V)} {s : Perm V} (h : RenameCells M N s) : M ≃ N where
  toFun p := ⟨(s p.val.1,s p.val.2),(h _ _).mpr p.property⟩
  invFun q := ⟨(s.symm q.val.1,s.symm q.val.2),(h _ _).mp (by simp)⟩
  left_inv p := Subtype.ext (Prod.ext (s.symm_apply_apply p.val.1) (s.symm_apply_apply p.val.2))
  right_inv q := Subtype.ext (Prod.ext (s.apply_symm_apply q.val.1) (s.apply_symm_apply q.val.2))

theorem end_change {M N : Set (V × V)} {s : Perm V} (h : RenameCells M N s)
    (p : M) (c : Bool) : endpoint (edgeEquiv h p).val c = s (endpoint p.val c) := by
  cases c <;> rfl

theorem Names.move {P : Diagram X} {M N : Set (V × V)} {s : Perm V} {e : X ≃ M}
    (h : Names P M e) (g : RenameCells M N s) : Names P N (e.trans (edgeEquiv g)) := by
  intro i j c d
  rw [Equiv.trans_apply,Equiv.trans_apply,end_change,end_change,s.injective.eq_iff,h i j c d]

private theorem extend_labels [Finite Y] (f g : Y → V)
    (h : ∀ a b, f a = f b ↔ g a = g b) : ∃ s : Perm V, ∀ y, s (f y) = g y := by
  let Q := Setoid.ker f
  have eq : ∀ p q : Quotient Q, f p.out = f q.out ↔ p = q := by
    intro p q
    change Q.r p.out q.out ↔ p = q
    rw [← Quotient.eq,Quotient.out_eq,Quotient.out_eq]
  obtain ⟨s,hs⟩ := Perm.exists_extending_pair
    (fun p : Quotient Q => f p.out) (fun p => g p.out)
    (fun {p q} => (eq p q).mp) (fun {p q} k => (eq p q).mp ((h _ _).mpr k))
  refine ⟨s,fun y => ?_⟩
  have a : f (Quotient.mk Q y).out = f y := Quotient.exact (Quotient.out_eq (Quotient.mk Q y))
  have b := hs (Quotient.mk Q y)
  rwa [a,(h _ _).mp a] at b

theorem Names.unique [Finite X] {P : Diagram X} {M N : Set (V × V)}
    {e : X ≃ M} {d : X ≃ N} (h : Names P M e) (k : Names P N d) :
    ∃ s : Perm V, RenameCells M N s := by
  obtain ⟨s,hs⟩ := extend_labels
    (fun p : X × Bool => endpoint (e p.1).val p.2)
    (fun p : X × Bool => endpoint (d p.1).val p.2)
    (fun i j => (h i.1 j.1 i.2 j.2).trans (k i.1 j.1 i.2 j.2).symm)
  have he (i : X) : (s (e i).val.1,s (e i).val.2) = (d i).val :=
    Prod.ext (hs (i,false)) (hs (i,true))
  refine ⟨s,?_⟩
  intro x y
  constructor
  · intro hy
    obtain ⟨i,hi⟩ := d.surjective ⟨(s x,s y),hy⟩
    have hp := (he i).trans (congrArg Subtype.val hi)
    have a : (e i).val = (x,y) :=
      Prod.ext (s.injective (congrArg Prod.fst hp)) (s.injective (congrArg Prod.snd hp))
    exact a ▸ (e i).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨(x,y),hx⟩
    have hp := he i
    rw [hi] at hp
    exact hp.symm ▸ (d i).property

end NormalDiagram
