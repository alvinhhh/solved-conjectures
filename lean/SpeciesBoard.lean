import SpeciesSquare

/-!
# A single square with spare vertex names

Every set of n occupied cells satisfying the cut test has a normal input.
On a square of side 2n all such inputs occur. The unused vertices can be
permuted, so two cell sets represent the same type exactly when a common
row and column permutation carries one to the other.
-/

namespace NormalDiagram

open Equiv

variable {X V : Type}

/-- A square of size |V| with |X| occupied cells passing the graph test. -/
def Valid (X : Type) (M : Set (V × V)) : Prop := Nonempty (X ≃ M) ∧ Test (cells M)

abbrev Board (X V : Type) := {M : Set (V × V) // Valid X M}

noncomputable def reading (M : Board X V) : X ≃ M.val := M.property.1.some

def readWith (M : Board X V) (e : X ≃ M.val) : Form X :=
  ⟨carry e.symm (cells M.val), ((cut_test _).mpr M.property.2).carry e.symm⟩

theorem names_read (M : Board X V) (e : X ≃ M.val) :
    Names (readWith M e).val M.val e := by
  intro i j c d
  rfl

noncomputable def code (M : Board X V) : Types X := typeOf (readWith M (reading M))

theorem Names.code_eq {P : Form X} {M : Board X V} {e : X ≃ M.val}
    (h : Names P.val M.val e) : code M = typeOf P := by
  apply (type_eq_iff _ _).mpr
  refine ⟨(reading M).trans e.symm,?_⟩
  intro i j c d
  rw [← h _ _ c d,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

theorem code_surjective (X : Type) :
    Function.Surjective (code (X := X) (V := Bank X)) := by
  intro t
  obtain ⟨P,rfl⟩ := type_surjective X t
  obtain ⟨M,e,h⟩ := output_exists P
  let B : Board X (Bank X) := ⟨M,⟨e⟩,h.test P.property⟩
  exact ⟨B,Names.code_eq (M := B) (P := P) (e := e) h⟩

theorem code_eq_iff [Finite X] (M N : Board X V) :
    code M = code N ↔ ∃ s : Perm V, RenameCells M.val N.val s := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := (type_eq_iff _ _).mp h
    apply (names_read M (reading M)).unique (d := e.trans (reading N))
    intro i j c d
    exact he i j c d
  · rintro ⟨s,hs⟩
    symm
    exact Names.code_eq (M := N) (P := readWith M (reading M))
      ((names_read M (reading M)).move hs)

/-- Apply one vertex permutation at both ends of each arrow. -/
def moved (s : Perm V) (M : Set (V × V)) : Set (V × V) :=
  {p | (s.symm p.1,s.symm p.2) ∈ M}

theorem moved_spec (s : Perm V) (M : Set (V × V)) : RenameCells M (moved s M) s := by
  intro x y
  change (s.symm (s x),s.symm (s y)) ∈ M ↔ _
  rw [s.symm_apply_apply,s.symm_apply_apply]

theorem moved_valid (s : Perm V) (M : Board X V) : Valid X (moved s M.val) := by
  obtain ⟨e⟩ := M.property.1
  have h := moved_spec s M.val
  exact ⟨⟨e.trans (edgeEquiv h)⟩, ((names_read M e).move h).test (readWith M e).property⟩

instance boardAction (X V : Type) : MulAction (Perm V) (Board X V) where
  smul s M := ⟨moved s M.val,moved_valid s M⟩
  one_smul _ := Subtype.ext (Set.ext fun _ => Iff.rfl)
  mul_smul _ _ _ := Subtype.ext (Set.ext fun _ => Iff.rfl)

theorem board_action_iff (M N : Board X V) (s : Perm V) :
    s • M = N ↔ RenameCells M.val N.val s := by
  constructor
  · rintro rfl
    exact moved_spec s M.val
  · intro h
    apply Subtype.ext
    apply Set.ext
    rintro ⟨x,y⟩
    obtain ⟨i,rfl⟩ := s.surjective x
    obtain ⟨j,rfl⟩ := s.surjective y
    exact (moved_spec s M.val i j).trans (h i j).symm

abbrev Orbits (X V : Type) := Quotient (MulAction.orbitRel (Perm V) (Board X V))

theorem orbit_iff [Finite X] (M N : Board X V) :
    (MulAction.orbitRel (Perm V) (Board X V)).r M N ↔ code M = code N := by
  change (∃ s : Perm V, s • N = M) ↔ _
  rw [eq_comm (a := code M),code_eq_iff]
  exact exists_congr (board_action_iff N M)

noncomputable def readOrbit [Finite X] : Orbits X V → Types X :=
  Quotient.lift code (fun M N => (orbit_iff M N).mp)

noncomputable def boardEquiv (X : Type) [Finite X] : Orbits X (Bank X) ≃ Types X :=
  Equiv.ofBijective readOrbit (by
    constructor
    · rintro ⟨M⟩ ⟨N⟩ h
      exact Quotient.sound ((orbit_iff M N).mpr h)
    · intro t
      obtain ⟨M,h⟩ := code_surjective X t
      exact ⟨Quotient.mk _ M,h⟩)

end NormalDiagram
