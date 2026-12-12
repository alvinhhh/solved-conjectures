import ReplacementBound
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Insert a smaller metric at well-separated points. Each new shortest route needs at most one passage through it. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


structure Metric (X : Type) where
  d : X → X → ℕ
  self : ∀ x, d x x = 0
  pos : ∀ {x y}, x ≠ y → 0 < d x y
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

def Bound (d : Metric X) (D : ℕ) (Q : Finset X) :=
  ∀ x ∈ Q, ∀ y ∈ Q, d.d x y ≤ D

structure Join (d f : Metric X) (e : Metric I) (a : I → X) : Prop where
  old : ∀ x y, f.d x y ≤ d.d x y
  path : ∀ x y i j, f.d x y ≤ d.d x (a i) + e.d i j + d.d (a j) y
  via : ∀ x y, f.d x y ≠ d.d x y →
    ∃ i j, i ≠ j ∧ f.d x y = d.d x (a i) + e.d i j + d.d (a j) y

theorem join_exists (d : Metric X) (e : Metric I) (a : I → X)
    (le : ∀ i j, e.d i j ≤ d.d (a i) (a j)) : ∃ f, Join d f e a := by
  let routes := fun x y n => n = d.d x y ∨
    ∃ i j, n = d.d x (a i) + e.d i j + d.d (a j) y
  have ex (x y) : ∃ n, routes x y n := ⟨_,Or.inl rfl⟩
  let u := fun x y => Nat.find (ex x y)
  have spec (x y) : routes x y (u x y) := Nat.find_spec (ex x y)
  have old (x y) : u x y ≤ d.d x y := Nat.find_min' (ex x y) (Or.inl rfl)
  have path (x y i j) : u x y ≤ d.d x (a i) + e.d i j + d.d (a j) y :=
    Nat.find_min' (ex x y) (Or.inr ⟨i,j,rfl⟩)
  have via (x y) (ne : u x y ≠ d.d x y) :
      ∃ i j, i ≠ j ∧ u x y = d.d x (a i) + e.d i j + d.d (a j) y := by
    obtain ⟨i,j,g⟩ := (spec x y).resolve_left ne
    refine ⟨i,j,?_,g⟩
    rintro rfl
    exact ne (le_antisymm (old _ _) (by have := d.tri x (a i) y; omega))
  have rev (x y) : u x y ≤ u y x := by
    rcases spec y x with h|⟨i,j,h⟩
    · rw [h,d.sym]; exact old _ _
    rw [h,d.sym y _,d.sym _ x,e.sym]
    have := path x y j i
    omega
  refine ⟨⟨u,?_,?_,fun x y => le_antisymm (rev x y) (rev y x),?_⟩,old,path,via⟩
  · intro x
    exact Nat.eq_zero_of_le_zero ((old x x).trans_eq (d.self x))
  · intro x y ne
    by_cases h : u x y = d.d x y
    · rw [h]; exact d.pos ne
    obtain ⟨i,j,n,g⟩ := via x y h
    have := e.pos n
    omega
  · intro x y z
    rcases spec x y with h|⟨i,j,h⟩ <;> rcases spec y z with g|⟨k,l,g⟩
    · rw [h,g]; exact (old x z).trans (d.tri x y z)
    · rw [h,g]; exact (path x z k l).trans (by have := d.tri x y (a k); omega)
    · rw [h,g]; exact (path x z i j).trans (by have := d.tri (a j) y z; omega)
    · rw [h,g]
      apply (path x z i l).trans
      have h₁ := (le j k).trans (d.tri (a j) y (a k))
      have h₂ := e.tri i j l
      have h₃ := e.tri j k l
      omega

structure Spread (d : Metric X) (e : Metric I) (a : I → X) (D R : ℕ) : Prop where
  sep : ∀ i j, i ≠ j → D+2*R < d.d (a i) (a j)
  size : ∀ i j, e.d i j ≤ D

variable {d f : Metric X} {e : Metric I} {a : I → X}

theorem Spread.inj (s : Spread d e a D R) : Function.Injective a := by
  intro i j h
  by_contra ne
  have l := s.sep i j ne
  rw [h,d.self] at l
  omega

theorem Spread.le (s : Spread d e a D R) (i j : I) : e.d i j ≤ d.d (a i) (a j) := by
  by_cases eq : i = j
  · subst j; rw [e.self]; exact Nat.zero_le _
  have := s.size i j
  have := s.sep i j eq
  omega

theorem Join.exit (p : Join d f e a) (s : Spread d e a D R) (x : X) (k : I) :
    ∃ i, f.d x (a k) = d.d x (a i) + e.d i k := by
  by_cases h : f.d x (a k) = d.d x (a k)
  · exact ⟨k,by rw [h,e.self,Nat.add_zero]⟩
  obtain ⟨i,j,_,g⟩ := p.via x (a k) h
  have t := p.path x (a k) i k
  rw [d.self] at t
  exact ⟨i,by have := e.tri i j k; have := s.le j k; omega⟩

theorem Join.iso (p : Join d f e a) (s : Spread d e a D R) (i j : I) :
    f.d (a i) (a j) = e.d i j := by
  have t := p.path (a i) (a j) i j
  rw [d.self,d.self] at t
  obtain ⟨k,g⟩ := p.exit s (a i) j
  have := s.le i k
  have := e.tri i k j
  omega

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.Metric
#print axioms ReplacementPF.Nested.Bound
#print axioms ReplacementPF.Nested.Join
#print axioms ReplacementPF.Nested.join_exists
#print axioms ReplacementPF.Nested.Spread
#print axioms ReplacementPF.Nested.Spread.inj
#print axioms ReplacementPF.Nested.Spread.le
#print axioms ReplacementPF.Nested.Join.exit
#print axioms ReplacementPF.Nested.Join.iso
