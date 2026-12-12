import NestedMetric
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! A scaled target metric with two sides in each remote region and two sites on each side. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


abbrev Remote (I : Type) := (I × Bool) × Bool
abbrev Site (X I : Type) := X ⊕ Remote I

def side : Site X I → Option (I × Bool)
  | .inl _ => none
  | .inr z => some z.1

def remoteDist (R L : ℕ) (a b : Remote I) : ℕ :=
  if a.1.1 = b.1.1 then
    if a.1 = b.1 then if a = b then 0 else 1 else R
  else L

def dist (d : Metric X) (R L : ℕ) : Site X I → Site X I → ℕ
  | .inl x, .inl y => R * d.d x y
  | .inr a, .inr b => remoteDist R L a b
  | _, _ => L

theorem remote_bounds (a b : Remote I) (pos : 0 < R) (hi : R ≤ L) :
    remoteDist R L a b ≤ L ∧ (a ≠ b → 0 < remoteDist R L a b) := by
  unfold remoteDist
  split <;> [skip; omega]
  split <;> [skip; omega]
  split <;> simp_all
  omega

theorem remote_tri (a b c : Remote I) (pos : 0 < R) (hi : R ≤ L) :
    remoteDist R L a c ≤ remoteDist R L a b + remoteDist R L b c := by
  by_cases ac : a = c
  · simp [ac,remoteDist]
  by_cases ab : a = b
  · subst b; exact Nat.le_add_left _ _
  by_cases bc : b = c
  · subst c; exact Nat.le_add_right _ _
  have h₁ := (remote_bounds a c pos hi).1
  have h₂ := (remote_bounds a b pos hi).2 ab
  by_cases l : a.1.1 = b.1.1
  · by_cases r : b.1.1 = c.1.1
    · by_cases ac' : a.1 = c.1
      · rw [show remoteDist R L a c = 1 by simp [remoteDist,ac',ac]]
        omega
      have bnd : remoteDist R L a c = R := by simp [remoteDist,l.trans r,ac']
      rw [bnd]
      by_cases l' : a.1 = b.1
      · have r' : b.1 ≠ c.1 := fun eq => ac' (l'.trans eq)
        rw [show remoteDist R L b c = R by simp [remoteDist,r,r']]
        omega
      rw [show remoteDist R L a b = R by simp [remoteDist,l,l']]
      omega
    rw [show remoteDist R L b c = L by simp [remoteDist,r]]
    omega
  rw [show remoteDist R L a b = L by simp [remoteDist,l]]
  omega

theorem site_metric (d : Metric X) (I : Type) (pos : 0 < R) (hi : R ≤ L)
    (bd : ∀ x y, R * d.d x y ≤ L) : ∃ f : Metric (Site X I), f.d = dist d R L := by
  refine ⟨⟨dist d R L,?_,?_,?_,?_⟩,rfl⟩
  · rintro (x|x) <;> simp [dist,d.self,remoteDist]
  · rintro (x|x) (y|y) ne
    · exact Nat.mul_pos pos (d.pos (fun e => ne (congrArg Sum.inl e)))
    · exact pos.trans_le hi
    · exact pos.trans_le hi
    exact (remote_bounds x y pos hi).2 (fun e => ne (congrArg Sum.inr e))
  · rintro (x|x) (y|y)
    · exact congrArg (fun n => R*n) (d.sym x y)
    · rfl
    · rfl
    simp only [dist,remoteDist,eq_comm]
  · rintro (x|x) (y|y) (z|z) <;> simp only [dist]
    · simpa only [mul_add] using Nat.mul_le_mul_left R (d.tri x y z)
    · omega
    · exact (bd _ _).trans (Nat.le_add_left _ _)
    · omega
    · omega
    · exact (remote_bounds x z pos hi).1.trans (Nat.le_add_left _ _)
    · omega
    exact remote_tri x y z pos hi

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.Remote
#print axioms ReplacementPF.Nested.Site
#print axioms ReplacementPF.Nested.side
#print axioms ReplacementPF.Nested.remoteDist
#print axioms ReplacementPF.Nested.dist
#print axioms ReplacementPF.Nested.remote_bounds
#print axioms ReplacementPF.Nested.remote_tri
#print axioms ReplacementPF.Nested.site_metric
