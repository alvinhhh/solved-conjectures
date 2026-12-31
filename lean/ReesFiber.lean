import ReesTransfer
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# The common subgroup and transport along normalized edges

The components may be infinite. Each nonzero entry lies inside
one component and the edges labelled one connect each component.
The generator of a normal subsemigroup need not itself be a unit.
-/

namespace ReesNormal

variable {I G J C : Type} [Group G]

structure NNormal (p : J → I → Option G) (T : Space I G J → Prop) : Prop where
  inhabited : ∃ x, T x
  prod : ∀ {x y}, T x → T y → T (mul p x y)
  step : ∀ {x y}, T x → Natural p x y → T y

def Hits (p : J → I → Option G) (T : Space I G J → Prop) : Prop :=
  ∃ i l a s, p l i = some s ∧ T (some (i,a,l))

/-- An alternating walk using only cells and edges labelled one. -/
inductive Link (p : J → I → Option G) : I → J → Prop where
  | unit {i l} : p l i = some 1 → Link p i l
  | join {i j l m} : Link p i l → p l j = some 1 → Link p j m → Link p i m

structure Chart (p : J → I → Option G) (c : I → C) (d : J → C) : Prop where
  base : ∃ i l, p l i = some 1
  all : ∀ u, ∃ i, c i = u
  row : ∀ l, ∃ i, p l i = some 1
  col : ∀ i, ∃ l, p l i = some 1
  edge : ∀ {l i a}, p l i = some a → c i = d l
  walk : ∀ {i l}, c i = d l → Link p i l

def Matches (p : J → I → Option G) (T : Space I G J → Prop) (H : Subgroup G) : Prop :=
  ∀ {i l u a}, p l i = some u → (T (some (i,a,l)) ↔ u*a ∈ H)

variable {p : J → I → Option G} {T : Space I G J → Prop}
  {i j : I} {l m : J} {a b u : G} {c : I → C} {d : J → C} {H : Subgroup G}

theorem NNormal.across (t : NNormal p T) (li : p l i = some 1)
    (mj : p m j = some u) (a : G) :
    T (some (j,a,m)) ↔ T (some (i,u*a,l)) := by
  constructor
  · intro z
    exact t.step z (Transfer.natural (Or.inr
      ⟨_,_,_,_,_,_,_,_,a,rfl,rfl,mj,li,by simp [mul_assoc]⟩))
  intro z
  exact t.step z (Transfer.natural (Or.inr
    ⟨_,_,_,_,_,_,_,_,1,rfl,rfl,li,mj,by simp⟩))

/-- Torsion is needed to force inverses from a nonempty local semigroup. -/
theorem NNormal.subgroup (t : NNormal p T) (li : p l i = some 1)
    (hit : Hits p T) (fin : ∀ a : G, ∃ n : ℕ, a^(n+1) = 1) :
    ∃ H : Subgroup G, H.Normal ∧ Matches p T H := by
  let F := fun a : G => T (some (i,a,l))
  have prod {a b} (x : F a) (y : F b) : F (a*b) := by
    simpa [mul,li,F] using t.prod x y
  have powers {a} (x : F a) (n : ℕ) : F (a^(n+1)) := by
    induction n with
    | zero => simpa using x
    | succ n ih => rw [pow_succ a (n+1)]; exact prod ih x
  obtain ⟨j,m,a,u,mj,ha⟩ := hit
  obtain ⟨n,q⟩ := fin (u*a)
  have one := powers ((t.across li mj a).mp ha) n
  rw [q] at one
  have inv {b} (x : F b) : F b⁻¹ := by
    obtain ⟨k,e⟩ := fin b
    have key : b^k = b⁻¹ := by
      rw [← one_mul b⁻¹,← e,pow_succ,mul_assoc,mul_inv_cancel,mul_one]
    rw [← key]
    cases k with
    | zero => simpa using one
    | succ k => exact powers x k
  let H : Subgroup G :=
    { carrier := {a | F a}
      one_mem' := one
      mul_mem' := prod
      inv_mem' := inv }
  refine ⟨H,⟨?_⟩,fun h => t.across li h _⟩
  intro b hb z
  change T (some (i,z*b*z⁻¹,l))
  exact t.step (show T (some (i,b,l)) from hb) (Transfer.natural (Or.inr
    ⟨_,_,_,_,_,_,_,_,z⁻¹,rfl,rfl,li,li,by simp [mul_assoc]⟩))

theorem Link.fill (t : NNormal p T) (s : Matches p T H) (q : Link p i l)
    (ha : a ∈ H) : T (some (i,a,l)) := by
  induction q generalizing a with
  | unit e => exact (s e).mpr (by simpa using ha)
  | join _ e _ left right =>
    simpa [mul,e] using t.prod (left ha) (right H.one_mem)

theorem Chart.contains (r : Chart p c d) (t : NNormal p T) (s : Matches p T H)
    (e : p l i = some u) : u ∈ H := by
  simpa using (s e).mp ((r.walk (r.edge e)).fill t s H.one_mem)

theorem Chart.transport (r : Chart p c d) (t : NNormal p T) (s : Matches p T H)
    (ci : c j = c i) (dm : d m = d l) (x : T (some (i,a,l))) :
    T (some (j,a,m)) := by
  obtain ⟨w,wi⟩ := r.col i
  obtain ⟨k,lk⟩ := r.row l
  have left := (r.walk (ci.trans (r.edge wi))).fill t s H.one_mem
  have right := (r.walk ((r.edge lk).trans dm.symm)).fill t s H.one_mem
  simpa [mul,wi,lk] using t.prod (t.prod left x) right

theorem Chart.diagonal (r : Chart p c d) (t : NNormal p T) (s : Matches p T H)
    (e : c i = d l) : T (some (i,a,l)) ↔ a ∈ H := by
  refine ⟨fun x => ?_,fun h => (r.walk e).fill t s h⟩
  obtain ⟨w,wi⟩ := r.col i
  have z := r.transport t s rfl ((r.edge wi).symm.trans e) x
  simpa using (s wi).mp z

end ReesNormal
