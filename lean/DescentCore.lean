import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true

namespace XRayDescent
open Relation

/-- An ordered pair minimizing the sum of the costs on its antidiagonal. -/
def Tight (n : ℕ) (u : ℕ → ℕ) (i j : Fin n) : Prop :=
  ∀ a b : Fin n, a.val + b.val = i.val + j.val → u i.val + u j.val ≤ u a.val + u b.val

/-- Every tight edge occurs in a permutation consisting entirely of tight edges. -/
def TotalSupport (n : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ i j : Fin n, Tight n u i j → ∃ p : Equiv.Perm (Fin n),
    p i = j ∧ ∀ x, Tight n u x (p x)

/-- Membership in Z(u), over the reals, for the first n coordinates. -/
def Compatible (n : ℕ) (u : ℕ → ℕ) (z : Fin n → ℝ) : Prop :=
  ∀ i j a b : Fin n, Tight n u i j → Tight n u a b →
    i.val + j.val = a.val + b.val → z i + z j = z a + z b

/-- The ray condition, written using explicit linear combinations. -/
def Ray (n : ℕ) (u : ℕ → ℕ) : Prop :=
  (¬ ∃ a b : ℝ, ∀ i : Fin n, (u i.val : ℝ) = a + b * i.val) ∧
  ∀ z : Fin n → ℝ, Compatible n u z ↔
    ∃ a b c : ℝ, ∀ i, z i = a + b * i.val + c * u i.val

/-- Normalization of the increments, with the constant also set to zero. -/
def Normalized (n : ℕ) (u : ℕ → ℕ) : Prop :=
  u 0 = 0 ∧ (∀ i : Fin (n-1), u i.val ≤ u (i.val+1)) ∧
  (∃ i : Fin (n-1), u i.val = u (i.val+1)) ∧
  (∃ i : Fin (n-1), u i.val < u (i.val+1))

/-- Spread each increment over m positions by appending m-1 zeros. -/
def spread (m : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ := u ((i+m-1) / m)

variable {n : ℕ} {u : ℕ → ℕ}

theorem linear_compatible {z : Fin n → ℝ}
    (hz : ∃ a b c : ℝ, ∀ i, z i = a + b * i.val + c * u i.val) : Compatible n u z := by
  obtain ⟨a,b,c,h⟩ := hz
  intro i j k l hij hkl he
  have hu : u i.val + u j.val = u k.val + u l.val :=
    le_antisymm (hij k l he.symm) (hkl i j he)
  have hx : (i.val : ℝ) + j.val = k.val + (l.val : ℝ) := by exact_mod_cast he
  have hy : (u i.val : ℝ) + u j.val = u k.val + (u l.val : ℝ) := by exact_mod_cast hu
  rw [h, h, h, h]
  linear_combination b * hx + c * hy

/-- Verify a table of minima by lower bounds and attaining pairs. -/
def IsTable (n : ℕ) (u v : ℕ → ℕ) : Prop :=
  (∀ i j : Fin n, v (i.val + j.val) ≤ u i.val + u j.val) ∧
  (∀ t : Fin (2*n-1), ∃ i j : Fin n, i.val + j.val = t.val ∧ u i.val + u j.val = v t.val)

theorem table_iff {v : ℕ → ℕ} (h : IsTable n u v) (i j : Fin n) :
    Tight n u i j ↔ u i.val + u j.val = v (i.val + j.val) := by
  constructor
  · intro hT
    obtain ⟨a,b,hab,hv⟩ := h.2 ⟨i.val+j.val, by omega⟩
    exact le_antisymm ((hT a b hab).trans_eq hv) (h.1 i j)
  · intro he a b hab
    rw [he, ← hab]
    exact h.1 a b

/-- Stop a directed path at its last visit to S. Rotate the suffix into a
permutation, with one possible exception at the endpoint of the path. -/
private theorem rotate_path {α : Type} [DecidableEq α] {R : α → α → Prop}
    (hr : ∀ i, R i i) {x y : α} (path : ReflTransGen R y x) :
    ∀ S : Set α, y ∈ S → ∃ p : Equiv.Perm α, p x ∈ S ∧
      (∀ i, i ≠ x → R i (p i)) ∧ (∀ i ∈ S, i ≠ p x → p i = i) := by
  classical
  induction path using ReflTransGen.head_induction_on with
  | refl =>
    intro S hs
    exact ⟨Equiv.refl _, hs, fun i _ => hr i, fun _ _ _ => rfl⟩
  | @head a b edge _ ih =>
    intro S ha
    by_cases hx : x ∈ S
    · exact ⟨Equiv.refl _, hx, fun i _ => hr i, fun _ _ _ => rfl⟩
    obtain ⟨p,hp,ok,fix⟩ := ih (insert b S) (Set.mem_insert _ _)
    by_cases hs : p x ∈ S
    · exact ⟨p,hs,ok,fun i hi => fix i (Set.mem_insert_of_mem _ hi)⟩
    have hpb : p x = b := (Set.mem_insert_iff.mp hp).resolve_right hs
    have hpa : p a = a := fix a (Set.mem_insert_of_mem _ ha) (by rintro h; exact hs (h ▸ ha))
    let q := (Equiv.swap x a).trans p
    have qx : q x = a := by simp [q, hpa]
    refine ⟨q, qx.symm ▸ ha, ?_, ?_⟩
    · intro i hix
      by_cases hia : i = a
      · subst i
        simpa [q, hpb] using edge
      · simpa only [q, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hix hia] using ok i hix
    · intro i hi hiq
      have hix : i ≠ x := by rintro rfl; exact hx hi
      have hia : i ≠ a := by rwa [qx] at hiq
      have hpi := fix i (Set.mem_insert_of_mem _ hi) (by rintro h; exact hs (h ▸ hi))
      simpa only [q, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hix hia] using hpi

theorem support_of_paths (p : Equiv.Perm (Fin n)) (hp : ∀ i, Tight n u i (p i))
    (paths : ∀ i j : Fin n, ReflTransGen (fun a b => Tight n u a (p b)) i j) :
    TotalSupport n u := by
  intro i j hij
  obtain ⟨q,hq,ok,_⟩ := rotate_path (R := fun a b => Tight n u a (p b)) hp
    (paths (p.symm j) i) {p.symm j} rfl
  have eq : q i = p.symm j := hq
  refine ⟨q.trans p, by simp [eq], ?_⟩
  intro x
  by_cases hx : x = i
  · subst x
    simpa only [Equiv.trans_apply, eq, Equiv.apply_symm_apply] using hij
  · exact ok x hx


end XRayDescent

#print axioms XRayDescent.Tight
#print axioms XRayDescent.TotalSupport
#print axioms XRayDescent.Compatible
#print axioms XRayDescent.Ray
#print axioms XRayDescent.Normalized
#print axioms XRayDescent.spread
#print axioms XRayDescent.linear_compatible
#print axioms XRayDescent.IsTable
#print axioms XRayDescent.table_iff
#print axioms XRayDescent.support_of_paths
