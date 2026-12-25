import ArrivalModel

/-! Two degree values suffice. Equal-sized groups in the tail restore every
missing adjacency, including those along the diagonal. -/
namespace Arrivals
open Finset
open scoped Classical

abbrev Pair (d : ℕ) := Fin d × Fin d
abbrev Back (n d : ℕ) := Fin n × Fin n × Fin d
abbrev Other (n d : ℕ) := Fin (d-n) ⊕ Back n d
abbrev Site (n d : ℕ) := Other n d ⊕ (Fin n × Pair d)

variable {n d : ℕ}

def cross (g : Net (Fin n)) : Other n d → Fin n × Pair d → Prop
  | .inl _, _ => True
  | .inr (i,j,a), (u,b,_) => i = u ∧ a = b ∧ ¬g i j

def within (g : Net (Fin n)) : Net (Other n d)
  | .inr (i,j,_), .inr (u,v,_) => i = u ∧ j = v ∧ g i j
  | _, _ => False

def board (d : ℕ) (g : Net (Fin n)) : Net (Site n d)
  | .inl a, .inl b => within g a b
  | .inl a, .inr y => cross g a y
  | .inr x, .inl b => cross g b x
  | .inr x, .inr y => x.2 = y.2 ∧ g x.1 y.1

theorem mirror {g : Net (Fin n)} (hg : ∀ i j, g i j ↔ g j i)
    (x y : Site n d) : board d g x y ↔ board d g y x := by
  rcases x with (a|⟨i,j,b⟩)|x <;> rcases y with (e|⟨u,v,f⟩)|y <;>
    simp only [board, within] <;> grind

def phase : Site n d → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => n + 1
  | .inr (i,_) => i.val + 1

def profile (x : Bool × Site n d) : ℕ :=
  if phase x.2 = 0 then n * (d*d) else d

theorem serial {U : Type} [Fintype U] (p : U → ℕ) :
    ∃ s : U → ℕ, Function.Injective s ∧ ∀ x y, s x ≤ s y → p x ≤ p y := by
  let f := Fintype.equivFin U
  let m := Fintype.card U
  have ord (x y : U) (h : p x * m + (f x).val ≤ p y * m + (f y).val) :
      p x ≤ p y := by
    by_contra! e
    have h1 := Nat.mul_le_mul_right m e
    rw [Nat.succ_mul] at h1
    have h2 : (f y).val < m := (f y).isLt
    omega
  refine ⟨fun x => p x * m + (f x).val, ?_, ord⟩
  intro x y e
  have eq := le_antisymm (ord x y e.le) (ord y x e.ge)
  apply f.injective
  apply Fin.ext
  change p x * m + (f x).val = p y * m + (f y).val at e
  rw [eq] at e
  exact Nat.add_left_cancel e

theorem times (hn : 1 ≤ n) (hd : n < d) :
    ∃ s : Bool × Site n d → ℕ, Sorted s profile ∧
      ∀ x y, s x ≤ s y → phase x.2 ≤ phase y.2 := by
  obtain ⟨s,hs,h⟩ := serial (fun x : Bool × Site n d => phase x.2)
  have hi : d ≤ n * (d*d) := by
    have := Nat.mul_le_mul_left d (show 1 ≤ d by omega)
    rw [Nat.mul_one] at this
    exact this.trans (Nat.le_mul_of_pos_left _ hn)
  refine ⟨s, ⟨hs, ?_⟩, h⟩
  intro x y e
  have le : phase x.2 ≤ phase y.2 := h x y e
  unfold profile
  split <;> split <;> omega

end Arrivals

#print axioms Arrivals.Pair
#print axioms Arrivals.Back
#print axioms Arrivals.Other
#print axioms Arrivals.Site
#print axioms Arrivals.cross
#print axioms Arrivals.within
#print axioms Arrivals.board
#print axioms Arrivals.mirror
#print axioms Arrivals.phase
#print axioms Arrivals.profile
#print axioms Arrivals.serial
#print axioms Arrivals.times
