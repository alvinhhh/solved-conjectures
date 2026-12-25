import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Defs
import Mathlib.Logic.Equiv.Basic

namespace TwinTrade

def CyclicOn {I : Type} (f : I → I) : Prop :=
  ∀ Q : I → Prop, (∀ i, Q i ↔ Q (f i)) → ∀ i j, Q i ↔ Q j

def flip {P : Type} (u : P × Bool) : P × Bool := (u.1, !u.2)

structure Pattern (I P : Type) where
  nxt : I ≃ I
  sw : I → I
  idx : P × Bool → I
  idx_inj : Function.Injective idx
  swap : ∀ u, sw (idx u) = idx (flip u)
  other : ∀ i, sw i ≠ i → ∃ u, idx u = i
  apart : ∀ u, nxt (idx u) ≠ idx (flip u)
  step : ∀ i, nxt i ≠ i
  cycle : CyclicOn nxt
  new_cycle : CyclicOn (fun i => nxt (sw i))

abbrev Row (I P : Type) := Bool ⊕ I ⊕ P
abbrev Label (I : Type) := Bool × I
abbrev Cell (I P : Type) := I ⊕ I ⊕ I ⊕ I ⊕ I ⊕ (P × Bool)

variable {I P : Type}

def row : Cell I P → Row I P
  | .inl _ => .inl false
  | .inr (.inl _) => .inl false
  | .inr (.inr (.inl i)) => .inr (.inl i)
  | .inr (.inr (.inr (.inl i))) => .inr (.inl i)
  | .inr (.inr (.inr (.inr (.inl _)))) => .inl true
  | .inr (.inr (.inr (.inr (.inr u)))) => .inr (.inr u.1)

def col (p : Pattern I P) : Cell I P → Label I
  | .inl i => (true,i)
  | .inr (.inl i) => (false,i)
  | .inr (.inr (.inl i)) => (false,i)
  | .inr (.inr (.inr (.inl i))) => (true,i)
  | .inr (.inr (.inr (.inr (.inl i)))) => (false,i)
  | .inr (.inr (.inr (.inr (.inr u)))) => (false,p.idx u)

def white (p : Pattern I P) : Cell I P → Label I
  | .inl i => (false,i)
  | .inr (.inl i) => (true,i)
  | .inr (.inr (.inl i)) => (false,i)
  | .inr (.inr (.inr (.inl i))) => (true,i)
  | .inr (.inr (.inr (.inr (.inl i)))) => (false,p.nxt i)
  | .inr (.inr (.inr (.inr (.inr u)))) => (false,p.nxt (p.sw (p.idx u)))

def black (p : Pattern I P) : Cell I P → Label I
  | .inl i => (true,i)
  | .inr (.inl i) => (false,p.nxt (p.sw i))
  | .inr (.inr (.inl i)) => (true,i)
  | .inr (.inr (.inr (.inl i))) => (false,i)
  | .inr (.inr (.inr (.inr (.inl i)))) => (false,i)
  | .inr (.inr (.inr (.inr (.inr u)))) => (false,p.nxt (p.idx u))

variable {T K : Type}

/-- Every two coordinates determine the cell, and both colors have the same projections. -/
def Pairs (p : Pattern I P) : Prop :=
  Function.Injective (fun x => (row x, col p x)) ∧
  Function.Injective (fun x => (row x, white p x)) ∧
  Function.Injective (fun x => (row x, black p x)) ∧
  Function.Injective (fun x => (col p x, white p x)) ∧
  Function.Injective (fun x => (col p x, black p x)) ∧
  (∀ x, white p x ≠ black p x) ∧
  (∀ r s, (∃ x, row x = r ∧ white p x = s) ↔ ∃ x, row x = r ∧ black p x = s) ∧
  (∀ c s, (∃ x, col p x = c ∧ white p x = s) ↔ ∃ x, col p x = c ∧ black p x = s) ∧
  Function.Surjective (row : Cell I P → Row I P) ∧
  Function.Surjective (col p) ∧ Function.Surjective (white p)

def Link (p : Pattern I P) (key : Cell I P → K) (Q : Cell I P → Prop) : Prop :=
  ∀ x y, key x = key y → black p x = white p y → (Q x ↔ Q y)

def OneCycle (p : Pattern I P) (key : Cell I P → K) : Prop :=
  ∀ Q, Link p key Q → ∀ x y, key x = key y → (Q x ↔ Q y)

def SymbolCycles (p : Pattern I P) : Prop :=
  ∀ Q : Cell I P → Prop,
    (∀ x y z, row x = row y → white p x = black p y → col p y = col p z →
       black p y = white p z → (Q x ↔ Q z)) →
    ∀ x z, white p x = white p z → (Q x ↔ Q z)

def Connected (p : Pattern I P) : Prop :=
  ∀ Q, Link p row Q → Link p (col p) Q → ∀ x y, Q x ↔ Q y

def Embeds (p : Pattern I P) (G : Type) [AddCommGroup G] : Prop :=
  ∃ (r : Row I P → G) (c s : Label I → G),
    Function.Injective r ∧ Function.Injective c ∧ Function.Injective s ∧
    ∀ x : Cell I P, r (row x) + c (col p x) + s (white p x) = 0

end TwinTrade

#print axioms TwinTrade.CyclicOn
#print axioms TwinTrade.flip
#print axioms TwinTrade.Pattern
#print axioms TwinTrade.Row
#print axioms TwinTrade.Label
#print axioms TwinTrade.Cell
#print axioms TwinTrade.row
#print axioms TwinTrade.col
#print axioms TwinTrade.white
#print axioms TwinTrade.black
#print axioms TwinTrade.Pairs
#print axioms TwinTrade.Link
#print axioms TwinTrade.OneCycle
#print axioms TwinTrade.SymbolCycles
#print axioms TwinTrade.Connected
#print axioms TwinTrade.Embeds
