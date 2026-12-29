import BobValues
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
set_option warningAsError true
namespace BobGame

noncomputable section
open scoped Classical

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]

/-- Parts are the fibres of π. Distinct fibres are completely joined.
A vertex assigned none has yet to be coloured. -/
def Proper (π : V → I) (x : V → Option C) : Prop :=
  ∀ u w c, x u = some c → x w = some c → π u = π w

def Legal (π : V → I) (x : V → Option C) (v : V) (c : C) : Prop :=
  x v = none ∧ ∀ w, x w = some c → π w = π v

def paint (x : V → Option C) (v : V) (c : C) : V → Option C :=
  fun w => if w = v then some c else x w

def Blocked (π : V → I) (x : V → Option C) : Prop :=
  ∃ v, x v = none ∧ ∀ c, ¬ Legal π x v c

def blanks (x : V → Option C) : Finset V :=
  Finset.univ.filter (fun v => x v = none)

def unused (x : V → Option C) : Finset C :=
  Finset.univ.filter (fun c => ∀ v, x v ≠ some c)

def fibre (π : V → I) (i : I) : Finset V :=
  Finset.univ.filter (fun v => π v = i)

def Opened (π : V → I) (x : V → Option C) (i : I) : Prop :=
  ∃ v c, π v = i ∧ x v = some c

def closedParts (π : V → I) (x : V → Option C) : Finset I :=
  Finset.univ.filter (fun i => ¬Opened π x i)

def sizes (π : V → I) (x : V → Option C) : Parts :=
  (closedParts π x).val.map (fun i => (fibre π i).card)

def poolSites (π : V → I) (x : V → Option C) : Finset V :=
  (blanks x).filter (fun v => Opened π x (π v))

def holes (π : V → I) (x : V → Option C) (i : I) : ℕ :=
  ((blanks x).filter (fun v => π v = i)).card

/-- The four lines of the proposed rule. The previous part, when
present, is the part in which Alice just played. -/
def Pick (π : V → I) (x : V → Option C) (prev : Option I) (v : V) : Prop :=
  if ∃ w ∈ poolSites π x, prev = some (π w) then
    v ∈ poolSites π x ∧ prev = some (π v)
  else if (poolSites π x).Nonempty then
    v ∈ poolSites π x ∧ ∀ w ∈ poolSites π x, holes π x (π v) ≤ holes π x (π w)
  else if ∃ i ∈ closedParts π x, 3 ≤ (fibre π i).card then
    π v ∈ closedParts π x ∧ ∀ i ∈ closedParts π x, (fibre π i).card ≤ (fibre π (π v)).card
  else
    π v ∈ closedParts π x ∧ ∀ i ∈ closedParts π x, (fibre π (π v)).card ≤ (fibre π i).card

def Prescribed (π : V → I) (x : V → Option C) (prev : Option I) (v : V) (c : C) : Prop :=
  Legal π x v c ∧ Pick π x prev v ∧ ((unused x).Nonempty → c ∈ unused x)

/-- Game tree with enough moves left to colour every blank. Bob wins
at once on a blocked vertex and loses at a complete board. On his
turn either he chooses freely, or all prescribed ties have to win. -/
def Win (π : V → I) (policy : Bool) :
    ℕ → Bool → Option I → (V → Option C) → Prop
  | 0, _, _, x => Blocked π x
  | n+1, bob, prev, x => Blocked π x ∨ ((blanks x).Nonempty ∧
    if bob then
      if policy then
        (∃ v c, Prescribed π x prev v c) ∧
        ∀ v c, Prescribed π x prev v c → Win π policy n false none (paint x v c)
      else
        ∃ v c, Legal π x v c ∧ Win π policy n false none (paint x v c)
    else
      ∀ v c, Legal π x v c → Win π policy n true (some (π v)) (paint x v c))

end
end BobGame
