import BobBoard
import BobCompare

set_option autoImplicit false
set_option warningAsError true
namespace BobGame
noncomputable section
open scoped Classical
variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]

/-- The palette cost of a position, measured in *new* colours. -/
def need (s : Scores) (π : V → I) (x : V → Option C) (bob : Bool) : ℕ :=
  (sizes π x).card + if bob then s.B (sizes π x) (poolSites π x).card
    else s.A (sizes π x) (poolSites π x).card

def Short (s : Scores) (π : V → I) (x : V → Option C) (bob : Bool) : Prop :=
  (unused x).card < need s π x bob

structure PaintFacts (π : V → I) (x : V → Option C) : Prop where
  proper : ∀ v c, Legal π x v c → Proper π (paint x v c)
  count : ∀ v c, Legal π x v c → (blanks x).card = (blanks (paint x v c)).card + 1
  fresh : ∀ v c, Legal π x v c → c ∈ unused x →
    (unused x).card = (unused (paint x v c)).card + 1
  reuse : ∀ v c, Legal π x v c → c ∉ unused x →
    (unused x).card = (unused (paint x v c)).card
  legal : ∀ v c, x v = none → c ∈ unused x → Legal π x v c
  local_move : ∀ v, v ∈ poolSites π x → ∃ c, Legal π x v c ∧ c ∉ unused x
  new_move : ∀ v c, Legal π x v c → ¬Opened π x (π v) → c ∈ unused x

structure Projection (π : V → I) (x : V → Option C) : Prop where
  good : Good (sizes π x)
  liftPart : ∀ r U, sizes π x = r ::ₘ U →
    ∃ v, x v = none ∧ ¬Opened π x (π v) ∧ (fibre π (π v)).card = r
  pool_move : ∀ v c, Legal π x v c → Opened π x (π v) →
    sizes π (paint x v c) = sizes π x ∧
    (poolSites π x).card = (poolSites π (paint x v c)).card + 1
  opening : ∀ v c, Legal π x v c → ¬Opened π x (π v) →
    sizes π x = (fibre π (π v)).card ::ₘ sizes π (paint x v c) ∧
    (poolSites π (paint x v c)).card = (poolSites π x).card + ((fibre π (π v)).card - 1)

structure RuleFacts (π : V → I) (x : V → Option C) : Prop where
  stuck : Blocked π x ↔ sizes π x ≠ 0 ∧ (unused x).card = 0
  exists_move : ∀ prev, ¬Blocked π x → (blanks x).Nonempty → ∃ v c, Prescribed π x prev v c
  follows : ∀ prev v, Pick π x prev v → ¬Opened π x (π v) →
    (poolSites π x).card = 0 ∧ ∀ U, sizes π x = (fibre π (π v)).card ::ₘ U →
      RightSize (fibre π (π v)).card U

def AliceStep (s : Scores) (π : V → I) (x : V → Option C) : Prop :=
  Short s π x false ↔ ∀ v c, Legal π x v c → Short s π (paint x v c) true

def BobStep (s : Scores) (π : V → I) (x : V → Option C) : Prop :=
  (∀ v c, Legal π x v c → Short s π (paint x v c) false → Short s π x true) ∧
  (∀ prev v c, Prescribed π x prev v c → Short s π x true → Short s π (paint x v c) false)

end
end BobGame
