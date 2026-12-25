import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sets

/-! A fixed ranked alphabet with two nullary symbols, two unary symbols
and a binary symbol. The component identifiers are true and false. -/
namespace Blackboard

inductive Tree where
  | tip (c : Bool)
  | unary (c : Bool) (t : Tree)
  | fork (l r : Tree)

/-- One state symbol replaces the part of the input already processed.
A configuration can contain many occurrences of the same state. -/
inductive Term (Q : Type) where
  | state (q : Q)
  | tip (c : Bool)
  | unary (c : Bool) (t : Term Q)
  | fork (l r : Term Q)

def start {Q : Type} : Tree → Term Q
  | .tip c => .tip c
  | .unary c t => .unary c (start t)
  | .fork l r => .fork (start l) (start r)

/-- An ordinary nondeterministic bottom-up machine, with arbitrary
transition relations on a state set Q. -/
structure Machine (Q : Type) where
  tip : Bool → Q → Prop
  unary : Bool → Q → Q → Prop
  fork : Q → Q → Q → Prop
  final : Q → Prop

variable {Q : Type}

def possible (M : Machine Q) : Tree → Set Q
  | .tip c => {q | M.tip c q}
  | .unary c t => {q | ∃ x ∈ possible M t, M.unary c x q}
  | .fork l r => {q | ∃ x ∈ possible M l, ∃ y ∈ possible M r, M.fork x y q}

def Recognizable (L : Tree → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Machine Q), ∀ t, L t ↔ ∃ q ∈ possible M t, M.final q

/-- Two components on the same state set, with common final states. -/
structure System (Q : Type) where
  tip : Bool → Bool → Q → Prop
  unary : Bool → Bool → Q → Q → Prop
  fork : Bool → Q → Q → Q → Prop
  final : Q → Prop

/-- One step uses one rule of the selected component at one position. -/
inductive Step (D : System Q) (i : Bool) : Term Q → Term Q → Prop where
  | tip {c q} : D.tip i c q → Step D i (.tip c) (.state q)
  | unary {c x q} : D.unary i c x q → Step D i (.unary c (.state x)) (.state q)
  | fork {x y q} : D.fork i x y q → Step D i (.fork (.state x) (.state y)) (.state q)
  | under {c s t} : Step D i s t → Step D i (.unary c s) (.unary c t)
  | left {s t r} : Step D i s t → Step D i (.fork s r) (.fork t r)
  | right {s t l} : Step D i s t → Step D i (.fork l s) (.fork l t)

inductive Steps (D : System Q) : List Bool → Term Q → Term Q → Prop where
  | done (s) : Steps D [] s s
  | more {i w s t u} : Step D i s t → Steps D w t u → Steps D (i :: w) s u

inductive Mode where
  | exactK
  | atMost

def allowed (m : Mode) (k n : ℕ) : Prop := 0 < n ∧ n ≤ k ∧ (m = .exactK → n = k)

/-- Start in either component. Successive nonempty blocks must switch.
The last block obeys the same length restriction as every other block. -/
inductive Blocks (m : Mode) (k : ℕ) : Bool → List Bool → Prop where
  | stop (i) : Blocks m k i []
  | run {i n w} : allowed m k n → Blocks m k (!i) w →
      Blocks m k i (List.replicate n i ++ w)

def Accept (m : Mode) (k : ℕ) (D : System Q) (t : Tree) : Prop :=
  ∃ i w q, Blocks m k i w ∧ Steps D w (start t) (.state q) ∧ D.final q

/-- One state in both components. A tip or unary symbol is processed
by its own component, while the binary symbol uses true. -/
def exampleSystem : System Unit where
  tip i c _ := i = c
  unary i c _ _ := i = c
  fork i _ _ _ := i = true
  final _ := True

def chain (c : Bool) : ℕ → Tree
  | 0 => .tip c
  | n+1 => .unary c (chain c n)

/-- For k,n positive, the two chains have lengths (n+1)k-1 and nk,
counting their leaves. The binary root gives a final true step. -/
def input (k n : ℕ) : Tree := .fork (chain true ((n+1)*k-2)) (chain false (n*k-1))

end Blackboard

#print axioms Blackboard.Tree
#print axioms Blackboard.Term
#print axioms Blackboard.start
#print axioms Blackboard.Machine
#print axioms Blackboard.possible
#print axioms Blackboard.Recognizable
#print axioms Blackboard.System
#print axioms Blackboard.Step
#print axioms Blackboard.Steps
#print axioms Blackboard.Mode
#print axioms Blackboard.allowed
#print axioms Blackboard.Blocks
#print axioms Blackboard.Accept
#print axioms Blackboard.exampleSystem
#print axioms Blackboard.chain
#print axioms Blackboard.input
