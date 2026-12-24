import BackupGame
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum

/-! A board specifies lines of k colours and branches between points.
The graph has opposite signs at the ends of each direct line edge.
A branch gives a direct line edge in its own colour and a two-step
connection in each other colour. -/
namespace Backup
open scoped Classical

structure Board (k : ℕ) (P L : Type) where
  line : P → Fin k → L
  sign : L → Bool
  color : L → Fin k
  parallel : ∀ v i j, sign (line v i) = sign (line v j)
  hue : ∀ v i, color (line v i) = i
  branch : P → Fin k → P → Prop
  reverse : ∀ {v i w}, branch v i w → branch w i v
  cross : L → L → Prop
  flip : ∀ {a b}, cross a b → cross b a
  opposite : ∀ {a b}, cross a b → sign a ≠ sign b
  aligned : ∀ {a b}, cross a b → color a = color b
  direct : ∀ {v i w}, branch v i w → cross (line v i) (line w i)
  indirect : ∀ {v i w}, branch v i w → ∀ j, j ≠ i → ¬ cross (line v j) (line w j)

variable {k : ℕ} {P L : Type}
namespace Board
variable (B : Board k P L)

abbrev Road := {a : P × Fin k × P // B.branch a.1 a.2.1 a.2.2}
abbrev Arch := {a : L × L // B.sign a.1 ≠ B.sign a.2 ∧ ¬ B.cross a.1 a.2}
abbrev Gate := {a : L × L // B.sign a.1 = false ∧ ¬ B.cross a.1 a.2}

inductive Node where
  | pt (v : P)
  | ln (a : L)
  | hub
  | mid (e : B.Road)
  | post (a : L)
  | arch (f : B.Arch)
  | guard (a : L)
  | link (f : B.Gate)

noncomputable section
deriving instance Fintype for Node
end

open Node

/-- Each orientation of a road or arch has its own intermediate vertex. -/
inductive Edge : B.Node → B.Node → Prop where
  | inc (v : P) (i : Fin k) : Edge (.pt v) (.ln (B.line v i))
  | roadL (e : B.Road) : Edge (.mid e) (.pt e.val.1)
  | roadR (e : B.Road) : Edge (.mid e) (.pt e.val.2.2)
  | postHub (a : L) : Edge (.post a) .hub
  | postLine (a : L) : Edge (.post a) (.ln a)
  | archL (f : B.Arch) : Edge (.arch f) (.ln f.val.1)
  | archR (f : B.Arch) : Edge (.arch f) (.ln f.val.2)
  | direct {a b : L} (h : B.cross a b) : Edge (.ln a) (.ln b)
  | watch (a : L) : Edge (.guard a) .hub
  | cover {a b : L} (ha : B.sign a = false) (h : B.cross a b) : Edge (.guard a) (.ln b)
  | linkGuard (f : B.Gate) : Edge (.link f) (.guard f.val.1)
  | linkLine (f : B.Gate) : Edge (.link f) (.ln f.val.2)

def graph : SimpleGraph B.Node where
  Adj x y := B.Edge x y ∨ B.Edge y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by
    intro x h
    have g : B.Edge x x := h.elim id id
    cases g with
    | direct h => exact B.opposite h rfl⟩

variable {B} {x y : B.Node}

theorem Edge.adj (e : B.Edge x y) : B.graph.Adj x y := Or.inl e

theorem Edge.near (e : B.Edge x y) : Near B.graph x y := Or.inr e.adj

theorem Edge.back (e : B.Edge x y) : Near B.graph y x := e.near.symm

end Board
end Backup

#print axioms Backup.Board
#print axioms Backup.Board.Road
#print axioms Backup.Board.Arch
#print axioms Backup.Board.Gate
#print axioms Backup.Board.Node
#print axioms Backup.Board.Edge
#print axioms Backup.Board.graph
#print axioms Backup.Board.Edge.adj
#print axioms Backup.Board.Edge.near
#print axioms Backup.Board.Edge.back
