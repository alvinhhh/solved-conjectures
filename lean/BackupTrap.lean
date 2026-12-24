import BackupBoard

namespace Backup.Board
open Finset Node
variable {k : ℕ} {P L : Type} (B : Board k P L)

/-- All cases at the robber's turn, after a team has moved. -/
def Trap (p : Fin k → B.Node) (v : B.Node) : Prop :=
  ∀ w, Near B.graph v w → Win B.graph false univ p w

/-- The cops can be assigned bijectively to the incident lines. -/
def Guarded (p : Fin k → B.Node) (v : P) : Prop :=
  ∃ e : Equiv.Perm (Fin k), ∀ i, Near B.graph (p (e i)) (.ln (B.line v i))

def PointPlay : Prop := ∀ (p : Fin k → B.Node) (v : P), B.Guarded p v → B.Trap p (.pt v)

def SpanPlay : Prop := ∀ (p : Fin k → B.Node) (e : B.Road) (i j : Fin k), i ≠ j →
  Near B.graph (p i) (.pt e.val.1) → Near B.graph (p j) (.pt e.val.2.2) →
  B.Trap p (.mid e)

def LinePlay : Prop := ∀ (p : Fin k → B.Node) (a : L) (i : Fin k),
  Near B.graph (p i) (.ln a) → (∀ j, j ≠ i → p j = .hub) → B.Trap p (.ln a)

variable {B} {p q : Fin k → B.Node} {x : B.Node}

theorem Trap.move (h : B.Trap q x) (step : ∀ i, Near B.graph (p i) (q i)) :
    Win B.graph false univ p x := by
  refine Win.play q (fun i _ => step i) ?_
  intro y hy T hT
  rcases hT with hT | ⟨bad, _⟩
  · subst T
    exact h y hy
  · contradiction

theorem catchAt (i : Fin k) (near : Near B.graph (p i) x) :
    Win B.graph false univ p x := Win.take i (mem_univ _) near

end Backup.Board

#print axioms Backup.Board.Trap
#print axioms Backup.Board.Guarded
#print axioms Backup.Board.PointPlay
#print axioms Backup.Board.SpanPlay
#print axioms Backup.Board.LinePlay
#print axioms Backup.Board.Trap.move
#print axioms Backup.Board.catchAt
