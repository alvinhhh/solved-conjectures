import BackupBoard

/-! Incidence conditions for the robber strategy. -/
namespace Backup.Board
open Finset
open scoped Classical
variable {k : ℕ} {P L : Type} (B : Board k P L)

def Beside (a : L) (w : P) : Prop := ∃ j, a = B.line w j

def LocalPoint (u w : P) : Prop :=
  u = w ∨ (∃ j, B.line u j = B.line w j) ∨ ∃ j, B.branch u j w

def LocalLine (a : L) (w : P) : Prop :=
  B.Beside a w ∨ ∃ j, B.cross a (B.line w j)

/-- Four k targets in each direction. Their neighborhoods are measured
in the incidence board before introducing the auxiliary vertices. -/
structure Frame [Fintype P] where
  many : 4*k*k ≤ Fintype.card P
  rows : ∀ v i, ∃ F : Finset P, F.card = 2*k ∧ ∀ w, w ∈ F ↔ B.line w i = B.line v i
  separate : ∀ v u i j, i ≠ j → B.line v i = B.line u i → B.line v j = B.line u j → v = u
  targets : P → Fin k → Finset P
  count : ∀ v i, (targets v i).card = 4*k
  step : ∀ v i, ∀ w ∈ targets v i, B.branch v i w
  sparse : ∀ v i a, ∀ w ∈ targets v i, ∀ u ∈ targets v i,
    B.Beside a w → B.Beside a u → w = u
  point : ∀ v i x, x ≠ v → ∃ A : Finset P, A.card ≤ 2 ∧
    ∀ w ∈ targets v i, B.LocalPoint x w → w ∈ A
  lines : ∀ v i a, a ≠ B.line v i → ∃ A : Finset P, A.card ≤ 2 ∧
    ∀ w ∈ targets v i, B.LocalLine a w → w ∈ A

def Zone (v : P) (i : Fin k) (x : B.Node) : Prop :=
  (x ≠ .pt v ∧ Near B.graph x (.ln (B.line v i))) ∨ x = .guard (B.line v i)

end Backup.Board

#print axioms Backup.Board.Beside
#print axioms Backup.Board.LocalPoint
#print axioms Backup.Board.LocalLine
#print axioms Backup.Board.Frame
#print axioms Backup.Board.Zone
