import BackupGraph
import BackupLocal
import BackupLine
import BackupOpen
import BackupPoint
import BackupExits
import BackupRoutes
import BackupEscape
import BackupOne

/-! Finite witnesses for the two pursuit numbers. -/
namespace Backup
open Finset
open scoped Classical

namespace Board
variable {k : ℕ} {P L : Type} [Fintype P] {B : Board k P L}

noncomputable def Frame.shelter (D : B.Frame) (hk : 2 ≤ k) : Shelter B.graph k where
  points := univ.image (@Node.pt k P L B)
  many := by
    rw [card_image_of_injective _ (fun _ _ e => Node.pt.inj e),card_univ]
    exact D.many
  start := D.start hk
  line v i := match v with
    | .pt p => .ln (B.line p i)
    | _ => .hub
  zone v i x := match v with
    | .pt p => B.Zone p i x
    | _ => False
  post := by
    intro x hx i
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact (Edge.inc v i).adj
  contains := by
    intro x hx i y ne near
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact Or.inl ⟨ne,near⟩
  disjoint := by
    intro x hx i j y
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact D.disjoint v i j y
  exits := by
    intro x hx i
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact D.exits v i
  routes := by
    intro x hx i
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact D.routes v i

theorem Frame.exact (D : B.Frame) (hk : 2 ≤ k) :
    Exact B.graph false k ∧ Exact B.graph true (2*k) := by
  have point := B.point_play hk
  exact (D.shelter hk).both (B.ordinary hk point B.span_play (B.line_play hk point))

end Board

/-- Brendle, Lacaze-Masmonteil and Ueckerdt, Question 7.1. -/
theorem question_7_1 (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ (∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) ∧
      Exact G false k ∧ Exact G true (2*k) := by
  rcases hk.eq_or_lt with e | h
  · subst k
    exact one_pair
  let B := Grid.layout k
  exact ⟨B.Node, inferInstance, B.graph, B.joined h, B.triangle_free, (Grid.frame k h).exact h⟩

end Backup

#print axioms Backup.Board.Frame.shelter
#print axioms Backup.Board.Frame.exact
#print axioms Backup.question_7_1
