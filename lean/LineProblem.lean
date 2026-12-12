import LineBits
import LineMarket

/-! Directed functions with the zero word as the designated start.
The solution condition also admits sources away from zero. -/
namespace KuhnLine

abbrev Bits (w : ℕ) := Fin w → Bool

structure Instance (w : ℕ) where
  pred : Bits w → Bits w
  succ : Bits w → Bits w

namespace Instance
variable {w : ℕ} (G : Instance w)

def Begins : Prop :=
  let z : Bits w := fun _ => false
  G.pred z = z ∧ G.succ z ≠ z ∧ G.pred (G.succ z) = z

def Solves (x : Bits w) : Prop := Answer G.pred G.succ (fun _ => false) x

theorem exists_solution (h : G.Begins) : ∃ x, G.Solves x := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨x,_,e⟩ := finite_line _ _ _ a b c
  exact ⟨x,Or.inl e⟩

end Instance
end KuhnLine

namespace SplcMarket.Table
open KuhnLine Market
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] [LinearOrder K]
  {n : ℕ} {D : Table I J K} {ε : ℚ} (h : D.Valid) (he : 0 < ε)
  (e : Key I J K ≃ Fin n)

def Valid.line (h : D.Valid) (he : 0 < ε) (e : Key I J K ≃ Fin n) :
    Instance (Code.width n (D.resolution ε)) :=
  let f := h.paint he e
  let hp := h.resolution_pos he
  ⟨Code.neighbor f hp 1,Code.neighbor f hp (-1)⟩

def Valid.readout [DecidableEq I] (h : D.Valid) (he : 0 < ε)
    (e : Key I J K ≃ Fin n) (u : I) (w : Bits (Code.width n (D.resolution ε))) :
    (J → ℚ) × (I → J → ℚ) :=
  let v := Code.parse (h.resolution_pos he) w
  let x := coordinates e ((h.paint he e).read v)
  (D.roundedAmount ε x,D.roundedPrice ε x u)

theorem Valid.begin_line : (h.line he e).Begins := by
  obtain ⟨u⟩ : Nonempty I := inferInstance
  exact Code.start (h.paint he e) (h.resolution_pos he) (positive_dimension e u)

theorem Valid.solution_report [DecidableEq I] (u : I) {w : Bits (Code.width n (D.resolution ε))}
    (a : (h.line he e).Solves w) :
    let r := h.readout he e u w
    D.verify ε r.1 r.2 = true :=
  h.answer_report he e u _ (Code.answer (h.paint he e) (h.resolution_pos he) a)

end SplcMarket.Table

#print axioms KuhnLine.Bits
#print axioms KuhnLine.Instance
#print axioms KuhnLine.Instance.Begins
#print axioms KuhnLine.Instance.Solves
#print axioms KuhnLine.Instance.exists_solution
#print axioms SplcMarket.Table.Valid.line
#print axioms SplcMarket.Table.Valid.readout
#print axioms SplcMarket.Table.Valid.begin_line
#print axioms SplcMarket.Table.Valid.solution_report
