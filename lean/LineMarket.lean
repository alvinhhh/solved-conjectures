import LineChain
import SplcCertificate

/-! A directed path endpoint yields an accepted rational price report. -/
namespace SplcMarket.Table
open KuhnLine Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] [LinearOrder K]
  {n : ℕ} {D : Table I J K} {ε : ℚ} (h : D.Valid) (he : 0 < ε)
  (e : Key I J K ≃ Fin n)

def Valid.paint (h : D.Valid) (he : 0 < ε) (e : Key I J K ≃ Fin n) :
    Paint n (D.resolution ε) where
  color := D.label e
  bound := fun v => by rw [h.label_eq e he]; exact ((h.cube he e).rl_proper v).1
  low := fun v j hz => by
    rw [h.label_eq e he]
    exact (((h.cube he e).rl_proper v).2 j).1 (Fin.ext hz)
  high := fun v j hz => by
    rw [h.label_eq e he]
    exact (((h.cube he e).rl_proper v).2 j).2 hz

omit [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K]
    [LinearOrder K] in
theorem positive_dimension (e : Key I J K ≃ Fin n) (u : I) : 0 < n :=
  Nat.zero_lt_of_lt (e (Sum.inr (Sum.inl u))).isLt

theorem Valid.answer_cell (v : Node (D.resolution ε))
    (hn : 0 < n)
    (a : let G := (h.paint he e).path (h.resolution_pos he)
         Answer (G.follow 1) (G.follow (-1)) G.origin v) :
    ∃ (w : Fin (n+1) → Point n (D.resolution ε)) (i : Fin (n+1)),
      D.cell e w i = true ∧ w i = (h.paint he e).read v := by
  obtain ⟨b,rfl,c⟩ := (h.paint he e).top_cell (h.resolution_pos he) hn a
  refine ⟨b.vertex n,pick (b.labels (h.paint he e)),?_,rfl⟩
  rw [cell,decide_eq_true_eq]
  refine ⟨fun _ _ eq => b.distinct _ c eq,b.chain,?_,congrArg Fin.val (pick_color c)⟩
  intro r
  obtain ⟨j,hj⟩ := c.2 r
  exact ⟨j,congrArg Fin.val hj⟩

theorem Valid.answer_report [DecidableEq I] (u : I) (v : Node (D.resolution ε))
    (a : let G := (h.paint he e).path (h.resolution_pos he)
         Answer (G.follow 1) (G.follow (-1)) G.origin v) :
    let x := coordinates e ((h.paint he e).read v)
    D.verify ε (D.roundedAmount ε x) (D.roundedPrice ε x u) = true := by
  obtain ⟨w,i,t,z⟩ := h.answer_cell he e v (positive_dimension e u) a
  have r := (h.certificate he e u).2 w i t
  rw [z] at r
  exact r

end SplcMarket.Table

#print axioms SplcMarket.Table.Valid.paint
#print axioms SplcMarket.Table.positive_dimension
#print axioms SplcMarket.Table.Valid.answer_cell
#print axioms SplcMarket.Table.Valid.answer_report
