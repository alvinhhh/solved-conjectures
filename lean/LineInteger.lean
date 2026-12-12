import LineTicks
import LineCache
import LineSchedule

/-! The natural-number implementation returns the same neighbors and
the same rational report on every bit string. -/
namespace SplcMarket.Table
open KuhnLine Market
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] [LinearOrder K] [DecidableEq J]
  {n : ℕ} {D : Table I J K} {ε : ℚ} (h : D.Valid) (he : 0 < ε)
  (e : Key I J K ≃ Fin n)

def Valid.naturalPaint (h : D.Valid) (he : 0 < ε) (e : Key I J K ≃ Fin n) :
    Paint n (D.resolution ε) where
  color := D.colorWord e
  bound v := by
    rw [h.color_eq e v (h.resolution_pos he)]
    exact (h.paint he e).bound v
  low v j z := by
    rw [h.color_eq e v (h.resolution_pos he)]
    exact (h.paint he e).low v j z
  high v j z := by
    rw [h.color_eq e v (h.resolution_pos he)]
    exact (h.paint he e).high v j z

theorem Valid.paint_eq : h.naturalPaint he e = h.paint he e := by
  have ext {f g : Paint n (D.resolution ε)} (a : f.color = g.color) : f = g := by
    cases f
    cases g
    cases a
    rfl
  exact ext (funext fun v => h.color_eq e v (h.resolution_pos he))

def Valid.moves (h : D.Valid) (he : 0 < ε) (e : Key I J K ≃ Fin n) :=
  Code.both (h.naturalPaint he e) (h.resolution_pos he)

theorem Valid.moves_eq (w : Bits (Code.width n (D.resolution ε))) :
    h.moves he e w = ((h.line he e).pred w,(h.line he e).succ w) := by
  rw [moves,h.paint_eq,Code.both_eq]
  rfl

variable [DecidableEq I]

def Valid.integerRead (h : D.Valid) (he : 0 < ε)
    (e : Key I J K ≃ Fin n) (u : I) (w : Bits (Code.width n (D.resolution ε))) :
    (J → ℚ) × (I → J → ℚ) :=
  let v := Code.parse (h.resolution_pos he) w
  let z := (h.naturalPaint he e).read v
  let Q := D.precisionQ ε
  let β := beta (Fintype.card J) D.B D.floorBudget D.peak ε
  (fun j => β * ((D.fundTicks e z Q j : ℚ) / Q),
   fun i j => (D.priceTicks e z Q u i j : ℚ) / Q)

theorem Valid.integer_eq (u : I) (w : Bits (Code.width n (D.resolution ε))) :
    h.integerRead he e u w = h.readout he e u w := by
  have hq : 0 < D.precisionQ ε := by
    rw [h.precision_cast ε]
    exact h.market.mesh_pos (h.market.accuracy_pos (Rat.cast_pos.mpr he))
  simp only [integerRead,h.paint_eq,readout,h.fund_ticks,D.price_ticks e _ u _ _ hq]
  rfl

end SplcMarket.Table

#print axioms SplcMarket.Table.Valid.naturalPaint
#print axioms SplcMarket.Table.Valid.paint_eq
#print axioms SplcMarket.Table.Valid.moves
#print axioms SplcMarket.Table.Valid.moves_eq
#print axioms SplcMarket.Table.Valid.integerRead
#print axioms SplcMarket.Table.Valid.integer_eq
