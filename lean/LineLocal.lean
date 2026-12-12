import LineAlgorithm

/-! Two evaluators for the same search instance. The rational form
avoids recomputing the clearing denominator in the interpreter.
The integer form allows the circuit to share that constant. -/
namespace SplcMarket.Schedule
open KuhnLine Market
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  {n m : ℕ} {S : Schedule I J m} {ε : ℚ} (h : S.Valid) (he : 0 < ε)
  (e : Key I J (Fin S.pieces.width) ≃ Fin n)

def Valid.neighbors (h : S.Valid) (he : 0 < ε) (e : Key I J (Fin S.pieces.width) ≃ Fin n) :
    Bits (S.length ε n) → Bits (S.length ε n) × Bits (S.length ε n) :=
  letI : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  let t := h.pieces_valid.common_valid
  Code.both (t.paint he e) (t.resolution_pos he)

def Valid.cached (h : S.Valid) (he : 0 < ε) (e : Key I J (Fin S.pieces.width) ≃ Fin n) :
    Instance (S.length ε n) :=
  ⟨fun w => (h.neighbors he e w).1,fun w => (h.neighbors he e w).2⟩

theorem Valid.cached_eq [DecidableEq J] : h.cached he e = h.walk he e := by
  let : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  simp only [cached,neighbors,walk,Table.Valid.moves,Table.Valid.paint_eq]

end SplcMarket.Schedule

#print axioms SplcMarket.Schedule.Valid.neighbors
#print axioms SplcMarket.Schedule.Valid.cached
#print axioms SplcMarket.Schedule.Valid.cached_eq
