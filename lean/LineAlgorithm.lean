import LineInteger

namespace SplcMarket.Schedule
open KuhnLine Market
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [DecidableEq I] [DecidableEq J] {n m : ℕ} {S : Schedule I J m} {ε : ℚ}
  (h : S.Valid) (he : 0 < ε) (e : Key I J (Fin S.pieces.width) ≃ Fin n)

/-- A pair of local functions on fixed-length strings. -/
def Valid.walk (h : S.Valid) (he : 0 < ε) (e : Key I J (Fin S.pieces.width) ≃ Fin n) :
    Instance (S.length ε n) :=
  letI : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  let pair := h.pieces_valid.common_valid.moves he e
  ⟨fun w => (pair w).1,fun w => (pair w).2⟩

def Valid.output (h : S.Valid) (he : 0 < ε) (e : Key I J (Fin S.pieces.width) ≃ Fin n)
    (u : I) (w : Bits (S.length ε n)) : (J → ℚ) × (I → J → ℚ) :=
  letI : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  h.pieces_valid.common_valid.integerRead he e u w

omit [DecidableEq I] in
theorem Valid.walk_eq : h.walk he e = h.problem he e := by
  let : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  let t := h.pieces_valid.common_valid
  have a : (fun w => (t.moves he e w).1) = (t.line he e).pred :=
    funext fun w => congrArg Prod.fst (t.moves_eq he e w)
  have b : (fun w => (t.moves he e w).2) = (t.line he e).succ :=
    funext fun w => congrArg Prod.snd (t.moves_eq he e w)
  exact congrArg₂ (@Instance.mk (S.length ε n)) a b

theorem Valid.output_eq (u : I) (w : Bits (S.length ε n)) :
    h.output he e u w = h.recover he e u w := by
  let : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  exact h.pieces_valid.common_valid.integer_eq he e u w

/-- Every permitted answer to the directed problem gives an accepted
finite report for the original schedules, against all real alternatives. -/
theorem Valid.end_of_line (u : I) :
    let G := h.walk he e
    G.Begins ∧ (∃ w, G.Solves w) ∧ ∀ w, G.Solves w →
      let r := h.output he e u w
      S.pieces.verify ε r.1 r.2 = true ∧
      S.Equilibrium ε (fun j => r.1 j) (fun i j => r.2 i j) ∧ S.pieces.Size ε r.1 r.2 := by
  simp only [h.walk_eq,h.output_eq]
  exact h.directed he e u

end SplcMarket.Schedule

#print axioms SplcMarket.Schedule.Valid.walk
#print axioms SplcMarket.Schedule.Valid.output
#print axioms SplcMarket.Schedule.Valid.walk_eq
#print axioms SplcMarket.Schedule.Valid.output_eq
#print axioms SplcMarket.Schedule.Valid.end_of_line
