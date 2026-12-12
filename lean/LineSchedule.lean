import LineLength

/-! The directed bit-string problem on the original buyer schedules.
No oracle for a continuous equilibrium is used in either local move. -/
namespace SplcMarket.Schedule
open KuhnLine Market
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  {n m : ℕ} {S : Schedule I J m} {ε : ℚ}

/-- The word length is fixed before the endpoint is supplied. -/
def length (S : Schedule I J m) (ε : ℚ) (n : ℕ) :=
  letI : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  Code.width n (S.pieces.common.resolution ε)

def Valid.problem (h : S.Valid) (he : 0 < ε)
    (e : Key I J (Fin S.pieces.width) ≃ Fin n) : Instance (S.length ε n) :=
  letI : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  h.pieces_valid.common_valid.line he e

def Valid.recover [DecidableEq I] (h : S.Valid) (he : 0 < ε)
    (e : Key I J (Fin S.pieces.width) ≃ Fin n) (u : I) (w : Bits (S.length ε n)) :
    (J → ℚ) × (I → J → ℚ) :=
  letI : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  h.pieces_valid.common_valid.readout he e u w

theorem Valid.directed [DecidableEq I] (h : S.Valid) (he : 0 < ε)
    (e : Key I J (Fin S.pieces.width) ≃ Fin n) (u : I) :
    let G := h.problem he e
    G.Begins ∧ (∃ w, G.Solves w) ∧ ∀ w, G.Solves w →
      let r := h.recover he e u w
      S.pieces.verify ε r.1 r.2 = true ∧
      S.Equilibrium ε (fun j => r.1 j) (fun i j => r.2 i j) ∧ S.pieces.Size ε r.1 r.2 := by
  let : NeZero S.pieces.width := ⟨S.pieces.width_pos.ne'⟩
  have h₀ := h.pieces_valid.common_valid.begin_line he e
  refine ⟨h₀,Instance.exists_solution _ h₀,?_⟩
  intro w a
  have hv := h.pieces_valid.common_valid.solution_report he e u a
  have h' := (h.pieces_valid.verify_iff ε _ _).mp hv
  exact ⟨hv,(h.equivalent ε _ _).mp h'.1,h'.2⟩

def coordinateOrder (N M k : ℕ) :
    Key (Fin N) (Fin M) (Fin k) ≃ Fin (N*(M*k)+(N+N*M)) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

end SplcMarket.Schedule

#print axioms SplcMarket.Schedule.length
#print axioms SplcMarket.Schedule.Valid.problem
#print axioms SplcMarket.Schedule.Valid.recover
#print axioms SplcMarket.Schedule.Valid.directed
#print axioms SplcMarket.Schedule.coordinateOrder
