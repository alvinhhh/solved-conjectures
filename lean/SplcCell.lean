import SplcLabel

/-! Polynomial-size certificates using only integers and the rational labels. -/
namespace SplcMarket.Table

open Market KuhnGrid

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty K] {n p : ℕ}
    (D : Table I J K) (e : Key I J K ≃ Fin n)

/-- The vertices are ordered along an increasing unit chain, and `a`
indicates which vertex carries label `n`. -/
def cell (v : Fin (n+1) → Fin n → Fin (p+1)) (a : Fin (n+1)) : Bool :=
  decide ((∀ i j, v i = v j → i = j) ∧
    (∀ i : Fin n, ∀ t : Fin n,
      (v (Fin.ofNat _ i.val) t).val ≤ (v (Fin.ofNat _ (i.val+1)) t).val ∧
      (v (Fin.last n) t).val ≤ (v 0 t).val + 1) ∧
    (∀ r : Fin (n+1), ∃ b, D.label e (v b) = r.val) ∧ D.label e (v a) = n)

variable [LinearOrder K] {D} {ε : ℚ} (h : D.Valid) (he : 0 < ε)

theorem Valid.cell_iff (v : Fin (n+1) → Fin n → Fin (D.resolution ε+1))
    (a : Fin (n+1)) :
    D.cell e v a = true ↔
      complete_simplex (h.cube he e) n v ∧ (h.cube he e).RL (v a) = n := by
  rw [cell,decide_eq_true_eq]
  simp only [h.label_eq e he]
  constructor
  · rintro ⟨hi,hs,hc,ha⟩
    have hv : simplex (h.cube he e) n v :=
      ⟨fun _ _ hij => hi _ _ hij,fun i hlt => hs ⟨i,hlt⟩⟩
    refine ⟨(complete_simplex_iff (SC := h.cube he e) n v hv).mpr ?_,ha⟩
    exact fun c hle => hc ⟨c,Nat.lt_succ_of_le hle⟩
  · rintro ⟨hv,ha⟩
    have hc := (complete_simplex_iff (SC := h.cube he e) n v hv.1).mp hv
    exact ⟨fun _ _ hxy => hv.1.1 hxy,fun i => hv.1.2 i.val i.isLt,
      fun r => hc r.val (Nat.le_of_lt_succ r.isLt),ha⟩

theorem Valid.cell_exists (h : D.Valid) (he : 0 < ε) (e : Key I J K ≃ Fin n) :
    ∃ (v : Fin (n+1) → Fin n → Fin (D.resolution ε+1)) (a : Fin (n+1)),
      D.cell e v a = true := by
  obtain ⟨v,hv,a,ha⟩ := h.complete he e
  exact ⟨v,a,(h.cell_iff e he v a).mpr ⟨hv,ha⟩⟩

end SplcMarket.Table

#print axioms SplcMarket.Table.cell
#print axioms SplcMarket.Table.Valid.cell_iff
#print axioms SplcMarket.Table.Valid.cell_exists
