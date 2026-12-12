import LineInterface

/-! The two directed reductions use the same strings even when the
market was first constructed on named finite sets. -/
namespace SplcMarket.Schedule

variable {I J : Type} {N M k : ℕ} (S : Schedule I J k) (u : I ≃ Fin N) (v : J ≃ Fin M)

def number : Schedule (Fin N) (Fin M) k where
  B := S.B
  budget i := S.budget (u.symm i)
  len i j := S.len (u.symm i) (v.symm j)
  rate i j := S.rate (u.symm i) (v.symm j)

theorem number_valid [Fintype I] (h : S.Valid) : (S.number u v).Valid where
  positive := h.positive
  budgets _ := h.budgets _
  total := (u.symm.sum_comp S.budget).trans h.total
  lengths _ _ _ := h.lengths _ _ _
  capacity _ _ := h.capacity _ _
  slopes _ _ _ := h.slopes _ _ _
  ordered _ _ := h.ordered _ _

variable [Fintype J]

theorem number_utility (i : I) (x : Fin M → ℝ) :
    (S.number u v).utility (u i) x = S.utility i (fun j => x (v j)) := by
  unfold utility
  symm
  apply Fintype.sum_equiv v
  intro j
  simp only [number,Equiv.symm_apply_apply]

theorem number_pull [Fintype I] {ε : ℝ} {x : Fin M → ℝ} {p : Fin N → Fin M → ℝ}
    (h : (S.number u v).Equilibrium ε x p) :
    S.Equilibrium ε (fun j => x (v j)) (fun i j => p (u i) (v j)) := by
  obtain ⟨hx,ht,hp,hb,hd,hu,hl⟩ := h
  refine ⟨fun j => hx (v j),(v.sum_comp x).le.trans ht,fun i j => hp _ _,?_,?_,?_,?_⟩
  · intro i
    have a := hb (u i)
    simp only [number,Equiv.symm_apply_apply] at a
    exact (v.sum_comp (fun a => p (u i) a * x a)).le.trans a
  · intro i y hy ha
    let z := fun j => y (v.symm j)
    have hz : charge (p (u i)) z ≤ (S.number u v).budget (u i) := by
      unfold charge
      rw [← v.sum_comp]
      simpa only [charge,z,number,Equiv.symm_apply_apply] using ha
    have a := hd (u i) z (fun j => hy (v.symm j)) hz
    rw [number_utility,number_utility] at a
    simpa only [z,Equiv.symm_apply_apply] using a
  · intro j
    exact (u.sum_comp (fun i => p i (v j))).le.trans (hu _)
  · intro j
    rw [u.sum_comp (fun i => p i (v j))]
    exact hl _

end SplcMarket.Schedule

#print axioms SplcMarket.Schedule.number
#print axioms SplcMarket.Schedule.number_valid
#print axioms SplcMarket.Schedule.number_utility
#print axioms SplcMarket.Schedule.number_pull
