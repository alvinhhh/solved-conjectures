import ArrivalLayers

/-! The response to every core edge is determined before the tail arrives. -/
namespace Arrivals
variable {n d : ℕ}
variable {s : Bool × Site n d → ℕ} {g h : Net (Fin n)} {t : ℕ}

private theorem same_core (e : Same g h t) (x y : Site n d)
    (hx : phase x ≤ n ∧ phase x ≤ t+1) (hy : phase y ≤ n ∧ phase y ≤ t+1) :
    board d g x y ↔ board d h x y := by
  rcases x with (a|a)|⟨i,u⟩ <;> rcases y with (b|b)|⟨j,v⟩ <;>
    simp [phase, board, within, cross] at *
  exact fun _ => e i j (by omega) (by omega)

theorem same_lift (order : ∀ x y, s x ≤ s y → phase x.2 ≤ phase y.2)
    (e : Same g h t) (i j : Fin n) (hi : i.val ≤ t) (hj : j.val ≤ t)
    (a : Pair d) :
    Visible s (board d g) (board d h)
      (max (s (false,.inr (i,a))) (s (true,.inr (j,a)))) := by
  have aux (z : Bool × Site n d)
      (hz : s z ≤ max (s (false,.inr (i,a))) (s (true,.inr (j,a)))) :
      phase z.2 ≤ n ∧ phase z.2 ≤ t + 1 := by
    rcases le_max_iff.mp hz with l|l
    · have bound : phase z.2 ≤ i.val + 1 := order _ _ l
      omega
    · have bound : phase z.2 ≤ j.val + 1 := order _ _ l
      omega
  intro x y hx hy
  exact same_core e x y (aux (false,x) hx) (aux (true,y) hy)

end Arrivals

#print axioms Arrivals.same_lift
