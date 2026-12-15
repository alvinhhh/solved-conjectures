import OrderCycle

namespace DigraphOrder
open Finset
variable {n m d : ℕ}

private theorem upper (hn : 3 ≤ n) (pos : 0 < m)
    (h : forces (univ : Finset (Fin n)) m 2 d) : d ≤ 2*m/n := by
  have hp : 0 < n := by omega
  obtain ⟨X,_,size,hd⟩ := h _ (cyclic_graph hn)
  have ne : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨T,_,dt,tg⟩ := hd x hx
  have tsub : T ⊆ {step hp x,step hp (step hp x)} := by
    intro y hy
    simpa [cyclicTwo] using tg y hy
  have cap : d ≤ 2 := dt.trans ((card_le_card tsub).trans (card_le_two))
  rw [Nat.le_div_iff_mul_le hp]
  by_cases hd2 : d = 2
  · have eq := cyclic_full hp ne (degree_two hd hd2.ge)
    rw [hd2]
    rw [eq,card_univ,Fintype.card_fin] at size
    omega
  by_cases hd1 : d = 1
  · subst d
    have hsize := cyclic_lower hp ne (degree_one.mp hd)
    omega
  have e : d = 0 := by omega
  simp [e]

/-- For all permitted orders and every output degree, with arbitrary
loopless directed graphs and opposite arcs allowed. -/
theorem degree_two_formula (hn : 3 ≤ n) (pos : 0 < m) (size : m ≤ n) :
    forces (univ : Finset (Fin n)) m 2 d ↔ d ≤ 2*m/n := by
  refine ⟨upper hn pos,?_⟩
  rw [Nat.le_div_iff_mul_le (by omega : 0 < n)]
  intro h
  have sn : m ≤ (univ : Finset (Fin n)).card := by simpa using size
  by_cases hd : d = 0
  · intro D _
    obtain ⟨X,hx,xc⟩ := exists_subset_card_eq sn
    exact ⟨X,hx,xc,fun x _ => ⟨∅,empty_subset _,by simp [hd],by simp⟩⟩
  by_cases hd1 : d = 1
  · subst d
    apply half_forces pos sn
    simpa using h
  have bound := Nat.mul_le_mul_right n (by omega : 2 ≤ d)
  have eq : m = n := by omega
  have ed : d = 2 := by
    by_contra ne
    have b := Nat.mul_le_mul_right n (by omega : 3 ≤ d)
    omega
  subst d
  intro D g
  exact ⟨univ,Subset.rfl, by simp [eq],g.2⟩

end DigraphOrder

#print axioms DigraphOrder.degree_two_formula
