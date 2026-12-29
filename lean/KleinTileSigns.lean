import KleinTileTable

/-! A covered difference at which the layer sum vanishes occurs
in at least two layers. -/

namespace KleinTile

variable {V Y : Type} [DecidableEq V] [Fintype Y]

theorem at_least_two (B : Y → Finset V) (z : V)
    (cover : ∃ i, z ∈ B i) (w : Y → ℤ)
    (nonzero : ∀ i, w i ≠ 0)
    (cancel : (∑ i, if z ∈ B i then w i else 0) = 0) :
    2 ≤ deg B z := by
  classical
  obtain ⟨i, hi⟩ := cover
  let T := Finset.univ.filter (fun j => z ∈ B j)
  have it : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  have pt : 0 < T.card := Finset.card_pos.mpr ⟨i,it⟩
  have d : deg B z = (T.card : ℤ) := by
    simp only [deg,Finset.sum_boole,T]
  rw [d]
  by_contra! bad
  have size : T.card = 1 := by omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp size
  rw [← Finset.sum_filter] at cancel
  change (∑ i ∈ T, w i) = 0 at cancel
  rw [hj,Finset.sum_singleton] at cancel
  exact nonzero j cancel

variable (S : Finset (V × Y))

omit [Fintype Y] in
theorem mass_positive {p : V × Y} (hp : p ∈ S) : 0 < mass S p.1 := by
  have q : (if p.1 = p.1 then (1 : ℤ) else 0) ≤ mass S p.1 :=
    Finset.single_le_sum (f := fun t => if t.1 = p.1 then (1 : ℤ) else 0)
      (fun _ _ => by split <;> decide) hp
  rw [ite_eq_left rfl] at q
  omega

omit [Fintype Y] in
theorem exists_of_positive {v : V} (pos : 0 < mass S v) : ∃ t, (v,t) ∈ S := by
  by_contra! bad
  have zero : mass S v = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨x,t⟩ h
    have e : x ≠ v := by
      rintro rfl
      exact bad t h
    exact ite_eq_right e
  omega


end KleinTile
