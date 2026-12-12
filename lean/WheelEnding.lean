import WheelLife

/-! At the stopping order, later windows come from at most one visible
class, or from exactly two classes whose base periods already fit. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


theorem charge_nn (j p : ℕ) : 0 ≤ charge j p :=
  le_min (Nat.cast_nonneg _) (le_max_left _ _)

omit [LinearOrder α] in
theorem live_empty (h : ∀ t ∈ live S j, False) :
    bill (entries S) charge j = 0 := by
  have e : live S j = ∅ := eq_empty_of_forall_notMem h
  rw [tally,e,sum_empty]

omit [LinearOrder α] in
theorem live_one (h : ∀ t ∈ live S j, t = u) :
    bill (entries S) charge j ≤ charge j u.1.1 := by
  have sub : live S j ⊆ {u} := fun t ht => mem_singleton.mpr (h t ht)
  rw [tally]
  exact (sum_le_sum_of_subset_of_nonneg (f:=fun t : Template α => charge j t.1.1)
    sub (fun _ _ _ => charge_nn _ _)).trans_eq (sum_singleton _ _)

omit [LinearOrder α] in
theorem live_two (h : ∀ t ∈ live S j, t = u ∨ t = v) (ne : u ≠ v) :
    bill (entries S) charge j ≤ charge j u.1.1 + charge j v.1.1 := by
  have sub : live S j ⊆ {u,v} := fun t ht => mem_insert.mpr
    ((h t ht).imp_right mem_singleton.mpr)
  rw [tally]
  exact (sum_le_sum_of_subset_of_nonneg (f:=fun t : Template α => charge j t.1.1)
    sub (fun _ _ _ => charge_nn _ _)).trans_eq (sum_pair ne)

theorem Prefix.pair_end (g : Prefix w n S H) (ha : A + (Fac w n H).card = n+1)
    (hu : u ∈ live S H) (hv : v ∈ live S H) (ne : u ≠ v)
    (fit : u.1.1+v.1.1 ≤ H) (ord : u.1.2 ≤ v.1.2)
    (only : ∀ j, H ≤ j → ∀ t ∈ live S j, t = u ∨ t = v) :
    Ending H (n+1) A (Fac w n H).card (bill (entries S) charge) := by
  have lt := (isLive.mp hu).2.2
  have tail := g.two_lives ha hu hv ne
  refine Or.inr (Or.inr ⟨u.1.2,v.1.1,lt.le,by omega,by omega,?_⟩)
  intro j hj
  have ho := only j (mem_Ico.mp hj).1
  split
  · have sub := live_two ho ne
    refine sub.trans ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans ?_)
    exact_mod_cast fit
  have one : ∀ t ∈ live S j, t = v := by
    intro t ht
    have le := (isLive.mp ht).2.2
    exact (ho t ht).resolve_left (by rintro rfl; omega)
  split
  · exact live_one one
  apply le_of_eq
  apply live_empty
  intro t ht
  have le := (isLive.mp ht).2.2
  rw [one t ht] at le
  omega

theorem Prefix.finish (g : Prefix w n S H) (ha : A + (Fac w n H).card = n+1)
    (stop : Halt w n S H) :
    Ending H (n+1) A (Fac w n H).card (bill (entries S) charge) := by
  have h := g.family
  rcases stop with flat | ⟨u,v,a,fit⟩
  · by_cases ex : ∃ u ∈ S, H < u.1.2
    · obtain ⟨u,hu,lt⟩ := ex
      have net := network w g.bound
      have ru := h.route hu lt
      have cap := g.lifetime ha hu lt
      refine Or.inr (Or.inl ⟨u.1.1,net.period_bound flat ru,?_⟩)
      intro j hj
      have base := (mem_Ico.mp hj).1
      have one : ∀ t ∈ live S j, t = u := by
        intro t ht
        obtain ⟨ht,_,et⟩ := isLive.mp ht
        by_contra ne
        exact net.sole flat (h.route ht (base.trans_lt et)) ru (h.diff _ ht _ hu ne)
      split
      · exact live_one one
      apply le_of_eq
      apply live_empty
      intro t ht
      have le := (isLive.mp ht).2.2
      rw [one t ht] at le
      omega
    · left
      intro j hj
      apply le_of_eq
      apply live_empty
      intro t ht
      obtain ⟨ht,_,et⟩ := isLive.mp ht
      exact ex ⟨_,ht,(mem_Ico.mp hj).1.trans_lt et⟩
  · have only : ∀ j, H ≤ j → ∀ t ∈ live S j, t = u ∨ t = v := by
      intro j hj t ht
      by_contra! ne
      obtain ⟨ht,_,et⟩ := isLive.mp ht
      exact Nat.not_lt.mpr fit (a.restrict h ht (hj.trans_lt et) ne.1.symm ne.2.symm).1
    rcases le_total u.1.2 v.1.2 with le|le
    · exact g.pair_end ha a.left a.right a.ne fit le only
    · exact g.pair_end ha a.right a.left a.ne.symm (by omega) le
        (fun j hj t ht => (only j hj t ht).symm)

end RationalPower.Wheels

#print axioms RationalPower.Wheels.charge_nn
#print axioms RationalPower.Wheels.live_empty
#print axioms RationalPower.Wheels.live_one
#print axioms RationalPower.Wheels.live_two
#print axioms RationalPower.Wheels.Prefix.pair_end
#print axioms RationalPower.Wheels.Prefix.finish
