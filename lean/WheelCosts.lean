import WheelSplit

/-! The two largest possible old charges have period sum exactly s.
If one is distinguished, its companion is also bounded by the
complementary slope of the triangular charge. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


omit [LinearOrder α] in
theorem few_old (le : s ≤ j) (few : (live (past S s) j).card ≤ 1) :
    paid S s j ≤ mid j/2 + (((live S j).card : ℝ)-1) * uncapped j s := by
  have cap := (cap_bounds le).2
  have small : ((live (past S s) j).card : ℝ) ≤ 1 := by exact_mod_cast few
  have hs := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr (cap.1.trans cap.2))
  rw [paid,← count_split _ s]
  linarith only [old_pay S s j,new_pay S s j,hs]

omit [LinearOrder α] in
theorem two_old (pre : Previous S s y) (le : s ≤ j)
    (two : (live (past S s) j).card = 2) :
    bill (entries (past S s)) charge j ≤ (s : ℝ) := by
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < (live (past S s) j).card by omega)
  have eq := pre.total _ le _ hu _ hv ne
  exact (pay_two hu hv ne two).trans ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq
    (by exact_mod_cast eq))

omit [LinearOrder α] in
theorem two_dist (pre : Previous S s y) (le : s ≤ j)
    (two : (live (past S s) j).card = 2) (hu : u ∈ live (past S s) j) :
    bill (entries (past S s)) charge j ≤
      33/40 * (s : ℝ) + 7/80 * mid j + 7/40 * (u.1.1 : ℝ) := by
  obtain ⟨v,hv,ne⟩ := exists_mem_ne (show 1 < (live (past S s) j).card by omega) u
  have eq : (u.1.1 : ℝ) + v.1.1 = s := by
    exact_mod_cast pre.total _ le _ hu _ hv ne.symm
  have other := (charge_bounds (isLive.mp hv).2.1).2.1
  have self : charge j u.1.1 ≤ (u.1.1 : ℝ) := min_le_left _ _
  linarith only [two_old pre le two,pay_two hu hv ne.symm two,eq,other,self]

omit [LinearOrder α] in
theorem companion_cost (le : s ≤ j) (hu : u ∈ live S j) (low : 5*(u.1.1 : ℝ) ≤ 2*mid j)
    (case' : s ≤ u.1.1 ∨ (live (past S s) j).card ≤ 1) :
    paid S s j ≤ (u.1.1 : ℝ) + (((live S j).card : ℝ) - 1) * (2/5*mid j) := by
  have cap := (cap_bounds le).2.1
  have hp : (u.1.1 : ℝ) ≤ 2/5*mid j := by linarith only [low]
  rw [paid,← count_split _ s]
  by_cases ge : s ≤ u.1.1
  · have old : bill (entries (past S s)) charge j ≤
        ((live (past S s) j).card : ℝ) * (2/5*mid j) := by
      rw [tally]
      apply sum_cap
      intro v hv
      exact (min_le_left _ _).trans ((Nat.cast_le.mpr ((was.mp hv).2.le.trans ge)).trans hp)
    have h := now.mpr ⟨hu,ge⟩
    let f := fun t : Template α => q j t.1.1
    have other := sum_cap ((live (recent S s) j).erase u) f (m:=2/5*mid j)
      (fun _ ht => (q_cap (now.mp (mem_of_mem_erase ht)).2).trans cap)
    have self : f u ≤ (u.1.1 : ℝ) := min_le_right _ _
    rw [minus_card h] at other
    rw [tally (recent S s),← add_sum_erase _ f h]
    linarith only [other,self,old]
  · have few := case'.resolve_left ge
    have hu' := was.mpr ⟨hu,lt_of_not_ge ge⟩
    have one := live_one (u:=u) (fun t ht => card_le_one.mp few t ht u hu')
    have c1 : ((live (past S s) j).card : ℝ) = 1 := by
      exact_mod_cast le_antisymm few (card_pos.mpr ⟨_,hu'⟩)
    have fresh := (new_pay S s j).trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))
    have own : charge j u.1.1 ≤ (u.1.1 : ℝ) := min_le_left _ _
    rw [c1]
    linarith only [one,own,fresh]

omit [LinearOrder α] in
theorem pay_single (s : ℕ) (hu : u ∈ live S j) (one : (live S j).card ≤ 1) :
    paid S s j ≤ (u.1.1 : ℝ) := by
  by_cases ge : s ≤ u.1.1
  · have em : live (past S s) j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨hv,lt⟩ := was.mp hv
      rw [card_le_one.mp one _ hv _ hu] at lt
      omega
    have eq : live (recent S s) j = {u} := by
      ext t
      rw [now,mem_singleton]
      exact ⟨fun h => card_le_one.mp one _ h.1 _ hu,by rintro rfl; exact ⟨hu,ge⟩⟩
    rw [paid,tally,tally,em,eq,sum_empty,sum_singleton,zero_add]
    exact min_le_right _ _
  · have em : live (recent S s) j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨hv,lt⟩ := now.mp hv
      rw [card_le_one.mp one _ hv _ hu] at lt
      omega
    rw [paid,tally (recent S s),em,sum_empty,add_zero]
    exact (live_one (fun t ht => card_le_one.mp one _ (was.mp ht).1 _ hu)).trans (min_le_left _ _)

end RationalPower.Wheels

#print axioms RationalPower.Wheels.few_old
#print axioms RationalPower.Wheels.two_old
#print axioms RationalPower.Wheels.two_dist
#print axioms RationalPower.Wheels.companion_cost
#print axioms RationalPower.Wheels.pay_single
