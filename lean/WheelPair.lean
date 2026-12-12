import WheelEnding

/-! Bounds between the larger period of a pair and the sum of both.
Before the pair is selected both terms are present. Afterwards every
other class has too large a period to contribute in this segment. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


theorem mid_nn (j : ℕ) : 0 ≤ mid j := by unfold mid; positivity

theorem charge_bounds (h : i ≤ j) :
    charge j i ≤ (i : ℝ) ∧ charge j i ≤ mid j - i ∧ charge j i ≤ mid j / 2 := by
  have hi : (i : ℝ) ≤ mid j := by
    unfold mid
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right (by norm_num))
  have a : charge j i ≤ (i : ℝ) := min_le_left _ _
  have b : charge j i ≤ mid j - i :=
    (min_le_right _ _).trans_eq (max_eq_right (sub_nonneg.mpr hi))
  exact ⟨a,b,by linarith only [a,b]⟩

theorem sum_cap {β : Type*} (T : Finset β) (f : β → ℝ) {m : ℝ}
    (hf : ∀ a ∈ T, f a ≤ m) : ∑ a ∈ T, f a ≤ (T.card : ℝ) * m := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hf

theorem minus_card {β : Type*} [DecidableEq β] {T : Finset β} {u : β} (hu : u ∈ T) :
    ((T.erase u).card : ℝ) = (T.card : ℝ) - 1 := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast card_erase_add_one hu

omit [LinearOrder α] in
theorem spend_pair (hu : u ∈ live S j) (hv : v ∈ live S j) (ne : u ≠ v) :
    bill (entries S) charge j ≤ charge j u.1.1 + charge j v.1.1 +
      (((live S j).card : ℝ) - 2) * (mid j / 2) := by
  have hv' := mem_erase.mpr ⟨ne.symm,hv⟩
  let f := fun t : Template α => charge j t.1.1
  have sub := sum_cap (((live S j).erase u).erase v) f (m:=mid j / 2)
    (fun t ht => (charge_bounds (isLive.mp (mem_of_mem_erase (mem_of_mem_erase ht))).2.1).2.2)
  rw [minus_card hv',minus_card hu] at sub
  rw [tally,← add_sum_erase _ f hu,← add_sum_erase _ f hv']
  change f u + (f v + _) ≤ f u + f v + _
  linarith only [sub]

theorem Prefix.pair_data (g : Prefix w n S H)
    (a : Pair w n S i u v) (le : x ≤ H) (bd : x ≤ u.1.1+v.1.1) :
    PairData (slope w n) (bill (entries S) charge) u.1.1 v.1.1 x := by
  obtain ⟨hu,pu,eu⟩ := isLive.mp a.left
  obtain ⟨hv,pv,ev⟩ := isLive.mp a.right
  intro j hj
  obtain ⟨lo,up⟩ := mem_Ico.mp hj
  have hjH := up.trans_le le
  have grow := g.growth hjH
  refine ⟨grow,?_⟩
  by_cases pre : j ≤ i
  · have bu := isLive.mpr ⟨hu,lo,pre.trans_lt eu⟩
    have bv := isLive.mpr ⟨hv,a.ord.trans lo,pre.trans_lt ev⟩
    have b := g.family.rank_bill j (mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_of_le
      (hjH.le.trans g.bound)⟩)
    rw [count_live] at b
    have mn := mul_le_mul_of_nonneg_right
      (show ((live S j).card : ℝ)-2 ≤ slope w n j-1 by linarith only [b]) (mid_nn j)
    linarith only [mn,spend_pair bu bv a.ne]
  · have sub : ∀ t ∈ live S j, t = u ∨ t = v := by
      intro t ht
      by_contra! ne
      obtain ⟨ht,pt,et⟩ := isLive.mp ht
      have h := (a.restrict g.family ht (lt_trans (Nat.lt_of_not_ge pre) et)
        ne.1.symm ne.2.symm).2.1
      omega
    exact (live_two sub a.ne).trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (sub_nonneg.mpr grow) (mid_nn _)) (by norm_num)))

end RationalPower.Wheels

#print axioms RationalPower.Wheels.mid_nn
#print axioms RationalPower.Wheels.charge_bounds
#print axioms RationalPower.Wheels.sum_cap
#print axioms RationalPower.Wheels.minus_card
#print axioms RationalPower.Wheels.spend_pair
#print axioms RationalPower.Wheels.Prefix.pair_data
