import WheelPast

/-! Every split below is made on the classes themselves. Multiplicities
survive projection to the two numerical endpoints. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


omit [LinearOrder α] in
theorem partition (S : Finset (Template α)) (s j : ℕ) (f : ℕ → ℕ → ℝ) :
    bill (entries S) f j =
      bill (entries (past S s)) f j + bill (entries (recent S s)) f j := by
  have e : live (past S s) j = (live S j).filter (fun t => t.1.1 < s) := by
    ext t; rw [was,mem_filter]
  have e' : live (recent S s) j = (live S j).filter (fun t => ¬t.1.1 < s) := by
    ext t; rw [now,mem_filter,not_lt]
  rw [tally,tally,tally,e,e',sum_filter_add_sum_filter_not]

omit [LinearOrder α] in
theorem count_split (S : Finset (Template α)) (s j : ℕ) :
    ((live (past S s) j).card : ℝ) + (live (recent S s) j).card =
    ((live S j).card : ℝ) := by
  simp only [← count_live,active,← partition S s j]

def paid (S : Finset (Template α)) (s j : ℕ) :=
  bill (entries (past S s)) charge j + bill (entries (recent S s)) q j

theorem cap_bounds (le : s ≤ j) :
    0 ≤ uncapped j s ∧ uncapped j s ≤ 2/5 * mid j ∧ 2/5 * mid j ≤ mid j / 2 := by
  have a : (s : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr le
  have b : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have z := mid_nn j
  have c' : (j : ℝ) ≤ mid j := by unfold mid; linarith only
  exact ⟨le_min (by linarith only [z]) (by linarith only [a,b,c']),
    (min_le_left _ _).trans (by linarith only [z]),by linarith only [z]⟩

theorem q_cap (le : s ≤ i) : q j i ≤ uncapped j s := by
  have a : (s : ℝ) ≤ i := Nat.cast_le.mpr le
  exact (min_le_left _ _).trans (min_le_min le_rfl (by linarith only [a]))

omit [LinearOrder α] in
theorem old_pay (S : Finset (Template α)) (s j : ℕ) :
    bill (entries (past S s)) charge j ≤
      ((live (past S s) j).card : ℝ) * (mid j / 2) := by
  rw [tally]
  exact sum_cap _ _ fun _ ht => (charge_bounds (isLive.mp ht).2.1).2.2

omit [LinearOrder α] in
theorem new_pay (S : Finset (Template α)) (s j : ℕ) :
    bill (entries (recent S s)) q j ≤
      ((live (recent S s) j).card : ℝ) * uncapped j s := by
  rw [tally]
  exact sum_cap _ _ fun _ ht => q_cap (now.mp ht).2

omit [LinearOrder α] in
theorem pay_half (S : Finset (Template α)) (le : s ≤ j) :
    paid S s j ≤ ((live S j).card : ℝ) * (mid j / 2) := by
  have b := (cap_bounds le).2
  rw [paid,← count_split _ s,add_mul]
  exact add_le_add (old_pay _ _ _) ((new_pay _ _ _).trans
    (mul_le_mul_of_nonneg_left (b.1.trans b.2) (Nat.cast_nonneg _)))

omit [LinearOrder α] in
theorem pay_two (a : u ∈ live (past S s) j) (b : v ∈ live (past S s) j)
    (ne : u ≠ v) (two : (live (past S s) j).card = 2) :
    bill (entries (past S s)) charge j ≤ charge j u.1.1 + charge j v.1.1 := by
  have sub : ({u,v} : Finset (Template α)) ⊆ live (past S s) j := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact a
    · rw [mem_singleton.mp ht]; exact b
  have eq := eq_of_subset_of_card_le sub (by rw [two,card_pair ne])
  rw [tally,← eq,sum_pair ne]

end RationalPower.Wheels

#print axioms RationalPower.Wheels.partition
#print axioms RationalPower.Wheels.count_split
#print axioms RationalPower.Wheels.paid
#print axioms RationalPower.Wheels.cap_bounds
#print axioms RationalPower.Wheels.q_cap
#print axioms RationalPower.Wheels.old_pay
#print axioms RationalPower.Wheels.new_pay
#print axioms RationalPower.Wheels.pay_half
#print axioms RationalPower.Wheels.pay_two
