import WheelCosts

/-! Pay excess terms beyond the first three at cost at most two fifths
of the midpoint. A single active class requires a separate estimate. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


variable {φ : ℝ} {b : ℕ → ℝ} {Y : ℕ}

theorem rate_box (hp : 1 < φ) (he : φ^2 = φ+1) (j : ℕ) :
    2/5 * mid j ≤ 2 * c φ * mid j ∧ 2 * c φ * mid j ≤ 4/5 * mid j := by
  obtain ⟨l,r⟩ := golden_bounds hp he
  unfold c
  constructor <;> apply mul_le_mul_of_nonneg_right _ (mid_nn _) <;> linarith only [l,r]

omit [LinearOrder α] in
theorem remaining (le : s ≤ j) (two : (live (past S s) j).card = 2)
    (cap : ((live S j).card : ℝ) ≤ 1+b j) (hb : 2 ≤ b j)
    (rate : 2/5 * mid j ≤ 2*c φ*mid j) :
    bill (entries (recent S s)) q j ≤ mid j - 33/40*(s : ℝ) + (b j-2)*(2*c φ*mid j) := by
  obtain ⟨nn,hi,_⟩ := cap_bounds le
  rw [← count_split _ s,two,Nat.cast_ofNat] at cap
  have cc : ((live (recent S s) j).card : ℝ) ≤ b j - 1 := by linarith only [cap]
  have x := (new_pay S s j).trans (mul_le_mul_of_nonneg_right cc nn)
  have y := mul_le_mul_of_nonneg_left (hi.trans rate) (sub_nonneg.mpr hb)
  have z : uncapped j s ≤ mid j - 33/40*(s : ℝ) := min_le_right _ _
  linarith only [x,y,z]

omit [LinearOrder α] in
theorem budget_many (hp : 1 < φ) (he : φ^2 = φ+1)
    (pre : Previous S s y) (le : s ≤ j) (hb : 2 ≤ b j)
    (cap : ((live S j).card : ℝ) ≤ 1+b j)
    (dist : 5 * (Y : ℝ) ≤ 2 * mid j → ∃ u ∈ live S j, u.1.1 = Y) :
    SlackData φ s Y j (allot φ b j - paid S s j) := by
  have rate := (rate_box hp he j).1
  have extra := pre.cap j le
  have z := mid_nn j
  have cap' : ((live S j).card : ℝ) - 1 ≤ b j := by linarith only [cap]
  unfold SlackData allot
  constructor
  · right
    by_cases two : (live (past S s) j).card = 2
    · left
      unfold paid
      linarith only [two_old pre le two,remaining le two cap hb rate]
    · right
      obtain ⟨nn,hi,_⟩ := cap_bounds le
      have few := few_old (S:=S) le (by omega)
      have x := mul_le_mul_of_nonneg_right cap' nn
      have e := mul_le_mul_of_nonneg_left (hi.trans rate) (sub_nonneg.mpr hb)
      change 4 * c φ * mid j - (mid j / 2 + 2 * uncapped j s) ≤ _
      linarith only [few,x,e]
  · intro low
    obtain ⟨u,hu,rfl⟩ := dist low
    by_cases cond : s ≤ u.1.1 ∨ (live (past S s) j).card ≤ 1
    · left
      have dis := companion_cost le hu low cond
      have x := mul_le_mul_of_nonneg_right cap' (show 0 ≤ 2/5*mid j by linarith only [z])
      have e := mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr hb)
      linarith only [dis,x,e]
    · right
      push Not at cond
      have two : (live (past S s) j).card = 2 := le_antisymm extra cond.2
      have pastcost := two_dist pre le two (was.mpr ⟨hu,cond.1⟩)
      unfold paid
      linarith only [pastcost,remaining le two cap hb rate]

omit [LinearOrder α] in
theorem budget_one (hp : 1 < φ) (he : φ^2 = φ+1)
    (le : s ≤ j) (hb : 1 ≤ b j) (few : (live S j).card ≤ 1)
    (dist : 5 * (Y : ℝ) ≤ 2 * mid j → ∃ u ∈ live S j, u.1.1 = Y) :
    SlackData φ s Y j (allot φ b j - paid S s j) := by
  have z := mid_nn j
  obtain ⟨lo,hi⟩ := rate_box hp he j
  have allotment : 2 * c φ * mid j ≤ allot φ b j :=
    le_mul_of_one_le_right (by linarith only [lo,z]) hb
  constructor
  · left
    have hf : ((live S j).card : ℝ) ≤ 1 := by exact_mod_cast few
    have hf' := mul_le_mul_of_nonneg_right hf (div_nonneg z (by norm_num : (0:ℝ) ≤ 2))
    linarith only [pay_half S le,hf',allotment]
  · intro low
    obtain ⟨u,hu,rfl⟩ := dist low
    left
    linarith only [pay_single s hu few,hi,allotment]

end RationalPower.Wheels

#print axioms RationalPower.Wheels.rate_box
#print axioms RationalPower.Wheels.remaining
#print axioms RationalPower.Wheels.budget_many
#print axioms RationalPower.Wheels.budget_one
