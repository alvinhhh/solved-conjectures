import ClockNegative

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock

/-- Turning index of the cumulative signed half-row. -/
def crest (h : ℕ) : ℕ := h/2+1

theorem crest_pos {h : ℕ} (hh : 1 ≤ h) : 0 < pref (side h) (crest h) :=
  (side_shape hh).positive _ (by unfold crest; omega) (by unfold crest; omega)

private theorem pref_reflected {h i : ℕ} (hh : 1 ≤ h) (hi : i ≤ 2*h+1) :
    pref (side h) (2*h+1-i) = -pref (side h) i := by
  rw [← odd_pref hh, ← odd_pref hh, odd_reflection h hi, mul_neg]

theorem crest_unique {h i : ℕ} (hh : 1 ≤ h) (hi : i ≤ 2*h+1) (hne : i ≠ crest h) :
    pref (side h) i < pref (side h) (crest h) := by
  have sh := side_shape hh
  have hc : crest h ≤ h := by unfold crest; omega
  by_cases hb : h < i
  · have hp : 0 ≤ pref (side h) (2*h+1-i) := by
      by_cases he : 2*h+1-i = 0
      · simp [he]
      · exact (sh.positive _ (by omega) (by omega)).le
    rw [pref_reflected hh hi] at hp
    linarith [crest_pos hh]
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have step (j : ℕ) (hj : j < crest h) :
        pref (side h) j < pref (side h) (j+1) := by
      have hj' : j ≤ h/2 := by unfold crest at hj; omega
      rw [pref_step]
      exact lt_add_of_pos_right _ ((quarter_positive hh).trans_le
        (seq_anti sh.down hj' (by omega)))
    exact lt_of_lt_of_le (step i hlt)
      (seq_mono (fun j hj => (step j hj).le) (Nat.succ_le_of_lt hlt) le_rfl)
  · have step (j : ℕ) (hj : crest h ≤ j) (hj' : j < h) :
        pref (side h) (j+1) < pref (side h) j := by
      rw [pref_step]
      exact add_lt_of_neg_right _ ((seq_anti sh.down hj hj'.le).trans_lt (quarter_negative hh))
    have off (j : ℕ) (hj : crest h < j) (hj' : j ≤ h) :
        pref (side h) j < pref (side h) (crest h) := by
      change crest h + 1 ≤ j at hj
      induction j, hj using Nat.le_induction with
      | base => exact step _ le_rfl hj'
      | succ j hj ih => exact (step j (by omega) hj').trans (ih (by omega))
    exact off i hgt (by omega)

private theorem strictly_down {h i : ℕ} (hh : 2 ≤ h) (hi : 1 ≤ i) (hi' : i < h) :
    side h (i+1) < side h i := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  rw [← sub_pos, side_drop (by omega : 1 ≤ r)]
  exact (side_shape (h:=r) (by omega)).positive i hi (by omega)

theorem side_flat {h : ℕ} (hh : 2 ≤ h) : side h 0 = side h 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  rw [← sub_eq_zero, side_drop (by omega : 1 ≤ r), pref_zero]

theorem side_floor {h i : ℕ} (hh : 2 ≤ h) (hi : i ≤ 2*h) (hne : i ≠ h) :
    side h h < side h i := by
  have step := strictly_down hh (i:=h-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at step
  have u (j : ℕ) (hj : j < h) : side h h < side h j :=
    step.trans_le (seq_anti (side_shape (h:=h) (by omega)).down (by omega) (by omega))
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact u i hl
  · simpa only [side, even_reflection h hi] using u (2*h-i) (by omega)

theorem side_edge {h i : ℕ} (hh : 2 ≤ h) (hi : 2 ≤ i) (hi' : i+2 ≤ 2*h) :
    side h i < side h 0 := by
  have step := strictly_down hh (i:=1) le_rfl (by omega)
  have u (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ h) : side h j < side h 0 := by
    rw [side_flat hh]
    exact (seq_anti (side_shape (h:=h) (by omega)).down hj hj').trans_lt step
  by_cases hl : i ≤ h
  · exact u i hi hl
  · simpa only [side, even_reflection h (by omega : i ≤ 2*h)] using
      u (2*h-i) (by omega) (by omega)

#print axioms crest
#print axioms crest_pos
#print axioms crest_unique
#print axioms side_flat
#print axioms side_floor
#print axioms side_edge
end BernoulliClock
