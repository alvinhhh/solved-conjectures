import ClockWeight
import ClockQuarter

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock

/-- Once a finite list rises, it continues to rise. The maximum is at an end. -/
private theorem below_ends {f : ℕ → ℚ} {m : ℕ} (hf : f 1 < 0) (hm : f m < 0)
    (turn : ∀ j, 1 ≤ j → j+1 < m → f j ≤ f (j+1) → f (j+1) ≤ f (j+2))
    (j : ℕ) (hj : 1 ≤ j) (hl : j ≤ m) : f j < 0 := by
  induction j, hj using Nat.le_induction with
  | base => exact hf
  | succ j hj ih =>
    rcases le_total (f (j+1)) (f j) with hd | hu
    · exact lt_of_le_of_lt hd (ih (by omega))
    have rise (k : ℕ) (hk : j ≤ k) (hk' : k < m) : f k ≤ f (k+1) := by
      induction k, hk using Nat.le_induction with
      | base => exact hu
      | succ k hk ih' => exact turn k (by omega) hk' (ih' (by omega))
    have reach (k : ℕ) (hk : j+1 ≤ k) (hk' : k ≤ m) : f (j+1) ≤ f k := by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih' => exact (ih' (by omega)).trans (rise k (by omega) hk')
    exact lt_of_le_of_lt (reach m hl le_rfl) hm

private theorem reflected_step {r : ℕ} (hr : 1 ≤ r) {j : ℕ} (hj : j ≤ r+1) :
    pairAt (side (r+1)) (r+2) j ≤ pairAt (side (r+1)) (r+2) (j+1) ↔
      pref (side r) j ≤ pref (side r) (r+1-j) := by
  rw [pairAt, pairAt, ← side_drop hr j, ← side_drop hr (r+1-j),
    show r+2-(j+1)=r+1-j by omega, show r+2-j=r+1-j+1 by omega]
  constructor <;> intro h <;> linarith

theorem negative_pairs {h : ℕ} (hh : 1 ≤ h) : NegativePairs h := by
  induction h, hh using Nat.le_induction with
  | base =>
    intro j hj hj'
    rw [show j=1 by omega, show 1+1-1=1 by rfl]
    exact add_neg (side_shape (h:=1) le_rfl).middle (side_shape (h:=1) le_rfl).middle
  | succ r hr ih =>
    let m := (r+2)/2
    let f := pairAt (side (r+1)) (r+2)
    have hm : f m < 0 :=
      middle_negative hr ih (show m+(r+2-m)=r+2 by unfold m; omega)
        (by unfold m; omega) (by unfold m; omega)
    have hf : f 1 < 0 := by
      have hz := side_drop hr 0
      simp only [pref, Finset.range_zero, Finset.sum_empty] at hz
      have pos := (side_shape (h:=r+1) (by omega)).positive 1 le_rfl (by omega)
      rw [pref, Finset.sum_range_one] at pos
      have gap := endpoint_gap (h:=r+1) (by omega)
      change side (r+1) 1 + side (r+1) (r+1) < 0
      by_contra! hbad
      have hb : 0 ≤ side (r+1) 0 + side (r+1) (r+1) := by linarith
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) (r+1)) hb]
    have turn : ∀ j, 1 ≤ j → j+1 < m → f j ≤ f (j+1) → f (j+1) ≤ f (j+2) := by
      intro j _ hj hj'
      unfold m at hj
      apply (reflected_step hr (show j+1 ≤ r+1 by omega)).mpr
      rw [show r+1-(j+1)=r-j by omega]
      exact (side_peaks hr).trim (by omega)
        ((reflected_step hr (show j ≤ r+1 by omega)).mp hj')
    intro j hj hj'
    change f j < 0
    by_cases hl : j ≤ m
    · exact below_ends hf hm turn j hj hl
    have hsym : f j = f (r+2-j) := by
      unfold f pairAt
      rw [show r+2-(r+2-j)=j by omega, add_comm]
    rw [hsym]
    exact below_ends hf hm turn _ (by omega) (by unfold m at *; omega)

/-- The signed half-row changes sign strictly at the two quarter indices. -/
theorem quarter_negative {h : ℕ} (hh : 1 ≤ h) : side h (h/2+1) < 0 := by
  have v := negative_pairs hh (h/2+1) (by omega) (by omega)
  have u := seq_anti (side_shape hh).down
    (show h+1-(h/2+1) ≤ h/2+1 by omega) (by omega)
  linarith

#print axioms negative_pairs
#print axioms quarter_negative
end BernoulliClock
