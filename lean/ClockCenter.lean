import ClockHalf

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset

/-- Sums of terms whose indices add to n. -/
def pairAt (f : ℕ → ℚ) (n i : ℕ) := f i + f (n-i)

def Peaks (f : ℕ → ℚ) (n : ℕ) : Prop :=
  ∀ i, 2*i < n → pairAt f n i ≤ pairAt f n (i+1)

theorem Peaks.inside {f : ℕ → ℚ} {n : ℕ} (s : Peaks f n)
    {i j : ℕ} (hij : i ≤ j) (hjn : i+j ≤ n) : pairAt f n i ≤ pairAt f n j := by
  have hs : ∀ u < (n+1)/2, pairAt f n u ≤ pairAt f n (u+1) :=
    fun u hu => s u (by omega)
  by_cases h : j ≤ (n+1)/2
  · exact seq_mono hs hij h
  have hr : pairAt f n j = pairAt f n (n-j) := by
    rw [pairAt, pairAt, Nat.sub_sub_self (by omega), add_comm]
  rw [hr]
  exact seq_mono hs (by omega) (by omega)

/-- If a symmetric block has nonnegative sum, the inner block does too. -/
theorem Peaks.trim {f : ℕ → ℚ} {n i : ℕ} (s : Peaks f n)
    (hi : 2*i+1 ≤ n) (hc : pref f i ≤ pref f (n+1-i)) :
    pref f (i+1) ≤ pref f (n-i) := by
  by_cases ha : pairAt f n i ≤ 0
  · rw [show n+1-i = n-i+1 by omega, pref_step] at hc
    rw [pref_step]
    unfold pairAt at ha
    linarith
  · have hp := pair_span f (l:=i+1) (r:=n-i) (by omega)
    have hz : 0 ≤ ∑ j ∈ range (n-i-(i+1)), (f (i+1+j)+f (n-i-1-j)) := by
      apply sum_nonneg
      intro j hj
      rw [mem_range] at hj
      have ht := s.inside (i:=i) (j:=i+1+j) (by omega) (by omega)
      rw [show n-i-1-j=n-(i+1+j) by omega]
      exact (le_of_not_ge ha).trans ht
    linarith

theorem Peaks.shrink {f : ℕ → ℚ} {n : ℕ} (s : Peaks f n)
    (h : 0 ≤ pref f (n+1)) {i : ℕ} (hi : 2*i ≤ n+1) :
    pref f i ≤ pref f (n+1-i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [show n+1-(i+1)=n-i by omega]
    exact s.trim (by omega) (ih (by omega))

/-- The prefix of a left half increases under reflection toward the middle. -/
theorem pref_mirror {h : ℕ} (hh : 1 ≤ h) {i : ℕ} (hi : 2*i ≤ h) :
    pref (side h) i ≤ pref (side h) (h-i) := by
  induction h, hh using Nat.le_induction generalizing i with
  | base =>
    have hz : i=0 := by omega
    rw [hz, pref_zero, Nat.sub_zero]
    exact ((side_shape (h:=1) le_rfl).positive 1 le_rfl le_rfl).le
  | succ h hh ih =>
    have hs : Peaks (side (h+1)) h := by
      intro j hj
      have h1 := ih (i:=j) (by omega)
      have h2 : pref (side h) j ≤ pref (side h) (h-(j+1)) := by
        rcases pref_min (side_shape hh).down (a:=j) (b:=h-j) (j:=h-(j+1))
          (by omega) (by omega) (by omega) with hp|hp
        · exact hp
        · exact h1.trans hp
      have ep := side_drop hh (h-(j+1))
      rw [show h-(j+1)+1 = h-j by omega] at ep
      simp only [pairAt]
      linarith [side_drop hh j]
    exact hs.shrink ((side_shape (h:=h+1) (by omega)).positive (h+1) (by omega) le_rfl).le hi

theorem side_peaks {h : ℕ} (hh : 1 ≤ h) : Peaks (side h) h := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  intro i hi
  by_cases hz : r=0
  · subst r
    rw [show i=0 by omega]
    simp [pairAt, add_comm]
  have hr : 1 ≤ r := by omega
  have hm := pref_mirror hr (i:=i) (by omega)
  have he := side_drop hr (r-i)
  rw [show r-i+1=r+1-i by omega] at he
  rw [pairAt, pairAt, Nat.succ_eq_add_one r, Nat.add_sub_add_right]
  linarith [side_drop hr i]

theorem endpoint_gap {h : ℕ} (hh : 1 ≤ h) :
    ((h:ℚ)+1) * side h 0 ≤ h * (-side h h) := by
  let f := side h
  have hx : (∑ _i ∈ range (h+1), (f 0 + f h)) ≤
      ∑ i ∈ range (h+1), (f i + f (h-i)) := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    simpa only [pairAt, Nat.sub_zero] using
      (side_peaks hh).inside (Nat.zero_le i) (by omega)
  have ht := pair_span f (l:=0) (r:=h+1) (by omega)
  simp only [Nat.sub_zero, Nat.add_sub_cancel, zero_add, pref_zero, sub_zero] at ht
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, ← ht, pref_step] at hx
  unfold f at hx
  linarith [side_mean hh]

#print axioms pairAt
#print axioms Peaks
#print axioms Peaks.inside
#print axioms Peaks.trim
#print axioms Peaks.shrink
#print axioms pref_mirror
#print axioms side_peaks
#print axioms endpoint_gap
end BernoulliClock
