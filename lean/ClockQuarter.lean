import ClockCenter
import ClockDuplicate

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock

private theorem side_duplication (h : ℕ) :
    (2:ℚ)^h * binSum h (side h) 0 = side h h := by
  have linear (k i : ℕ) :
      binSum k (side h) i = (-1:ℚ)^(h+1) * binSum k (raw (2*h)) i := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [binSum, binSum, mul_add, ih i, ih (i+1)]
  rw [linear, mul_left_comm, raw_duplication]
  rfl

private theorem bin_ends (f : ℕ → ℚ) (k i j : ℕ) (hk : 1 ≤ k)
    (hp : ∀ u v, i ≤ u → j ≤ v → u+v=k+i+j → f u + f v ≤ 0) :
    binSum k f i + binSum k f j ≤ f i+f (j+k)+(f (i+k)+f j) := by
  induction k, hk using Nat.le_induction generalizing i j with
  | base => simp only [binSum]; linarith
  | succ k hk ih =>
    have hl := ih i (j+1) (fun u v hu hv huv => hp u v hu (by omega) (by omega))
    have hr := ih (i+1) j (fun u v hu hv huv => hp u v (by omega) hv (by omega))
    rw [show j+1+k=j+(k+1) by omega] at hl
    rw [show i+1+k=i+(k+1) by omega] at hr
    rw [binSum, binSum]
    linarith [hp (i+k) (j+1) (by omega) (by omega) (by omega),
      hp (i+1) (j+k) (by omega) (by omega) (by omega)]

private theorem gap_strict {h : ℕ} (hh : 2 ≤ h) :
    (2:ℚ)^h * (side h 0 + side h h) < side h h := by
  have hn : 1 ≤ h := by omega
  have hpow : (h:ℚ)+1 < 2^h := by
    induction h, hh using Nat.le_induction with
    | base => norm_num
    | succ h hh ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [ih (by omega), show (0:ℚ) ≤ h by positivity]
  have e : ((h:ℚ)+1) * (side h 0 + side h h) ≤ side h h := by
    linarith [endpoint_gap hn]
  have hs : side h 0 + side h h < 0 := neg_of_mul_neg_right
    (e.trans_lt (side_shape hn).middle) (by positivity)
  exact (mul_lt_mul_of_neg_right hpow hs).trans_le e

/-- The last strictly positive entry on the left of the signed even row. -/
theorem quarter_positive {h : ℕ} (hh : 1 ≤ h) : 0 < side h (h/2) := by
  by_cases ho : h=1
  · subst h
    simpa [pref] using (side_shape (h:=1) le_rfl).positive 1 le_rfl le_rfl
  by_contra! hn
  have mid : pairAt (side h) h (h/2) ≤ 0 := by
    exact add_nonpos hn ((seq_anti (side_shape hh).down (i:=h/2) (j:=h-h/2)
      (by omega) (by omega)).trans hn)
  have p (u v : ℕ) (huv : u+v=h) (hu : u ≤ v) : side h u + side h v ≤ 0 := by
    have hp := ((side_peaks hh).inside (i:=u) (j:=h/2) (by omega) (by omega)).trans mid
    rwa [pairAt, show h-u=v by omega] at hp
  have s := bin_ends (side h) h 0 0 hh (by
    intro u v _ _ hsum
    rcases le_total u v with hu|hv
    · exact p u v (by omega) hu
    · rw [add_comm]
      exact p v u (by omega) hv)
  simp only [zero_add] at s
  have b : binSum h (side h) 0 ≤ side h 0 + side h h := by linarith
  have e := (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2:ℚ)^h)).trans_lt
    (gap_strict (by omega))
  exact e.ne (side_duplication h)

#print axioms quarter_positive
end BernoulliClock
