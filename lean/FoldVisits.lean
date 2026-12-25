import Std

/-! Folded strips. All positions and offsets are zero-based. -/
namespace FoldGap

/-- The repeated word d-1, ..., 0, 0, ..., d-1 at offset n. -/
def letter (d n : Nat) : Nat :=
  let t := n % (2*d)
  if t < d then d-1-t else t-d

/-- Number of visits in the initial t letters of a single period. -/
def partialVisits (d i t : Nat) : Nat :=
  if t+i < d then 0 else if t ≤ d+i then 1 else 2

def visits (d i n : Nat) : Nat :=
  2 * (n / (2*d)) + partialVisits d i (n % (2*d))

theorem visits_add_periods {d : Nat} (hd : 0 < d) (i n q : Nat) :
    visits d i (n + 2*d*q) = visits d i n + 2*q := by
  unfold visits
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2*d), Nat.add_mul_mod_self_left,
      Nat.mul_add]
  omega

theorem visits_period {d : Nat} (hd : 0 < d) (i n : Nat) :
    visits d i (n + 2*d) = visits d i n + 2 := by
  simpa using visits_add_periods hd i n 1

theorem visits_zero {d i : Nat} (hi : i < d) : visits d i 0 = 0 := by
  simp [visits, partialVisits, hi]

theorem visits_short {d t : Nat} (ht : t < 2*d) (i : Nat) :
    visits d i t = partialVisits d i t := by
  simp [visits, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]

theorem partial_step {d i t : Nat} (_hi : i < d) (_ht : t < 2*d) :
    partialVisits d i (t+1) =
      partialVisits d i t + if (if t < d then d-1-t else t-d) = i then 1 else 0 := by
  unfold partialVisits
  split <;> split <;> repeat first | omega | split

/-- The closed formula increments once exactly at the displayed letter. -/
theorem visits_step {d i : Nat} (hi : i < d) (n : Nat) :
    visits d i (n+1) = visits d i n + if letter d n = i then 1 else 0 := by
  have hd : 0 < d := by omega
  have ht := Nat.mod_lt n (by omega : 0 < 2*d)
  have he := Nat.mod_add_div n (2*d)
  have hstep := partial_step hi ht
  change partialVisits d i (n % (2*d)+1) =
    partialVisits d i (n % (2*d)) + (if letter d n = i then 1 else 0) at hstep
  have hfull : visits d i (n % (2*d)+1) = partialVisits d i (n % (2*d)+1) := by
    by_cases h : n % (2*d)+1 < 2*d
    · exact visits_short h i
    · rw [show n % (2*d)+1 = 2*d by omega]
      have hp := visits_period hd i 0
      rw [Nat.zero_add, visits_zero hi] at hp
      rw [hp]
      unfold partialVisits
      split <;> repeat first | omega | split
  rw [show n+1 = n % (2*d)+1 + 2*d*(n / (2*d)) by omega, visits_add_periods hd,
      hfull, hstep]
  unfold visits
  omega

theorem visits_mono {d i a b : Nat} (hi : i < d) (h : a ≤ b) :
    visits d i a ≤ visits d i b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [visits_step hi]; omega

/-- Only a proper nonempty descending prefix gives an ascent, of size one. -/
theorem ascent {d j : Nat} (_hj : j+1 < d) (n : Nat) :
    visits d (j+1) n ≤ visits d j n + 1 ∧
    (visits d j n < visits d (j+1) n ↔ n % (2*d) + (j+1) = d) := by
  unfold visits partialVisits
  split <;> split <;> repeat first | omega | split

/-- Admissible residues for a strip that is decreasing by itself. -/
theorem strip_criterion (d n : Nat) :
    (∀ j, j+1 < d → visits d (j+1) n ≤ visits d j n) ↔
      n % (2*d) = 0 ∨ d ≤ n % (2*d) := by
  constructor
  · intro h
    by_cases good : n % (2*d) = 0 ∨ d ≤ n % (2*d)
    · exact good
    let j := d - n % (2*d) - 1
    have hj : j+1 < d := by unfold j; omega
    have hlt := (ascent hj n).2.mpr (by unfold j; omega)
    have hle := h j hj
    omega
  · intro good j hj
    have h := (ascent hj n).2
    omega

end FoldGap
