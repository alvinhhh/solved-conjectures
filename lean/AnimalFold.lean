import AnimalSwap

/-! Sum the two orientations of each pair, passing the antisymmetric factor from the center to the ends. -/

namespace DirectedAnimals.Quota

open Finset
open scoped Classical

def front (d : ℕ) (P : Pops) (i : ℕ) : ℤ :=
  start d (row P 0) * ∏ j ∈ range i, minor d (row P j) (row P (j+1))

def level (d : ℕ) (P : Pops) (k r i : ℕ) : ℤ :=
  front d P i * (∏ j ∈ Ico i k, across d P j) * terminal d P k r

def gain (d : ℕ) (P : Pops) (k r : ℕ) : ℤ :=
  front d P k * finish d (row P k) (after P k 0) * beyond d P k r

variable {P : Pops} {k i d n r : ℕ}

@[simp] theorem front_zero (d : ℕ) (P : Pops) : front d P 0 = start d (row P 0) := by
  simp [front]

theorem front_succ (d : ℕ) (P : Pops) (i : ℕ) :
    front d P (i+1) = front d P i * minor d (row P i) (row P (i+1)) := by
  rw [front,front,prod_range_succ,mul_assoc]

theorem flip_front (d : ℕ) (P : Pops) (i : ℕ) :
    front d (flip i P) i = -front d P i := by
  cases i with
  | zero => simp [flip_start]
  | succ i =>
    have same : front d (flip (i+1) P) i = front d P i := by
      rw [front,front,flip_other_row P (Nat.succ_ne_zero _).symm]
      congr 1
      refine prod_congr rfl ?_
      intro j hj
      rw [mem_range] at hj
      rw [flip_other_row P (show j ≠ i+1 by omega),
          flip_other_row P (show j+1 ≠ i+1 by omega)]
    rw [front_succ,front_succ,same,flip_same,flip_other_row P (by omega),flip_other,mul_neg]

theorem level_step (d : ℕ) (P : Pops) (h : i < k) (r : ℕ) :
    level d P k r i + level d (flip i P) k r i = level d P k r (i+1) := by
  unfold level
  rw [prod_eq_prod_Ico_succ_bot h,prod_eq_prod_Ico_succ_bot h (across d (flip i P)),
      flip_front,flip_suffix,flip_terminal d P h,front_succ]
  unfold across
  rw [flip_same,flip_other_row P (show i+1 ≠ i by omega),minor]
  ring

theorem level_last (d : ℕ) (P : Pops) (k r : ℕ) :
    level d P k r k + level d (flip k P) k r k = gain d P k r := by
  simp only [level,Ico_self,prod_empty,mul_one,flip_front,terminal,flip_same,Prod.snd_swap,
    flip_after P (le_refl k),flip_beyond d P (le_refl k),gain,finish]
  ring

theorem level_first (hd : 0 < d) (h : occupied P (frame k r)) :
    level d P k r 0 = (rooted d P 1 : ℤ) - rooted d P 0 := by
  rw [level,front_zero,← range_eq_Ico,paired_gain hd h]

theorem double_sum (h : i ≤ k) (f g mass : Pops → ℤ) (n r : ℕ)
    (symm : ∀ P, mass (flip i P) = mass P)
    (step : ∀ P, f P + f (flip i P) = g P) :
    (∑ P ∈ profiles (frame k r) n, mass P*g P) =
       2*∑ P ∈ profiles (frame k r) n, mass P*f P := by
  simp_rw [← step,mul_add]
  rw [sum_add_distrib,two_mul]
  congr 1
  have t := sum_flip h (fun P => mass P*f P) n r
  simpa only [symm] using t

theorem partial_sum (hd : 0 < d) (h : i ≤ k) (mass : Pops → ℤ) (n r : ℕ)
    (symm : ∀ j ≤ k, ∀ P, mass (flip j P) = mass P) :
    (∑ P ∈ profiles (frame k r) n, mass P*level d P k r i) =
    2^i * ∑ P ∈ profiles (frame k r) n, mass P*((rooted d P 1 : ℤ)-rooted d P 0) := by
  induction i with
  | zero =>
    rw [pow_zero,one_mul]
    refine sum_congr rfl ?_
    intro P hp
    rw [level_first hd (mem_profiles.mp hp).1]
  | succ i ih =>
    have a : i < k := by omega
    rw [double_sum a.le (fun P => level d P k r i) _ mass n r (symm i a.le)
          (fun P => level_step d P a r),ih a.le,pow_succ]
    ring

/-- Exact identity for every weight invariant under swapping the paired populations. -/
theorem reflection_sum (hd : 0 < d) (mass : Pops → ℤ) (k n r : ℕ)
    (symm : ∀ j ≤ k, ∀ P, mass (flip j P) = mass P) :
    (∑ P ∈ profiles (frame k r) n, mass P*gain d P k r) =
    2^(k+1) * ∑ P ∈ profiles (frame k r) n, mass P*((rooted d P 1 : ℤ)-rooted d P 0) := by
  rw [double_sum (le_refl k) (fun P => level d P k r k) _ mass n r (symm k le_rfl)
        (fun P => level_last d P k r),partial_sum hd (le_refl k) mass n r symm,pow_succ]
  ring

theorem sum_gain (hd : 0 < d) (k n r : ℕ) :
    (∑ P ∈ profiles (frame k r) n, gain d P k r) =
    2^(k+1) * ((Nat.card (Fixed d n (frame k r) 1) : ℤ)-Nat.card (Fixed d n (frame k r) 0)) := by
  have a : (1 : ℤ) ∈ frame k r := by rw [mem_frame]; omega
  have b : (0 : ℤ) ∈ frame k r := by rw [mem_frame]; omega
  rw [by_profile hd n a,by_profile hd n b,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  simpa only [one_mul] using
    reflection_sum hd (fun _ => 1) k n r (fun _ _ _ => rfl)

end DirectedAnimals.Quota
