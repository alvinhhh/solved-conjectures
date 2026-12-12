import PaleyHalves

/-! Rotate a translated ranking by nonzero squares, inserting the origin
at the median. The two orbits of nonzero labels have equal key sums. -/

namespace PaleyDice
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def key (t : ℕ) (x : ZMod p) : ℕ := ((t : ZMod p) - x).val

def rank (t : ℕ) (x : ZMod p) : ℕ :=
  if x = 0 then p/2 + 1
  else key t x + (if key t x < t then 1 else 0) + (if p/2 < key t x then 1 else 0)

def margin (t : ℕ) (i j : ZMod p) : ℤ :=
  ∑ r ∈ squares p, if rank t (r*j) < rank t (r*i) then (1 : ℤ) else -1

private theorem val_diff (x y : ZMod p) :
    ((x-y).val : ℤ) = (x.val : ℤ) - y.val + if x.val < y.val then (p : ℤ) else 0 := by
  by_cases h : x.val < y.val
  · have hne : y - x ≠ 0 := sub_ne_zero.mpr fun he => by subst y; omega
    have := y.val_lt
    rw [← neg_sub y x, ZMod.neg_val, ite_eq_right hne, ZMod.val_sub h.le, ite_eq_left h]
    omega
  · rw [ZMod.val_sub (le_of_not_gt h), ite_eq_right h]
    omega

private theorem key_formula {t : ℕ} (ht : t ≤ p/2) (x : ZMod p) :
    (key t x : ℤ) = (t : ℤ) - x.val + if t < x.val then (p : ℤ) else 0 := by
  have := x.val_lt
  rw [key, val_diff, ZMod.val_cast_of_lt (show t < p by omega)]

private theorem key_ne {t : ℕ} (ht : t ≤ p/2) {x : ZMod p} (hx : x ≠ 0) :
    key t x ≠ t := by
  have hk := key_formula ht x
  have := x.val_lt
  have := ZMod.val_pos.mpr hx
  split at hk <;> omega

theorem rank_bounds {t : ℕ} (ht : t ≤ p/2) (x : ZMod p) :
    1 ≤ rank t x ∧ rank t x ≤ p := by
  have hk : key t x < p := ZMod.val_lt _
  by_cases hx : x = 0
  · rw [rank, ite_eq_left hx]
    omega
  have := key_ne ht hx
  rw [rank, ite_eq_right hx]
  split_ifs <;> omega

private theorem rank_low {t : ℕ} (ht : t ≤ p/2) {x : ZMod p} (hx : x ≠ 0) :
    rank t x < p/2 + 1 ↔ key t x ≤ p/2 := by
  have := key_ne ht hx
  rw [rank, ite_eq_right hx]
  split_ifs <;> omega

private theorem rank_ne_middle {t : ℕ} (ht : t ≤ p/2) {x : ZMod p} (hx : x ≠ 0) :
    rank t x ≠ p/2 + 1 := by
  have := key_ne ht hx
  rw [rank, ite_eq_right hx]
  split_ifs <;> omega

private theorem rank_lt {t : ℕ} (ht : t ≤ p/2) {x y : ZMod p}
    (hx : x ≠ 0) (hy : y ≠ 0) : rank t x < rank t y ↔ key t x < key t y := by
  have hnx := key_ne ht hx
  have hny := key_ne ht hy
  rw [rank, ite_eq_right hx, rank, ite_eq_right hy]
  split_ifs <;> omega

theorem rank_injective {t : ℕ} (ht : t ≤ p/2) : Function.Injective (rank (p := p) t) := by
  intro x y he
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exact hx.trans hy.symm
    rw [rank, ite_eq_left hx] at he
    exact False.elim (rank_ne_middle ht hy he.symm)
  by_cases hy : y = 0
  · have he' : rank t y = p/2 + 1 := by rw [rank, ite_eq_left hy]
    exact False.elim (rank_ne_middle ht hx (he.trans he'))
  have hxy := rank_lt ht hx hy
  have hyx := rank_lt ht hy hx
  have hk : key t x = key t y := by omega
  have hh : (t : ZMod p) - x = (t : ZMod p) - y := ZMod.val_injective p hk
  simpa only [sub_sub_cancel] using congrArg (fun z => (t : ZMod p) - z) hh

private theorem key_sum {t : ℕ} {h : ℤ} (hp : p % 4 = 3) (ht : t ≤ p/2)
    (hb : moment p = -(p : ℤ) * h) (hs : part p t = h) :
    (∑ x : ZMod p, χ x * (key t x : ℤ)) = 0 := by
  calc
    _ = (∑ x : ZMod p, χ x) * ((t : ℤ) + p) - moment p - (p : ℤ) * part p t := by
      unfold moment part
      rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [key_formula ht]
      rcases lt_or_ge t x.val with h' | h'
      · rw [ite_eq_left h', ite_eq_right (not_le.mpr h')]
        ring
      · rw [ite_eq_right (not_lt.mpr h'), ite_eq_left h']
        ring
    _ = 0 := by rw [chi_sum hp, hb, hs]; ring

private theorem compare_key {t : ℕ} (ht : t ≤ p/2) {x y : ZMod p}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    (p : ℤ) * (if rank t y < rank t x then (1 : ℤ) else -1) =
      2 * (key t x : ℤ) - 2 * (key t y : ℤ) - 2 * ((y-x).val : ℤ) + p := by
  have hd := val_diff ((t : ZMod p) - x) ((t : ZMod p) - y)
  rw [show (t : ZMod p) - x - (t - y) = y - x by ring] at hd
  change ((y-x).val : ℤ) = (key t x : ℤ) - key t y +
    if key t x < key t y then (p : ℤ) else 0 at hd
  have hk : key t x ≠ key t y := by
    intro he
    have hh : (t : ZMod p) - x = (t : ZMod p) - y := ZMod.val_injective p he
    apply hne
    simpa only [sub_sub_cancel] using congrArg (fun z => (t : ZMod p) - z) hh
  simp only [rank_lt ht hy hx]
  rcases lt_or_gt_of_ne hk with hl | hl
  · rw [ite_eq_left hl] at hd
    rw [ite_eq_right (not_lt.mpr hl.le), mul_neg_one]
    omega
  · rw [ite_eq_right (not_lt.mpr hl.le)] at hd
    rw [ite_eq_left hl, mul_one]
    omega

theorem margin_nonzero {t : ℕ} {h : ℤ} (hp : p % 4 = 3) (ht : t ≤ p/2)
    (hb : moment p = -(p : ℤ) * h) (hs : part p t = h)
    {i j : ZMod p} (hi : i ≠ 0) (hj : j ≠ 0) (hne : i ≠ j) :
    margin t i j = h * χ (j-i) := by
  have hi' := orbit_sum (fun x => (key t x : ℤ)) hi
  have hj' := orbit_sum (fun x => (key t x : ℤ)) hj
  have hz := key_sum hp ht hb hs
  rw [hz, mul_zero, add_zero] at hi' hj'
  have hd := orbit_sum (fun x : ZMod p => (x.val : ℤ)) (sub_ne_zero.mpr hne.symm)
  change 2 * (∑ r ∈ squares p, ((r*(j-i)).val : ℤ)) =
    (∑ x : ZMod p, (x.val : ℤ)) - ((0 : ZMod p).val : ℤ) + χ (j-i) * moment p at hd
  rw [sum_val hp, ZMod.val_zero, Nat.cast_zero, sub_zero, hb] at hd
  have hpp : (p : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hpp
  calc
    _ = ∑ r ∈ squares p, (2 * (key t (r*i) : ℤ) - 2 * (key t (r*j) : ℤ)
          - 2 * ((r*(j-i)).val : ℤ) + p) := by
      unfold margin
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have hr' := square_ne hr
      rw [mul_sub]
      exact compare_key ht (mul_ne_zero hr' hi) (mul_ne_zero hr' hj)
        (fun e => hne (mul_left_cancel₀ hr' e))
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, hi', hj', hd, sum_const, nsmul_eq_mul, squares_card hp]
      ring

private def prefixMark (k : ℕ) (x : ZMod p) : ℤ :=
  if x.val ≤ k then 1 else 0

private theorem prefix_count {k : ℕ} (hk : k < p) :
    (∑ x : ZMod p, prefixMark k x) = (k : ℤ) + 1 := by
  induction k with
  | zero =>
    simp [prefixMark, ZMod.val_eq_zero]
  | succ k ih =>
    let z : ZMod p := ↑(k+1)
    have hz : z.val = k+1 := ZMod.val_cast_of_lt hk
    have he (x : ZMod p) :
        prefixMark (k+1) x = prefixMark k x + if x = z then 1 else 0 := by
      by_cases h : x = z
      · subst x
        simp [prefixMark, hz]
      have hv : x.val ≠ z.val := fun eq => h (ZMod.val_injective p eq)
      rw [ite_eq_right h, add_zero]
      unfold prefixMark
      split_ifs <;> omega
    simp only [he, sum_add_distrib, ih (by omega), sum_ite_eq', mem_univ, ite_true]
    omega

private def low (t : ℕ) (x : ZMod p) : ℤ :=
  prefixMark t x + prefixMark (p/2-t) (-x)

private theorem low_sum {t : ℕ} (ht : t ≤ p/2) (hp : p % 4 = 3) :
    (∑ x : ZMod p, low t x) = (p/2 : ℕ) + (2 : ℤ) := by
  have hn : (∑ x : ZMod p, prefixMark (p/2-t) (-x)) =
      ∑ x : ZMod p, prefixMark (p/2-t) x :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) (prefixMark (p/2-t))
  unfold low
  rw [sum_add_distrib, hn, prefix_count (by omega : t < p),
    prefix_count (by omega : p/2-t < p)]
  omega

private theorem low_twist (t : ℕ) (hp : p % 4 = 3) :
    (∑ x : ZMod p, χ x * low t x) = part p t - part p (p/2-t) := by
  have hn : (∑ x : ZMod p, if (-x).val ≤ p/2-t then χ (-x) else 0) = part p (p/2-t) :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => if x.val ≤ p/2-t then χ x else 0)
  rw [← hn, part, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [low, chi_neg hp]
  unfold prefixMark
  split_ifs <;> ring

private theorem low_score {t : ℕ} (ht : t ≤ p/2) {x : ZMod p} (hx : x ≠ 0) :
    (if rank t x < rank t (0 : ZMod p) then (1 : ℤ) else -1) = 2 * low t x - 1 := by
  have hp := key_formula ht x
  have hv := x.val_lt
  have hn := ZMod.val_pos.mpr hx
  have hmid : rank t (0 : ZMod p) = p/2+1 := by simp [rank]
  simp only [hmid, rank_low ht hx]
  unfold low prefixMark
  rw [ZMod.neg_val, ite_eq_right hx]
  split at hp <;> split_ifs <;> omega

theorem margin_zero {t : ℕ} (hp : p % 4 = 3) (ht : t ≤ p/2)
    {j : ZMod p} (hj : j ≠ 0) :
    margin t 0 j = χ j * (part p t - part p (p/2-t)) := by
  have ho := orbit_sum (low t) hj
  have hz : low t (0 : ZMod p) = 2 := by simp [low, prefixMark]
  rw [low_sum ht hp, hz, low_twist t hp] at ho
  calc
    _ = ∑ r ∈ squares p, (2 * low t (r*j) - 1) := by
      unfold margin
      refine sum_congr rfl fun r hr => ?_
      rw [mul_zero]
      exact low_score ht (mul_ne_zero (square_ne hr) hj)
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, squares_card hp, mul_one]
      omega

theorem margin_swap {t : ℕ} (ht : t ≤ p/2) {i j : ZMod p} (hne : i ≠ j) :
    margin t i j = -margin t j i := by
  unfold margin
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun r hr => ?_
  have hd : rank t (r*i) ≠ rank t (r*j) := by
    intro he
    exact hne (mul_left_cancel₀ (square_ne hr) (rank_injective ht he))
  split_ifs <;> omega

end
end PaleyDice

#print axioms PaleyDice.rank_bounds
#print axioms PaleyDice.rank_injective
#print axioms PaleyDice.margin_nonzero
#print axioms PaleyDice.margin_zero
#print axioms PaleyDice.margin_swap
