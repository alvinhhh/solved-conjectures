import PaleyChar
import PaleyCut

/-! Doubling the argument of the quadratic character determines the half sum.
If 2 is a nonsquare it also forces a vanishing quarter sum. -/

namespace PaleyDice
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def part (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ :=
  ∑ x : ZMod p, if x.val ≤ n then χ x else 0

theorem part_zero : part p 0 = 0 := by
  unfold part
  refine sum_eq_zero fun x _ => ?_
  split
  · have hx : x = 0 := (ZMod.val_eq_zero x).mp (by omega)
    rw [hx, chi_zero]
  · rfl

theorem part_step {k : ℕ} (hk : k < p / 2) :
    part p (k+1) = part p k + 1 ∨ part p (k+1) = part p k - 1 := by
  let z : ZMod p := ↑(k+1)
  have hz : z.val = k+1 := ZMod.val_cast_of_lt (by omega)
  have hne : z ≠ 0 := ZMod.val_pos.mp (by omega)
  have h : part p (k+1) = part p k + χ z := by
    have hzsum : (∑ x : ZMod p, if x = z then χ z else 0) = χ z := by simp
    unfold part
    rw [← hzsum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = z
    · subst x
      rw [hz, ite_eq_left (le_refl _), ite_eq_right (by omega : ¬ k+1 ≤ k), ite_eq_left rfl, zero_add]
    have hne' : x.val ≠ z.val := fun he => hx (ZMod.val_injective p he)
    rw [ite_eq_right hx, add_zero]
    split_ifs <;> omega
  rcases quadraticChar_dichotomy hne with hχ | hχ
  · exact Or.inl (h.trans (congrArg (part p k + ·) hχ))
  · right
    change χ z = -1 at hχ
    omega

theorem twice_moment (hs : 3 < p) (hp : p % 4 = 3) :
    χ (2 : ZMod p) * moment p =
      2 * moment p + (p : ℤ) * part p (p/2) := by
  have h2 := two_ne hs
  have he : (∑ x : ZMod p, χ (2*x) * ((2*x).val : ℤ)) = moment p :=
    Equiv.sum_comp (Equiv.mulLeft₀ 2 h2) fun x => χ x * (x.val : ℤ)
  have hχ : χ (2 : ZMod p) * χ (2 : ZMod p) = 1 := by
    rw [← pow_two]
    exact quadraticChar_sq_one h2
  calc
    _ = ∑ x : ZMod p, χ x * ((2*x).val : ℤ) := by
      rw [← he, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [chi_mul, ← mul_assoc, ← mul_assoc, hχ, one_mul]
    _ = 2 * moment p + (p : ℤ) * part p (p/2) -
          (p : ℤ) * (∑ x : ZMod p, χ x) := by
      unfold moment part
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [two_mul]
      by_cases hx : x.val ≤ p / 2
      · rw [ite_eq_left hx, ZMod.val_add_of_lt (by omega : x.val + x.val < p), Nat.cast_add]
        ring
      · have hxx : p ≤ x.val + x.val := by omega
        rw [ite_eq_right hx, ZMod.val_add_of_le hxx, Nat.cast_sub hxx, Nat.cast_add]
        ring
    _ = _ := by rw [chi_sum hp, mul_zero, sub_zero]

theorem quarter_sum (hs : 3 < p) (hp : p % 4 = 3) (hc : χ (2 : ZMod p) = -1) :
    part p (p/2/2) = 0 := by
  let a := p/2/2
  let u : ℕ → ZMod p → ℤ := fun n x => if x.val ≤ n then χ x else 0
  have he : (∑ x : ZMod p, u (p/2) (2*x)) = part p (p/2) :=
    Equiv.sum_comp (Equiv.mulLeft₀ 2 (two_ne hs)) (u (p/2))
  have hn (k : ℕ) : (∑ x : ZMod p, u k (-x)) = part p k :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) (u k)
  have eqn (x : ZMod p) : u (p/2) (2*x) = -u a x + (u (p/2) (-x) - u a (-x)) := by
    by_cases hx : x = 0
    · simp [hx, u]
    have hl := x.val_lt
    have hva : 0 < x.val := ZMod.val_pos.mpr hx
    unfold u a
    rw [chi_mul, hc, neg_one_mul, chi_neg hp, ZMod.neg_val, ite_eq_right hx, two_mul]
    rcases lt_or_ge (x.val+x.val) p with ht | ht
    · rw [ZMod.val_add_of_lt ht]
      split_ifs <;> omega
    · rw [ZMod.val_add_of_le ht]
      split_ifs <;> omega
  simp only [eqn, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, hn] at he
  change -part p (p/2/2) + (part p (p/2) - part p (p/2/2)) = part p (p/2) at he
  omega

/-- An admissible translation makes the nonzero dice have a common key sum,
and gives the same orientation to the zero die's comparisons. -/
theorem translation (hs : 3 < p) (hp : p % 4 = 3) :
    ∃ h : ℤ, ∃ t ≤ p/2, moment p = -(p : ℤ) * h ∧ part p t = h ∧
      ((0 < h ∧ part p (p/2-t) < h) ∨ (h < 0 ∧ h < part p (p/2-t))) := by
  obtain ⟨h, hh, hb⟩ := moment_factor hs hp
  have he := twice_moment hs hp
  rw [hb] at he
  have hn : (p : ℤ) ≠ 0 := by omega
  have hend : part p (p/2) = h ∨
      (part p (p/2) = 3*h ∧ part p (p/2/2) = 0) := by
    rcases quadraticChar_dichotomy (two_ne hs) with hχ | hχ
    · change χ (2 : ZMod p) = 1 at hχ
      rw [hχ] at he
      left
      apply mul_left_cancel₀ hn
      linarith only [he]
    · change χ (2 : ZMod p) = -1 at hχ
      rw [hχ] at he
      refine Or.inr ⟨?_, quarter_sum hs hp hχ⟩
      apply mul_left_cancel₀ hn
      linarith only [he]
  obtain ⟨t, ht, hsum, hsign⟩ := choose_cut (p/2) h (part p) (by omega) hh part_zero
    (fun _ hk => part_step hk) hend
  exact ⟨h, t, ht, hb, hsum, hsign⟩

end
end PaleyDice

#print axioms PaleyDice.part_zero
#print axioms PaleyDice.part_step
#print axioms PaleyDice.twice_moment
#print axioms PaleyDice.quarter_sum
#print axioms PaleyDice.translation
