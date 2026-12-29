import HallBijection
import HallNormalize

/-! Explicit counts for all complements and for the complements containing
the origin. Each slot contributes one independent base-p digit. -/

namespace HallShift.Chart

open scoped Classical

variable {P Q I : Type} {n p : ℕ} [AddCommGroup P] [Fintype P]
    [AddCommGroup Q] [Fintype Q] (d : Chart P n p) (a : I → P × Q)

noncomputable def exponent : ℕ :=
  ∑ i : d.Red a, Fintype.card (Q ⧸ d.jumps a i.val) * p ^ Fintype.card (d.Lower a i.val)

theorem slot_size (i : d.Red a) : Fintype.card (d.Slot a i) =
    Fintype.card (Q ⧸ d.jumps a i.val) * p ^ Fintype.card (d.Lower a i.val) := by
  unfold Slot Prefix
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

theorem label_size : Fintype.card (d.Labels a) = p ^ d.exponent a := by
  unfold Labels exponent
  rw [Fintype.card_pi,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_fun,Fintype.card_fin,d.slot_size a i]

variable [NeZero p]

theorem exponent_bound : Fintype.card (d.Red a) ≤ d.exponent a := by
  calc
    _ = ∑ _ : d.Red a, (1 : ℕ) := by simp
    _ ≤ d.exponent a := by
      unfold exponent
      apply Finset.sum_le_sum
      intro i _
      rw [← d.slot_size a i]
      exact Fintype.card_pos

variable [Fintype I]

omit [NeZero p] [AddCommGroup Q] [Fintype Q] in
theorem key_count (bij : Function.Bijective (d.key a)) :
    Fintype.card I = p ^ Fintype.card (d.Red a) := by
  rw [Fintype.card_congr (Equiv.ofBijective _ bij)]
  unfold Input
  rw [Fintype.card_fun,Fintype.card_fin]

variable (cop : (Fintype.card P).Coprime (Fintype.card Q))
    (size : Fintype.card I ∣ Fintype.card P)
include cop size

theorem total_count (bij : Function.Bijective (d.key a)) :
    Fintype.card (All a) = p ^ d.exponent a :=
  (Fintype.card_congr (Equiv.ofBijective _ (d.labels_bijective a cop size bij))).symm.trans
    (d.label_size a)

theorem fixed_count (bij : Function.Bijective (d.key a)) :
    Fintype.card (Fixed a) = p ^ (d.exponent a - Fintype.card (d.Red a)) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card I by
    rw [d.key_count a bij]
    exact Nat.pow_pos (NeZero.pos p))
  rw [normalize,d.total_count a cop size bij,d.key_count a bij,← pow_add,
      Nat.add_sub_of_le (d.exponent_bound a)]

end HallShift.Chart
