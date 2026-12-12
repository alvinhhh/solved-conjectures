import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Character sums for the nonzero squares of a prime field. -/

namespace PaleyDice
open Finset

noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev χ (x : ZMod p) : ℤ := quadraticChar (ZMod p) x

def squares (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun x => χ x = 1

def moment (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x : ZMod p, χ x * (x.val : ℤ)

theorem chi_zero : χ (0 : ZMod p) = 0 := quadraticChar_zero

theorem chi_mul (x y : ZMod p) : χ (x * y) = χ x * χ y :=
  map_mul (quadraticChar (ZMod p)) x y

theorem chi_neg (hp : p % 4 = 3) (x : ZMod p) : χ (-x) = -χ x := by
  have hn : χ (-1 : ZMod p) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr fun hs =>
      ZMod.exists_sq_eq_neg_one_iff.mp hs hp
  rw [← neg_one_mul x, chi_mul, hn, neg_one_mul]

theorem chi_sum (hp : p % 4 = 3) : ∑ x : ZMod p, χ x = 0 := by
  have h := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => χ x)
  change (∑ x : ZMod p, χ (-x)) = ∑ x : ZMod p, χ x at h
  simp only [chi_neg hp, sum_neg_distrib] at h
  omega

theorem square_ne {r : ZMod p} (hr : r ∈ squares p) : r ≠ 0 := by
  have h := (mem_filter.mp hr).2
  intro he
  rw [he, chi_zero] at h
  omega

/-- Twice a sum along the square orbit is the untwisted sum away from zero
plus a signed character sum. -/
theorem orbit_sum (f : ZMod p → ℤ) {i : ZMod p} (hi : i ≠ 0) :
    2 * (∑ r ∈ squares p, f (r * i)) =
      (∑ x, f x) - f 0 + χ i * (∑ x, χ x * f x) := by
  have hz : (∑ x : ZMod p, if x = 0 then f 0 else 0) = f 0 := by simp
  have hsum : (∑ x, f (x * i)) = ∑ x, f x := Equiv.sum_comp (Equiv.mulRight₀ i hi) f
  have htw : (∑ x, χ (x * i) * f (x * i)) = ∑ x, χ x * f x :=
    Equiv.sum_comp (Equiv.mulRight₀ i hi) fun x => χ x * f x
  unfold squares
  rw [sum_filter, ← hsum, ← htw, ← hz, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r = 0
  · simp [hr]
  rw [ite_eq_right hr, chi_mul]
  rcases quadraticChar_dichotomy hr with h | h <;>
    rcases quadraticChar_dichotomy hi with h' | h' <;>
    simp [χ, h, h'] <;> ring

theorem squares_card (hp : p % 4 = 3) : (squares p).card = p / 2 := by
  have h := orbit_sum (fun _ : ZMod p => (1 : ℤ)) (one_ne_zero : (1 : ZMod p) ≠ 0)
  simp only [mul_one, chi_sum hp, mul_zero, sum_const, nsmul_eq_mul,
    card_univ, ZMod.card] at h
  omega

theorem sum_val (hp : p % 4 = 3) :
    ∑ x : ZMod p, (x.val : ℤ) = (p : ℤ) * (p / 2 : ℕ) := by
  have hneg : (∑ x : ZMod p, ((-x).val : ℤ)) = ∑ x : ZMod p, (x.val : ℤ) :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) fun x => (x.val : ℤ)
  have hs : (∑ x : ZMod p, (x.val : ℤ)) + (∑ x : ZMod p, ((-x).val : ℤ)) =
      (∑ _ : ZMod p, (p : ℤ)) - (∑ x : ZMod p, if x = 0 then (p : ℤ) else 0) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx]
    rw [ZMod.neg_val, ite_eq_right hx, ite_eq_right hx]
    have := x.val_lt
    omega
  rw [hneg] at hs
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq',
    mem_univ, ite_true] at hs
  have hm : (p : ℤ) - 1 = 2 * (p / 2 : ℕ) := by omega
  linarith only [hs, congrArg (fun a : ℤ => (p : ℤ) * a) hm]

theorem two_ne (hs : 3 < p) : (2 : ZMod p) ≠ 0 := by
  have hv := ZMod.val_cast_of_lt (show 2 < p by omega)
  norm_num at hv
  intro h
  rw [h, ZMod.val_zero] at hv
  omega

/-- The first moment vanishes modulo p by dilation by the square 4.
The restriction p > 3 makes multiplication by 3 cancellable. -/
theorem moment_dvd (hs : 3 < p) : (p : ℤ) ∣ moment p := by
  have h2 := two_ne hs
  have h3 : (3 : ZMod p) ≠ 0 := by
    have hv := ZMod.val_cast_of_lt hs
    norm_num at hv
    intro h
    rw [h, ZMod.val_zero] at hv
    omega
  let g : ZMod p → ZMod p := fun x => (χ x : ZMod p) * x
  have h4 : (2 : ZMod p)^2 ≠ 0 := pow_ne_zero _ h2
  have hd : (∑ x, g ((2 : ZMod p)^2 * x)) = ∑ x, g x :=
    Equiv.sum_comp (Equiv.mulLeft₀ _ h4) g
  have hg (x : ZMod p) : g ((2 : ZMod p)^2 * x) = 2^2 * g x := by
    have hχ : χ ((2 : ZMod p)^2) = 1 := quadraticChar_sq_one' h2
    unfold g
    rw [chi_mul, hχ, one_mul]
    ring
  simp only [hg, ← mul_sum] at hd
  have hz : (3 : ZMod p) * (∑ x, g x) = 0 := by
    calc
      _ = (2 : ZMod p)^2 * (∑ x, g x) - (∑ x, g x) := by ring
      _ = 0 := sub_eq_zero.mpr hd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [moment, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact (mul_eq_zero.mp hz).resolve_left h3

theorem moment_factor (hs : 3 < p) (hp : p % 4 = 3) :
    ∃ h : ℤ, h ≠ 0 ∧ moment p = -(p : ℤ) * h := by
  obtain ⟨k, hk⟩ := moment_dvd hs
  refine ⟨-k, ?_, by rw [hk, neg_mul_neg]⟩
  intro he
  have hz : moment p = 0 := by rw [hk, show k = 0 by omega, mul_zero]
  have h := orbit_sum (fun x : ZMod p => (x.val : ℤ)) (one_ne_zero : (1 : ZMod p) ≠ 0)
  rw [sum_val hp, show (∑ x : ZMod p, χ x * (x.val : ℤ)) = 0 from hz,
    ZMod.val_zero, Nat.cast_zero, sub_zero, mul_zero, add_zero] at h
  have hp' : Odd (p : ℤ) := ⟨(p / 2 : ℕ), by omega⟩
  have hm' : Odd ((p / 2 : ℕ) : ℤ) := ⟨(p / 4 : ℕ), by omega⟩
  obtain ⟨a, ha⟩ := hp'.mul hm'
  omega

end
end PaleyDice

#print axioms PaleyDice.chi_zero
#print axioms PaleyDice.chi_mul
#print axioms PaleyDice.chi_neg
#print axioms PaleyDice.chi_sum
#print axioms PaleyDice.square_ne
#print axioms PaleyDice.orbit_sum
#print axioms PaleyDice.squares_card
#print axioms PaleyDice.sum_val
#print axioms PaleyDice.two_ne
#print axioms PaleyDice.moment_dvd
#print axioms PaleyDice.moment_factor
