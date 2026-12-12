import CubicParam
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace BinomialRows.Cubic

theorem hit_residue {B : ℕ} {a : Param} (ha : Valid B a) (L c r : ℤ)
    (hr : 0 ≤ r) (hr' : r < (a.h : ℤ)) :
    ∃ z : ℤ, L ≤ z ∧ z < L + (a.h : ℤ) ∧ ((a.u : ℤ) * z + c) % (a.h : ℤ) = r := by
  have hh : 0 < (a.h : ℤ) := lt_of_le_of_lt hr hr'
  have hbez := (Nat.gcd_eq_gcd_ab a.u a.h).symm
  rw [ha.2.2.2.1.gcd_eq_one, Nat.cast_one] at hbez
  let t := r - c - (a.u : ℤ) * L
  let w := t * Nat.gcdA a.u a.h
  refine ⟨L + w % (a.h : ℤ), ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Int.emod_nonneg w hh.ne')
  · exact add_lt_add_right (Int.emod_lt_of_pos w hh) L
  · have he : (a.u : ℤ) * (L + w % (a.h : ℤ)) + c =
        r + (a.h : ℤ) * (-(t * Nat.gcdB a.u a.h + (a.u : ℤ) * (w / (a.h : ℤ)))) := by
      rw [Int.emod_def]
      dsimp [w, t]
      linear_combination (r - c - (a.u : ℤ) * L) * hbez
    rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr hr']

private lemma residue_step {B : ℕ} {a : Param} (ha : Valid B a) (L e r : ℤ)
    (hr : 0 ≤ r) (hr' : r < (a.h : ℤ)) :
    ∃ z : ℤ, L ≤ z ∧ z < L + (a.h : ℤ) ∧
      level a (z + e) - level a z = 3 * e + ((a.u : ℤ) * e + r) / (a.h : ℤ) := by
  have hh : 0 < (a.h : ℤ) := lt_of_le_of_lt hr hr'
  obtain ⟨z, hz, hz', hres⟩ := hit_residue ha L (2 * (a.v : ℤ)) r hr hr'
  refine ⟨z, hz, hz', ?_⟩
  have he : (a.u : ℤ) * (z + e) + 2 * (a.v : ℤ) =
      ((a.u : ℤ) * e + r) + (a.h : ℤ) * (((a.u : ℤ) * z + 2 * (a.v : ℤ)) / (a.h : ℤ)) := by
    rw [← hres, add_assoc ((a.u : ℤ) * e), Int.emod_add_mul_ediv]
    ring
  unfold level
  rw [he, Int.add_mul_ediv_left _ _ hh.ne']
  ring

theorem min_step {B : ℕ} {a : Param} (ha : Valid B a) (L e : ℤ) :
    ∃ z : ℤ, L ≤ z ∧ z < L + (a.h : ℤ) ∧
      level a (z + e) - level a z = 3 * e + ((a.u : ℤ) * e) / (a.h : ℤ) := by
  have hh : 0 < (a.h : ℤ) := by exact_mod_cast ha.1.trans ha.2.1
  simpa only [add_zero] using residue_step ha L e 0 le_rfl hh

theorem max_step {B : ℕ} {a : Param} (ha : Valid B a) (L e : ℤ) :
    ∃ z : ℤ, L ≤ z ∧ z < L + (a.h : ℤ) ∧
      level a (z + e) - level a z = 3 * e + ((a.u : ℤ) * e + (a.h : ℤ) - 1) / (a.h : ℤ) := by
  have hh : 0 < (a.h : ℤ) := by exact_mod_cast ha.1.trans ha.2.1
  simpa only [add_sub_assoc] using
    residue_step ha L e ((a.h : ℤ) - 1) (by omega) (by omega)

end BinomialRows.Cubic
