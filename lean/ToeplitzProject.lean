import ToeplitzDigit
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.LinearCombination

open Polynomial
noncomputable section
namespace ToeplitzBits

def jump (q : ℕ) : ℝ[X] := 1 + X ^ (q * 2) + X ^ (q * 3)

/-- On a monomial of exponent n, keep one residue modulo q and evaluate
the resulting power of the new variable at r. -/
noncomputable def residue (q a : ℕ) (r : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n => (if n % q = a then r ^ (n / q) else 0) •
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)

theorem project_mono (q a n : ℕ) (r x : ℝ) :
    residue q a r (monomial n x) = (if n % q = a then r ^ (n / q) else 0) * x := by
  unfold residue
  rw [lsum_apply, sum_monomial_index]
  · rfl
  · exact map_zero _

theorem project_multiple {q : ℕ} (hq : 0 < q) (a : ℕ) {r : ℝ}
    (hr : 1 + r ^ 2 + r ^ 3 = 0) {p : ℝ[X]} (hp : jump q ∣ p) :
    residue q a r p = 0 := by
  obtain ⟨f,rfl⟩ := hp
  induction f using Polynomial.induction_on' with
  | add p s ih jh => rw [mul_add, map_add, ih, jh, add_zero]
  | monomial n x =>
    simp only [jump, add_mul, one_mul, X_pow_mul_monomial, map_add, project_mono,
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hq, pow_add]
    split
    · linear_combination r ^ (n / q) * x * hr
    · simp

def place (q a b : ℕ) : ℕ := a + q * (2 * b)

noncomputable def packet {q m : ℕ} (u : Fin q → Fin m → Bool) : ℝ[X] :=
  ∑ a : Fin q, ∑ b : Fin m, monomial (place q a.val b.val) (digit (u a b))

theorem project_packet {q m : ℕ} (u : Fin q → Fin m → Bool) (a : Fin q) (r : ℝ) :
    residue q a.val r (packet u) = value (r^2) (u a) := by
  have hq := a.pos
  rw [packet, map_sum, Finset.sum_eq_single a]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [project_mono, place, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt,
      ite_eq_left rfl, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt a.isLt, zero_add,
      pow_mul, mul_comm]
  · intro c _ hc
    rw [map_sum]
    exact Finset.sum_eq_zero fun b _ => by
      rw [project_mono, place, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt,
        ite_eq_right (mt Fin.ext hc), zero_mul]
  · simp

theorem packet_unique {q m : ℕ} (hq : 0 < q) {u v : Fin q → Fin m → Bool}
    (h : jump q ∣ packet u - packet v) : u = v := by
  obtain ⟨r,hr,hB⟩ := cubic
  funext a
  have e := project_multiple hq a.val hr h
  rw [map_sub, project_packet, project_packet, sub_eq_zero] at e
  exact value_inj hB e

end ToeplitzBits

#print axioms ToeplitzBits.jump
#print axioms ToeplitzBits.residue
#print axioms ToeplitzBits.project_mono
#print axioms ToeplitzBits.project_multiple
#print axioms ToeplitzBits.place
#print axioms ToeplitzBits.packet
#print axioms ToeplitzBits.project_packet
#print axioms ToeplitzBits.packet_unique
