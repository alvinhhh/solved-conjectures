import Init

/-! Telescoping the recurrence for the squared, unmarked Brauer series.
The guarded formulas use the recurrence only at nonsingular arguments. -/

set_option autoImplicit false

namespace BrauerTelescope

open Lean.Grind

universe u
variable {K : Type u} [Field K]

def P (z : K) : Nat → K
  | 0 => 1
  | 1 => 1
  | k + 2 => P z (k + 1) - z ^ (2 : Nat) * P z k

theorem pZero (z : K) : P z 0 = 1 := by rw [P]

theorem pOne (z : K) : P z 1 = 1 := by rw [P]

theorem pStep (z : K) (k : Nat) :
    P z (k + 2) = P z (k + 1) - z ^ (2 : Nat) * P z k := by rw [P]

private theorem subMul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul, Ring.sub_eq_add_neg]

private theorem mulSub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg, Ring.sub_eq_add_neg]

private theorem subSub (a b : K) : a - (a - b) = b := by
  rw [Ring.sub_eq_add_neg a (a - b), AddCommGroup.neg_sub, Semiring.add_comm,
    AddCommGroup.sub_add_cancel]

private theorem subPair (a b c : K) : (a - b) - (a - c) = c - b := by
  rw [Ring.sub_eq_add_neg (a - b) (a - c), AddCommGroup.neg_sub, Semiring.add_comm,
    Ring.sub_eq_add_neg a b, ← Semiring.add_assoc, AddCommGroup.sub_add_cancel,
    Ring.sub_eq_add_neg]

private theorem determinantStep (a b c q : K) (hc : c = b - q * a) :
    c ^ (2 : Nat) - b * (c - q * b) = (b ^ (2 : Nat) - a * c) * q := by
  have hcc : c * c = b * c - q * a * c := by
    rw [← subMul, ← hc]
  rw [Semiring.pow_two c, hcc, mulSub, subPair, subMul, Semiring.pow_two b]
  simp only [CommSemiring.mul_comm, CommSemiring.mul_left_comm]

private theorem powerStep (z : K) (k : Nat) :
    z ^ (2 * (k + 1)) = z ^ (2 * k) * z ^ (2 : Nat) := by
  rw [Nat.mul_add, Nat.mul_one, Semiring.pow_add]

theorem cassini (z : K) (k : Nat) :
    P z (k + 1) ^ (2 : Nat) - P z k * P z (k + 2) = z ^ (2 * (k + 1)) := by
  induction k with
  | zero =>
    change P z 1 ^ (2 : Nat) - P z 0 * P z 2 = z ^ (2 : Nat)
    rw [pStep z 0, pOne, pZero, Semiring.one_pow, Semiring.one_mul,
      Semiring.mul_one, subSub]
  | succ k ih =>
    rw [pStep z (k + 1), determinantStep _ _ _ _ (pStep z k), ih, powerStep z (k + 1)]

private theorem squareNe {a : K} (ha : a ≠ 0) : a ^ (2 : Nat) ≠ 0 :=
  fun h => ha (Field.of_pow_eq_zero a 2 h)

private theorem divNe {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h
  apply ha
  rw [← Field.div_mul_cancel (x := a) hb, h, Semiring.zero_mul]

private theorem divSquare (a b : K) :
    (a / b) ^ (2 : Nat) = a ^ (2 : Nat) / b ^ (2 : Nat) := by
  rw [Field.div_eq_mul_inv, CommSemiring.mul_pow, Field.div_eq_mul_inv,
    Semiring.pow_two (b⁻¹), Semiring.pow_two b, Field.inv_mul]

private theorem oneSubDiv (a b : K) (hb : b ≠ 0) : 1 - a / b = (b - a) / b := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, subMul, Field.mul_inv_cancel hb]

private theorem cancelRight (a b : K) (hb : b ≠ 0) : a * b / b = a := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hb, Semiring.mul_one]

private theorem swapFactors (a b c : K) : a * b * c = a * c * b := by
  rw [Semiring.mul_assoc, CommSemiring.mul_comm b c, Semiring.mul_assoc]

theorem reorder (a b c d : K) : a / d * b / c = (a * b / c) / d := by
  rw [Field.div_mul, Field.div_div_left, Field.div_div_left, CommSemiring.mul_comm d c]

private theorem scale (a p b c : K) (hp : p ≠ 0) (hb : b ≠ 0) :
    (a * p / b) / (p * c / b ^ (2 : Nat)) = a * b / c := by
  rw [Field.div_div_right, Semiring.pow_two b, ← Semiring.mul_assoc,
    Field.div_mul_cancel hb, swapFactors a p b, ← Field.div_div_left, cancelRight _ _ hp]

private theorem update (z : K) (k : Nat) (hp : P z k ≠ 0) :
    (z * P z k / P z (k + 1)) ^ (2 : Nat) * (z ^ (2 * k) / P z k ^ (2 : Nat)) =
      z ^ (2 * (k + 1)) / P z (k + 1) ^ (2 : Nat) := by
  rw [divSquare, CommSemiring.mul_pow, Field.div_mul, Field.mul_div, swapFactors,
    cancelRight _ _ (squareNe hp), powerStep, CommSemiring.mul_comm (z ^ (2 : Nat))]

variable {G : Nat → K → K → K}

theorem telescopeStepOfNonzero
    (step : ∀ (n : Nat) (x u : K), 1 - x ^ (2 : Nat) * u ≠ 0 →
      G (n + 1) x u = G n (x / (1 - x ^ (2 : Nat) * u)) (x ^ (2 : Nat) * u) /
        (1 - x ^ (2 : Nat) * u))
    (z : K) (k n : Nat) (h₀ : P z k ≠ 0) (h₁ : P z (k + 1) ≠ 0)
    (h₂ : P z (k + 2) ≠ 0) :
    G (n + 1) (z * P z k / P z (k + 1)) (z ^ (2 * k) / P z k ^ (2 : Nat)) *
        P z k / P z (k + 1) =
    G n (z * P z (k + 1) / P z (k + 2)) (z ^ (2 * (k + 1)) / P z (k + 1) ^ (2 : Nat)) *
        P z (k + 1) / P z (k + 2) := by
  have hd : 1 - z ^ (2 * (k + 1)) / P z (k + 1) ^ (2 : Nat) =
      P z k * P z (k + 2) / P z (k + 1) ^ (2 : Nat) := by
    rw [← cassini z k, oneSubDiv _ _ (squareNe h₁), subSub]
  have hn : 1 - (z * P z k / P z (k + 1)) ^ (2 : Nat) *
      (z ^ (2 * k) / P z k ^ (2 : Nat)) ≠ 0 := by
    rw [update z k h₀, hd]
    exact divNe (fun h => (Field.of_mul_eq_zero h).elim h₀ h₂) (squareNe h₁)
  rw [step n _ _ hn, update z k h₀, hd, scale z _ _ _ h₀ h₁, reorder,
    scale _ _ _ _ h₀ h₁]

theorem telescopeOfNonzero
    (step : ∀ (n : Nat) (x u : K), 1 - x ^ (2 : Nat) * u ≠ 0 →
      G (n + 1) x u = G n (x / (1 - x ^ (2 : Nat) * u)) (x ^ (2 : Nat) * u) /
        (1 - x ^ (2 : Nat) * u))
    (z : K) (k n : Nat) (h : ∀ j ≤ k + 1, P z j ≠ 0) :
    G (k + n) z 1 =
      G n (z * P z k / P z (k + 1)) (z ^ (2 * k) / P z k ^ (2 : Nat)) *
        P z k / P z (k + 1) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_zero, pZero, pOne, Semiring.pow_zero,
      Semiring.one_pow, Field.div_eq_mul_inv, Field.inv_one, Semiring.mul_one]
  | succ k ih =>
    rw [Nat.succ_add]
    exact (ih (n + 1) (fun j hj => h j (Nat.le.step hj))).trans
      (telescopeStepOfNonzero step z k n (h k (Nat.le.step (Nat.le_succ k)))
        (h (k + 1) (Nat.le_succ _)) (h (k + 2) (Nat.le_refl _)))

/-- Evaluate the base expression after the last substitution. -/
theorem telescopeBase (z : K) (i : Nat) (hb : P z (i + 1) ≠ 0) :
    1 / (1 - z * P z i / P z (i + 1)) ^ (2 : Nat) * P z i / P z (i + 1) =
      P z i * P z (i + 1) / (P z (i + 1) - z * P z i) ^ (2 : Nat) := by
  rw [oneSubDiv _ _ hb, divSquare, Field.div_div_right, Semiring.one_mul, reorder,
    Semiring.pow_two (P z (i + 1)), swapFactors, cancelRight _ _ hb,
    CommSemiring.mul_comm (P z (i + 1)) (P z i)]

theorem squaredSeriesOfNonzero
    (base : ∀ x u : K, (1 - x) ^ (2 : Nat) ≠ 0 → G 0 x u = 1 / (1 - x) ^ (2 : Nat))
    (step : ∀ (n : Nat) (x u : K), 1 - x ^ (2 : Nat) * u ≠ 0 →
      G (n + 1) x u = G n (x / (1 - x ^ (2 : Nat) * u)) (x ^ (2 : Nat) * u) /
        (1 - x ^ (2 : Nat) * u))
    (z : K) (i : Nat) (h : ∀ j ≤ i + 1, P z j ≠ 0)
    (hf : P z (i + 1) - z * P z i ≠ 0) :
    G i z 1 = P z i * P z (i + 1) / (P z (i + 1) - z * P z i) ^ (2 : Nat) := by
  have hb := h (i + 1) (Nat.le_refl _)
  have hn : (1 - z * P z i / P z (i + 1)) ^ (2 : Nat) ≠ 0 := by
    rw [oneSubDiv _ _ hb]
    exact squareNe (divNe hf hb)
  have hi := telescopeOfNonzero step z i 0 h
  rw [Nat.add_zero, base _ _ hn, telescopeBase z i hb] at hi
  exact hi

section TotalDivision

variable (step : ∀ (n : Nat) (x u : K),
  G (n + 1) x u = G n (x / (1 - x ^ (2 : Nat) * u)) (x ^ (2 : Nat) * u) /
    (1 - x ^ (2 : Nat) * u))

include step in
theorem telescopeStep (z : K) (k n : Nat) (h₀ : P z k ≠ 0) (h₁ : P z (k + 1) ≠ 0)
    (h₂ : P z (k + 2) ≠ 0) :
    G (n + 1) (z * P z k / P z (k + 1)) (z ^ (2 * k) / P z k ^ (2 : Nat)) *
        P z k / P z (k + 1) =
    G n (z * P z (k + 1) / P z (k + 2)) (z ^ (2 * (k + 1)) / P z (k + 1) ^ (2 : Nat)) *
        P z (k + 1) / P z (k + 2) :=
  telescopeStepOfNonzero (G := G) (fun m x u _ => step m x u) z k n h₀ h₁ h₂

include step in
theorem telescope (z : K) (k n : Nat) (h : ∀ j ≤ k + 1, P z j ≠ 0) :
    G (k + n) z 1 =
      G n (z * P z k / P z (k + 1)) (z ^ (2 * k) / P z k ^ (2 : Nat)) *
        P z k / P z (k + 1) :=
  telescopeOfNonzero (G := G) (fun m x u _ => step m x u) z k n h

end TotalDivision

/-- With total field division the identity also holds at a zero final denominator. -/
theorem squaredSeries
    (base : ∀ x u : K, G 0 x u = 1 / (1 - x) ^ (2 : Nat))
    (step : ∀ (n : Nat) (x u : K),
      G (n + 1) x u = G n (x / (1 - x ^ (2 : Nat) * u)) (x ^ (2 : Nat) * u) /
        (1 - x ^ (2 : Nat) * u))
    (z : K) (i : Nat) (h : ∀ j ≤ i + 1, P z j ≠ 0) :
    G i z 1 = P z i * P z (i + 1) / (P z (i + 1) - z * P z i) ^ (2 : Nat) := by
  have hi := telescope step z i 0 h
  rw [Nat.add_zero, base, telescopeBase z i (h (i + 1) (Nat.le_refl _))] at hi
  exact hi

end BrauerTelescope
