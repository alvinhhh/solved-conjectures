import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! Algebra of the dissection in a field of characteristic three. -/

namespace PsiTower

variable {K : Type*} [Field K]

def X (e f : K) : K := f ^ 2 / e

def A (e f : K) : K := e ^ 4 / X e f

def Z (e : K) : K := e ^ 8

def Dissection (e f : K) : Prop := X e f = A e f ^ 3 + X e f ^ 9

/-- A candidate for the cube root of X⁴, defined without extracting roots. -/
def U (e f : K) : K := e ^ 4 + X e f ^ 4

theorem X_ne_zero {e f : K} (he : e ≠ 0) (hf : f ≠ 0) : X e f ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 hf) he

theorem X_mul {e f : K} (he : e ≠ 0) : X e f * e = f ^ 2 :=
  div_mul_cancel₀ _ he

theorem Z_next {e f : K} (he : e ≠ 0) : Z f = e ^ 4 * X e f ^ 4 := by
  calc
    Z f = (f ^ 2) ^ 4 := by unfold Z; ring
    _ = (X e f * e) ^ 4 := by rw [X_mul he]
    _ = _ := by ring

variable [CharP K 3]

theorem three_zero : (3 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 3)

theorem cube_add (a b : K) : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  calc
    _ = a ^ 3 + b ^ 3 + 3 * (a * b * (a + b)) := by ring
    _ = _ := by rw [three_zero, zero_mul, add_zero]

theorem cube_sub (a b : K) : (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
  rw [sub_eq_add_neg, cube_add]
  ring

theorem cube_injective {a b : K} (h : a ^ 3 = b ^ 3) : a = b := by
  have hz : (a - b) ^ 3 = 0 := by rw [cube_sub, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)

theorem root_X {e f : K} (hd : Dissection e f) :
    (A e f + X e f ^ 3) ^ 3 = X e f := by
  rw [cube_add, ← pow_mul]
  exact Eq.symm hd

theorem cube_U {e f : K} (he : e ≠ 0) (hf : f ≠ 0) (hd : Dissection e f) :
    U e f ^ 3 = X e f ^ 4 := by
  have ha : A e f * X e f = e ^ 4 := div_mul_cancel₀ _ (X_ne_zero he hf)
  calc
    U e f ^ 3 = ((A e f + X e f ^ 3) * X e f) ^ 3 := by
      rw [add_mul, ha]
      unfold U
      ring
    _ = X e f ^ 4 := by rw [mul_pow, root_X hd]; ring

/-- The second identity of (4) holds for any choice of a cube root. -/
theorem fourth_of_root {e f u : K} (he : e ≠ 0) (hf : f ≠ 0)
    (hd : Dissection e f) (hu : u ^ 3 = X e f ^ 4) :
    e ^ 4 = u * (1 - u ^ 2) := by
  have h : u = U e f := cube_injective (hu.trans (cube_U he hf hd).symm)
  calc
    e ^ 4 = u - u ^ 3 := by rw [hu, h]; unfold U; ring
    _ = _ := by ring

theorem Z_of_root {e f u : K} (he : e ≠ 0) (hf : f ≠ 0)
    (hd : Dissection e f) (hu : u ^ 3 = X e f ^ 4) :
    Z e = u ^ 2 * (1 - u ^ 2) ^ 2 := by
  calc
    Z e = (e ^ 4) ^ 2 := by unfold Z; ring
    _ = _ := by rw [fourth_of_root he hf hd hu, mul_pow]

theorem Z_next_of_root {e f u : K} (he : e ≠ 0) (hf : f ≠ 0)
    (hd : Dissection e f) (hu : u ^ 3 = X e f ^ 4) :
    Z f = u ^ 4 * (1 - u ^ 2) := by
  rw [Z_next he, fourth_of_root he hf hd hu, ← hu]
  ring

theorem factorization (v w : K) :
    w ^ 2 * (1 - w ^ 2) ^ 2 - v ^ 2 * (1 - v) =
      (v + w ^ 2 - 1) * (v + w ^ 2 - w) * (v + w ^ 2 + w) := by
  calc
    _ = (v + w ^ 2 - 1) * (v + w ^ 2 - w) * (v + w ^ 2 + w) -
        3 * (v * w ^ 2 * (v + w ^ 2 - 1)) := by ring
    _ = _ := by rw [three_zero, zero_mul, sub_zero]

theorem quadratic_of_factors {v w : K}
    (hz : w ^ 2 * (1 - w ^ 2) ^ 2 = v ^ 2 * (1 - v))
    (hl : v + w ^ 2 - 1 ≠ 0) (hr : v + w ^ 2 + w ≠ 0) :
    v = w * (1 - w) := by
  have h := sub_eq_zero.mpr hz
  rw [factorization] at h
  have hm := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hr)).resolve_left hl
  calc
    v = v + w ^ 2 - w + w * (1 - w) := by ring
    _ = _ := by rw [hm, zero_add]

/-- All of (4) from adjacent instances of (1) and two branch exclusions. -/
theorem tower_step {e f g u w : K} (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hd : Dissection e f) (hd' : Dissection f g)
    (hu : u ^ 3 = X e f ^ 4) (hw : w ^ 3 = X f g ^ 4)
    (hl : u ^ 2 + w ^ 2 - 1 ≠ 0) (hr : u ^ 2 + w ^ 2 + w ≠ 0) :
    u ^ 2 = w * (1 - w) ∧ e ^ 4 = u * (1 - u ^ 2) ∧
    Z f = u ^ 4 * (1 - u ^ 2) := by
  have hz := Z_next_of_root he hf hd hu
  refine ⟨quadratic_of_factors ?_ hl hr, fourth_of_root he hf hd hu, hz⟩
  rw [← Z_of_root hf hg hd' hw, hz]
  ring

theorem tower {e f g : K} (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hd : Dissection e f) (hd' : Dissection f g)
    (hl : U e f ^ 2 + U f g ^ 2 - 1 ≠ 0) (hr : U e f ^ 2 + U f g ^ 2 + U f g ≠ 0) :
    U e f ^ 2 = U f g * (1 - U f g) ∧ e ^ 4 = U e f * (1 - U e f ^ 2) ∧
    Z f = U e f ^ 4 * (1 - U e f ^ 2) :=
  tower_step he hf hg hd hd' (cube_U he hf hd) (cube_U hf hg hd') hl hr

omit [CharP K 3] in
/-- The local factor used in (3), before cubing. -/
theorem linear_root {e f : K} (he : e ≠ 0) (hf : f ≠ 0) :
    X e f ^ 3 * (1 + Z e / Z f) = A e f + X e f ^ 3 := by
  have hx := X_ne_zero he hf
  have hz : Z f ≠ 0 := pow_ne_zero 8 hf
  have ha : A e f * X e f = e ^ 4 := div_mul_cancel₀ _ hx
  rw [mul_add, mul_one, add_comm, ← mul_div_assoc]
  congr 1
  apply (div_eq_iff hz).2
  calc
    X e f ^ 3 * Z e = e ^ 4 * (e ^ 4 * X e f ^ 3) := by unfold Z; ring
    _ = (A e f * X e f) * (e ^ 4 * X e f ^ 3) := by rw [ha]
    _ = A e f * Z f := by rw [Z_next he]; ring

theorem local_cube {e f : K} (he : e ≠ 0) (hf : f ≠ 0) (hd : Dissection e f) :
    X e f ^ 9 * (1 + Z e / Z f) ^ 3 = X e f := by
  calc
    _ = (X e f ^ 3 * (1 + Z e / Z f)) ^ 3 := by ring
    _ = _ := by rw [linear_root he hf, root_X hd]

omit [CharP K 3] in
/-- The substitution at each reduction step works for every remainder. -/
theorem reduce_power {u w : K} (hq : u ^ 2 = w * (1 - w)) (d r : ℕ) :
    u ^ (2 * d + r) = u ^ r * w ^ d * (1 - w) ^ d := by
  rw [pow_add, pow_mul, hq, mul_pow]
  ring

theorem denominator_scale {x₀ x₁ x₅ u₀ u₁ u₅ : K}
    (h₀ : u₀ ^ 3 = x₀ ^ 4) (h₁ : u₁ ^ 3 = x₁ ^ 4) (h₅ : u₅ ^ 3 = x₅ ^ 4)
    (hq : u₀ ^ 2 = u₁ * (1 - u₁)) :
    u₅ ^ 9 * (1 - u₁ ^ 3) * (x₁ * x₀ ^ 3) ^ 4 = (x₀ ^ 5 * x₅ ^ 3) ^ 4 := by
  have h8 : x₀ ^ 8 = x₁ ^ 4 * (1 - u₁ ^ 3) := by
    calc
      x₀ ^ 8 = (x₀ ^ 4) ^ 2 := by ring
      _ = (u₀ ^ 2) ^ 3 := by rw [← h₀]; ring
      _ = _ := by rw [hq, mul_pow, cube_sub, one_pow, h₁]
  calc
    _ = (u₅ ^ 3) ^ 3 * (x₁ ^ 4 * (1 - u₁ ^ 3)) * x₀ ^ 12 := by ring
    _ = _ := by rw [← h8, h₅]; ring

omit [CharP K 3] in
theorem fourth_injective_at {F T : K} (h : F ^ 4 = T ^ 4)
    (hlead : (F + T) * (F ^ 2 + T ^ 2) ≠ 0) : F = T := by
  have hz : (F - T) * ((F + T) * (F ^ 2 + T ^ 2)) = 0 := by
    calc
      _ = F ^ 4 - T ^ 4 := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hlead)

omit [CharP K 3] in
theorem cleared_fourth {P H V D F T : K} (hH : H ≠ 0)
    (hnorm : P * V = H * F) (hcert : D * P ^ 4 = H ^ 4)
    (hscale : D * T ^ 4 = V ^ 4) : F ^ 4 = T ^ 4 := by
  have hH4 := pow_ne_zero 4 hH
  have hD : D ≠ 0 := fun h => hH4 (by rw [← hcert, h, zero_mul])
  apply mul_left_cancel₀ (mul_ne_zero hD hH4)
  calc
    _ = D * (H * F) ^ 4 := by ring
    _ = D * (P * V) ^ 4 := by rw [hnorm]
    _ = (D * P ^ 4) * V ^ 4 := by ring
    _ = _ := by rw [hcert, ← hscale]; ring

/-- Equation (5) for P = HF/V determines the selected fourth root. -/
theorem denominator_target {x₀ x₁ x₅ u₀ u₁ u₅ P H F : K}
    (h₀ : u₀ ^ 3 = x₀ ^ 4) (h₁ : u₁ ^ 3 = x₁ ^ 4) (h₅ : u₅ ^ 3 = x₅ ^ 4)
    (hq : u₀ ^ 2 = u₁ * (1 - u₁)) (hH : H ≠ 0)
    (hV : x₀ ^ 5 * x₅ ^ 3 ≠ 0) (hnorm : P = H * F / (x₀ ^ 5 * x₅ ^ 3))
    (hcert : u₅ ^ 9 * (1 - u₁ ^ 3) * P ^ 4 = H ^ 4)
    (hlead : (F + x₁ * x₀ ^ 3) * (F ^ 2 + (x₁ * x₀ ^ 3) ^ 2) ≠ 0) :
    F = x₁ * x₀ ^ 3 :=
  fourth_injective_at (cleared_fourth hH ((eq_div_iff hV).mp hnorm) hcert
    (denominator_scale h₀ h₁ h₅ hq)) hlead

end PsiTower
