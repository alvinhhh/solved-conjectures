import Mathlib.Data.Nat.GCD.Basic

namespace RationalPower

open List

def fibWord (m : ℕ) : ℕ → List Bool
  | 0 => [false]
  | 1 => List.replicate (m-1) false ++ [true]
  | k+2 => fibWord m (k+1) ++ fibWord m k

def p (m k : ℕ) := (fibWord m k).length

theorem p_zero (m : ℕ) : p m 0 = 1 := by
  simp [p, fibWord]

theorem p_one {m : ℕ} (hm : 2 ≤ m) : p m 1 = m := by
  simp [p, fibWord]
  omega

theorem p_step (m k : ℕ) : p m (k+2) = p m (k+1) + p m k := by
  simp [p, fibWord]

private theorem positive {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : 0 < p m k := by
  induction k with
  | zero => rw [p_zero]; omega
  | succ k ih =>
    cases k with
    | zero => rw [p_one hm]; omega
    | succ k => rw [p_step]; omega

theorem increasing {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : p m k < p m (k+1) := by
  cases k with
  | zero => rw [p_zero, p_one hm]; omega
  | succ k =>
    rw [p_step]
    exact Nat.lt_add_of_pos_right (positive hm k)

private def b (m k : ℕ) := (fibWord m k).count true

private theorem b_step (m k : ℕ) : b m (k+2) = b m (k+1) + b m k := by
  simp [b, fibWord]

private theorem determinant {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    p m k * b m (k+1) + 1 = p m (k+1) * b m k ∨
    p m (k+1) * b m k + 1 = p m k * b m (k+1) := by
  induction k with
  | zero =>
    right
    rw [p_zero, p_one hm]
    simp [b, fibWord, List.count_replicate]
  | succ k ih =>
    rw [p_step, b_step, Nat.mul_add, Nat.add_mul]
    omega

theorem primitive_count {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    Nat.Coprime (p m k) ((fibWord m k).count true) := by
  change Nat.gcd (p m k) (b m k) = 1
  have h₁ := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left (p m k) (b m k)) (b m (k+1))
  have h₂ := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right (p m k) (b m k)) (p m (k+1))
  apply Nat.dvd_one.mp
  rcases determinant hm k with h | h
  · rw [Nat.dvd_add_iff_right h₁, h]
    exact h₂
  · rw [Nat.dvd_add_iff_right h₂, h]
    exact h₁

private theorem first_pair (r : ℕ) :
    ((List.replicate r false ++ [true]) ++ [false]).take r =
    ([false] ++ (List.replicate r false ++ [true])).take r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, List.nil_append, List.cons_append,
      List.take_succ_cons] at ih ⊢
    rw [ih]

private theorem next_pair (X Y : List Bool) (hlen : 2 ≤ X.length + Y.length)
    (ih : (Y ++ X).take (X.length+Y.length-2) = (X ++ Y).take (X.length+Y.length-2)) :
    ((Y ++ X) ++ Y).take (Y.length+(Y ++ X).length-2) =
    (Y ++ (Y ++ X)).take (Y.length+(Y ++ X).length-2) := by
  have hd : Y.length + (Y ++ X).length - 2 = Y.length + (X.length + Y.length - 2) := by
    rw [List.length_append]
    omega
  rw [hd, List.append_assoc, List.take_length_add_append, List.take_length_add_append, ih]

theorem almost_commute {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    let X := fibWord m k
    let Y := fibWord m (k+1)
    let d := X.length+Y.length-2
    (Y ++ X).take d = (X ++ Y).take d := by
  dsimp only
  induction k with
  | zero =>
    have hd : (fibWord m 0).length + (fibWord m 1).length - 2 = m-1 := by
      change p m 0 + p m 1 - 2 = m-1
      rw [p_zero, p_one hm]
      omega
    rw [hd]
    simp only [fibWord]
    exact first_pair (m-1)
  | succ k ih =>
    simp only [fibWord]
    apply next_pair _ _ _ ih
    change 2 ≤ p m k + p m (k+1)
    have := positive hm k
    have := increasing hm k
    omega

private theorem next_prefix {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    fibWord m k <+: fibWord m (k+1) := by
  cases k with
  | zero =>
    have he : m-1 = m-2+1 := by omega
    simp only [fibWord, he, List.replicate_succ]
    exact ⟨List.replicate (m-2) false ++ [true], rfl⟩
  | succ k =>
    simp only [fibWord]
    exact List.prefix_append _ _

private theorem square_step {X Y : List Bool} (h : X <+: Y) :
    ((Y ++ X) ++ (Y ++ X)) <+: (((Y ++ X) ++ Y) ++ ((Y ++ X) ++ Y)) := by
  obtain ⟨Z, rfl⟩ := h
  exact ⟨Z ++ X ++ (X ++ Z), by simp only [List.append_assoc]⟩

theorem nested_square {m : ℕ} (hm : 2 ≤ m) {j K : ℕ} (hj : 2 ≤ j) (hle : j ≤ K) :
    (fibWord m j ++ fibWord m j) <+: (fibWord m K ++ fibWord m K) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.eq_or_lt_of_le hle with he | ht
    · rw [he]
      exact List.prefix_rfl
    apply (ih (by omega)).trans
    cases K with
    | zero => omega
    | succ K =>
      cases K with
      | zero => omega
      | succ k =>
        simp only [fibWord]
        exact square_step (next_prefix hm k)

end RationalPower
