import CombLists
import Mathlib.Data.Nat.Prime.Basic

/-! A spacing proof of the multiple count underlying Lemma 23 of Oshima, Otsuki and Murakami. -/
namespace CombModel

theorem hits_steps (d n : ℕ) : hits d (steps n) = n / d := by
  induction n with
  | zero => simp [steps, hits]
  | succ n ih =>
    rw [steps, hits, ih, Nat.succ_div, Nat.add_comm]

theorem merge_counts (d n j : ℕ) :
    hits d (slots n j) + hits d (forced n j) + n / d = (n + 3*j) / d := by
  induction j with
  | zero => simp [slots, forced, hits]
  | succ j ih =>
    rw [slots, forced, hits, hits, hits,
      show n + 3 * (j+1) = n + 3*j + 3 by omega,
      Nat.succ_div (a := n + 3*j + 2), Nat.succ_div (a := n + 3*j + 1),
      Nat.succ_div (a := n + 3*j)]
    have pair : (if d ∣ n+3*j+1+1 then 1 else 0 : ℕ) =
        (if d ∣ n+3*j+2 then 1 else 0) := rfl
    have last : (if d ∣ n+3*j+2+1 then 1 else 0 : ℕ) =
        (if d ∣ n+3*j+3 then 1 else 0) := rfl
    omega

theorem forced_spacing {n d i j : ℕ} (hn : ¬ 3 ∣ n ∨ ¬ 3 ∣ d)
    (hi : d ∣ n + 3*i) (hj : d ∣ n + 3*j) (h : i < j) :
    (n + 3*i) / d + 3 ≤ (n + 3*j) / d := by
  let a := (n + 3*i) / d
  let b := (n + 3*j) / d
  have ha : a * d = n + 3*i := Nat.div_mul_cancel hi
  have hb : b * d = n + 3*j := Nat.div_mul_cancel hj
  have hab : a < b := by
    by_contra! he
    have := Nat.mul_le_mul_right d he
    omega
  have hd3 : ¬ 3 ∣ d := by
    intro hg
    have hu := dvd_trans hg hi
    rcases hn with h | h
    · omega
    · exact h hg
  have hm : 3 ∣ (b-a) * d := by
    rw [Nat.sub_mul, ha, hb]
    omega
  have hh := (Nat.prime_three.dvd_mul.mp hm).resolve_right hd3
  change a + 3 ≤ b
  omega

/-- Each additional forced hit advances at least three places in the list of multiples. -/
theorem forced_last {n d : ℕ} (hn : ¬ 3 ∣ n ∨ ¬ 3 ∣ d) (j : ℕ) :
    hits d (forced n j) = 0 ∨
      ∃ i, i ≤ j ∧ d ∣ n + 3*i ∧
        3 * hits d (forced n j) + n / d ≤ (n + 3*i) / d + 2 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [forced, hits, show n+3*j+3 = n+3*(j+1) by omega]
    by_cases h : d ∣ n + 3*(j+1)
    · rw [ite_eq_left h]
      refine Or.inr ⟨j+1, le_rfl, h, ?_⟩
      rcases ih with h0 | ⟨i, hi, hdv, ht⟩
      · have hl := Nat.div_mul_cancel h
        have hu := Nat.div_mul_le_self n d
        have hlt : n / d < (n + 3*(j+1)) / d := by
          by_contra! he
          have := Nat.mul_le_mul_right d he
          omega
        omega
      · have := forced_spacing hn hdv h (by omega)
        omega
    · rw [ite_eq_right h, zero_add]
      exact ih.imp_right fun ⟨i, hi, hg⟩ => ⟨i, Nat.le.step hi, hg⟩

theorem double_floor (n : ℕ) {d : ℕ} (hd : 0 < d) : 2 * (n / d) ≤ (2*n) / d := by
  rw [Nat.le_div_iff_mul_le hd, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n d)

theorem slots_supply {n d : ℕ} (hn : ¬ 3 ∣ n ∨ ¬ 3 ∣ d) (hd : 0 < d) :
    hits d (steps (2*n)) ≤ hits d (slots n n) := by
  rw [hits_steps]
  have h1 := double_floor n hd
  have h2 := double_floor (2*n) hd
  rw [show 2*(2*n) = 4*n by omega] at h2
  have he := merge_counts d n n
  rw [show n+3*n = 4*n by omega] at he
  rcases forced_last (d := d) hn n with h0 | ⟨i, hi, _, ht⟩
  · omega
  · have : (n+3*i)/d ≤ (4*n)/d := Nat.div_le_div_right (by omega)
    omega

end CombModel

#print axioms CombModel.hits_steps
#print axioms CombModel.merge_counts
#print axioms CombModel.forced_spacing
#print axioms CombModel.forced_last
#print axioms CombModel.double_floor
#print axioms CombModel.slots_supply
