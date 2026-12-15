import ToeplitzProject
import Mathlib.Algebra.GroupWithZero.Divisibility

open Polynomial Finset
noncomputable section
namespace ToeplitzBits

def Q (j : ℕ) := 4 ^ j

theorem qpos (j : ℕ) : 0 < Q j := by unfold Q; positivity

def kernel : ℕ → ℝ[X]
  | 0 => 1
  | j + 1 => kernel j * jump (Q j)

theorem qnext (j : ℕ) : Q (j+1) = 4 * Q j := by
  rw [Q, pow_succ, mul_comm, Q]

theorem kernel_zero (j : ℕ) : (kernel j).coeff 0 = 1 := by
  induction j with
  | zero => simp [kernel]
  | succ j ih =>
    have hj := qpos j
    simp [kernel, jump, mul_add, ih, show Q j ≠ 0 by omega]

theorem kernel_ne (j : ℕ) : kernel j ≠ 0 := by
  intro e
  have f := kernel_zero j
  simp [e] at f

theorem kernel_bits (j n : ℕ) :
    (kernel j).coeff n = 0 ∨ (n < Q j ∧ (kernel j).coeff n = 1) := by
  induction j generalizing n with
  | zero => simp [kernel, coeff_one, Q]; omega
  | succ j ih =>
    rw [kernel, jump, mul_add, mul_add, mul_one, coeff_add, coeff_add,
      coeff_mul_X_pow', coeff_mul_X_pow', qnext]
    have h₀ := ih n
    have h₁ := ih (n - Q j * 2)
    have h₂ := ih (n - Q j * 3)
    by_cases e₀ : n < Q j
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
      exact h₀.imp_right fun e => ⟨by omega,e.2⟩
    have hz : (kernel j).coeff n = 0 := h₀.resolve_right fun e => e₀ e.1
    rw [hz, zero_add]
    by_cases e₁ : Q j * 3 ≤ n
    · have hz' : (kernel j).coeff (n - Q j * 2) = 0 := h₁.resolve_right (by omega)
      rw [hz', ite_eq_left (show Q j * 2 ≤ n by omega), zero_add, ite_eq_left e₁]
      exact h₂.imp_right fun e => ⟨by omega,e.2⟩
    rw [ite_eq_right e₁, add_zero]
    split
    · exact h₁.imp_right fun e => ⟨by omega,e.2⟩
    · exact Or.inl rfl

theorem kernel_dvd {i j : ℕ} (h : i ≤ j) : kernel i ∣ kernel j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => rw [kernel]; exact dvd_mul_of_dvd_left ih _

/-- Other layers can be arbitrary polynomials. Thus a vanishing output
forces the first undecided packet to be a multiple of its next factor. -/
theorem split_layer {J : ℕ} (f : Fin J → ℝ[X])
    (e : ∑ i, kernel i.val * f i = 0) (i : Fin J)
    (before : ∀ k, k < i → f k = 0) : jump (Q i.val) ∣ f i := by
  have h : kernel (i.val + 1) ∣ ∑ k ∈ univ.erase i, kernel k.val * f k := by
    refine Finset.dvd_sum fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with hlt | hgt
    · rw [before k hlt, mul_zero]; exact dvd_zero _
    · exact dvd_mul_of_dvd_left (kernel_dvd hgt) _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e
  rw [kernel] at h
  apply (mul_dvd_mul_iff_left (kernel_ne i.val)).mp
  rw [eq_neg_of_add_eq_zero_left e]
  exact dvd_neg.mpr h

def span (h j : ℕ) := h / (2 * Q j)
abbrev Bank (h J : ℕ) := (i : Fin J) → Fin (Q i.val) → Fin (span h i.val) → Bool

def signal {h J : ℕ} (x : Bank h J) : ℝ[X] :=
  ∑ i : Fin J, kernel i.val * packet (x i)

theorem decode {h J : ℕ} : Function.Injective (@signal h J) := by
  intro x y e
  have s : ∑ i : Fin J, kernel i.val * (packet (x i) - packet (y i)) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr e
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    exact packet_unique (qpos i.val) (split_layer (fun k => packet (x k) - packet (y k))
      s i (fun k hk => sub_eq_zero.mpr (congrArg packet (ih k hk))))

end ToeplitzBits

#print axioms ToeplitzBits.Q
#print axioms ToeplitzBits.qpos
#print axioms ToeplitzBits.kernel
#print axioms ToeplitzBits.qnext
#print axioms ToeplitzBits.kernel_zero
#print axioms ToeplitzBits.kernel_ne
#print axioms ToeplitzBits.kernel_bits
#print axioms ToeplitzBits.kernel_dvd
#print axioms ToeplitzBits.split_layer
#print axioms ToeplitzBits.span
#print axioms ToeplitzBits.Bank
#print axioms ToeplitzBits.signal
#print axioms ToeplitzBits.decode
