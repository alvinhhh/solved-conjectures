import AllocCap

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

/-- A finite test using the two original sizes a,b and the new smaller size c. -/
def Test (a b c : ℕ) : Prop :=
  b ≤ c ∨ ((b-a)*(b-c))^(b-a) * (b-c)^a ≤ ((a+b)*(a+b-c))^(b-a) * (c-a)^a

theorem eliminate_log {a b : ℕ} {j k D : ℝ}
    (hab : a < b) (hj : 0 < j) (hk : 0 < k) (hD : 0 < D) :
    ((b:ℝ)-a)*k*Real.exp (a * peak a b j k) ≤ D ↔
    (((b:ℝ)-a)*k)^(b-a) * k^a ≤ D^(b-a) * j^a := by
  have h : (a:ℝ) < b := by exact_mod_cast hab
  have hn : b-a ≠ 0 := (Nat.sub_pos_of_lt hab).ne'
  have hba : 0 < (b:ℝ)-a := sub_pos.mpr h
  have he : (Real.exp ((a:ℝ) * peak a b j k))^(b-a) = k^a / j^a := by
    rw [← Real.exp_nat_mul, Nat.cast_sub hab.le, show ((b:ℝ)-a) * (a * peak a b j k)
          = (a:ℝ)*Real.log (k/j) by unfold peak; field_simp, Real.exp_nat_mul,
      Real.exp_log (div_pos hk hj), div_pow]
  rw [← pow_le_pow_iff_left₀ (by positivity) hD.le hn, mul_pow, he,
    ← mul_div_assoc, div_le_iff₀ (pow_pos hj a)]

theorem cap_test {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c)
    (hne : c < b → a < c) : Cap a b c ↔ Test a b c := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  rcases le_or_gt b c with h | h
  · exact iff_of_true (cap_large ha' hab' (by exact_mod_cast h)) (Or.inl h)
  have h₁ : (a:ℝ) < c := by exact_mod_cast hne h
  have h₂ : (c:ℝ) < b := by exact_mod_cast h
  have h₃ : c ≤ a+b := h.le.trans (Nat.le_add_left b a)
  have h₄ : 0 < (a:ℝ)+b-c := by linarith
  unfold Test
  rw [or_iff_right (not_le.mpr h), cap_peak ha' h₁ h₂,
    eliminate_log (lt_trans (hne h) h) (sub_pos.mpr h₁) (sub_pos.mpr h₂) (by positivity)]
  have hc : (((b-a)*(b-c))^(b-a) * (b-c)^a ≤ ((a+b)*(a+b-c))^(b-a) * (c-a)^a) ↔
      ((((b:ℝ)-a)*(b-c))^(b-a) * (b-c)^a ≤ ((a+b)*(a+b-c))^(b-a) * (c-a)^a : Prop) := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hab, Nat.cast_sub h.le,
      Nat.cast_sub hac, Nat.cast_sub h₃, Nat.cast_add]
  exact hc.symm

#print axioms Test
#print axioms eliminate_log
#print axioms cap_test
end SeriesAllocation
