import RecordBlend

/-! Restore the factorial in the labeled counting series. -/
noncomputable section
open Finset
namespace ForestPeak

theorem factor_et {n k : ℕ} (hkn : k ≤ n) :
    et n n * factor (n : ℝ)⁻¹ k = et n (n-k) := by
  induction k with
  | zero => simp [factor]
  | succ k ih =>
    have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd : k ≤ n := by omega
    have he := et_next (n : ℝ) (n-(k+1))
    rw [show n-(k+1)+1 = n-k by omega, Nat.cast_sub hkn, Nat.cast_succ] at he
    have hf : factor (n : ℝ)⁻¹ (k+1) = factor (n : ℝ)⁻¹ k * (1-k*(n : ℝ)⁻¹) :=
      prod_range_succ _ _
    rw [hf, ← mul_assoc, ih hd]
    apply mul_left_cancel₀ hn.ne'
    linarith only [he, congrArg (fun r : ℝ => r * (k : ℝ)*et n (n-k)) (mul_inv_cancel₀ hn.ne')]

theorem weight_et {n k : ℕ} (hkn : k ≤ n) :
    weight n k = (n.factorial : ℝ) * et n (n-k) / (n : ℝ)^2 := by
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [← factor_et hkn, ← mul_assoc, et, mul_div_cancel₀ _ hf, weight]
  ring

def labeled (n k : ℕ) : ℝ := (n.factorial : ℝ) * normalized k n

theorem normalized_diag (k : ℕ) : normalized (k+1) (k+1) = 1 := by
  have e := recovered (k+1) 0
  rw [Nat.add_zero, blend_diag, Nat.cast_succ] at e
  exact (mul_left_cancel₀ (by positivity : (k : ℝ)+1 ≠ 0)) (e.trans (mul_one _).symm)

theorem normalized_inside (k m : ℕ) :
    normalized (k+1) (k+1+(m+1)) =
      et (k+1+(m+1) : ℕ) (m+1) *
        midVal (k+1) (power ((k+1+(m+1) : ℕ) : ℝ)⁻¹ m) /
        ((k+1+(m+1) : ℕ) : ℝ)^2 := by
  have hn : 0 < ((k+1+(m+1) : ℕ) : ℝ) := by positivity
  have he : ((k+1+(m+1) : ℕ) : ℝ) = (k : ℝ)+1+((m : ℝ)+1) := by simp only [Nat.cast_add, Nat.cast_one]
  have h := recovered (k+1) (m+1)
  rw [blend_interior hn m k he, eq_div_iff hn.ne'] at h
  rw [eq_div_iff (pow_ne_zero 2 hn.ne')]
  linarith only [h]

theorem labeled_row {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    labeled n k = forestRow n k := by
  unfold labeled forestRow
  rw [weight_et hkn]
  rcases hkn.eq_or_lt with he | hlt
  · subst n
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.sub_self, et_zero, normalized_diag, extracted, ite_eq_left rfl]
    field_simp
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = r+1+(m+1) := ⟨n-(r+1)-1, by omega⟩
  subst n
  rw [normalized_inside, extracted, ite_eq_right (by omega : r+1 ≠ r+1+(m+1)),
      Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  ring

end ForestPeak
