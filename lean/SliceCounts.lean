import SliceScale

namespace TernarySlice

/-- Loss target using the two natural remainders, for L ≤ s. -/
def countTarget (L s t : ℕ) : ℕ :=
  let r := t % L
  let a := t % (3*L)
  r*(L-r)+(s-L)*min L (min a (3*L-a))

theorem fract_count {L : ℕ} (hL : 0 < L) (t : ℕ) :
    Int.fract ((t:ℝ)/L) = ((t % L : ℕ):ℝ)/L := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hr : ((t % L : ℕ):ℝ) < L := by exact_mod_cast Nat.mod_lt t hL
  refine Int.fract_eq_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) hl.le,
    (div_lt_iff₀ hl).mpr (by linarith), ↑(t / L : ℕ), ?_⟩
  have h : ((t%L:ℕ):ℝ)+L*((t/L:ℕ):ℝ)=t := by exact_mod_cast Nat.mod_add_div t L
  rw [Int.cast_natCast]
  rw [← sub_div, div_eq_iff hl.ne']
  linarith

theorem u_count {L : ℕ} (hL : 0 < L) (t : ℕ) :
    (L:ℝ)*u ((t:ℝ)/L) = ↑(min L (min (t%(3*L)) (3*L-t%(3*L)))) := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have h3 : 0 < 3*L := by omega
  have hr := (Nat.mod_lt t h3).le
  have he : (t:ℝ)/L = 3*((t:ℝ)/↑(3*L:ℕ)) := by push_cast; field_simp
  have hm (a b : ℝ) : (L:ℝ)*min a b = min (L*a) (L*b) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hl.le)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hl.le)]
  rw [he, u_triple, fract_count h3, hm, hm, mul_one, Nat.cast_min, Nat.cast_min, Nat.cast_sub hr]
  push_cast
  congr 2 <;> field_simp

theorem target_count {L s : ℕ} (hL : 0 < L) (hs : L ≤ s) (t : ℕ) :
    target L s t = (countTarget L s t : ℝ) := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  unfold target E countTarget
  dsimp only
  rw [fract_count hL, u_count hL t, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt t hL).le,
    Nat.cast_mul, Nat.cast_sub hs]
  field_simp

/-- At L = 3q and above the lower threshold, the real slice target is a natural count. -/
theorem inner_count {L q s : ℕ} (hq : 0 < q) (he : L = 3*q) (hs : q ≤ s) (t : ℕ) :
    inner L s t = ↑(if L ≤ s then countTarget L s t else countTarget q s t) := by
  unfold inner
  by_cases h : L ≤ s
  · rw [ite_eq_left h, ite_eq_left (by exact_mod_cast h : (L:ℝ) ≤ s)]
    exact target_count (by omega) h t
  · rw [ite_eq_right h, ite_eq_right (by exact_mod_cast h : ¬ (L:ℝ) ≤ s)]
    rw [show (L:ℝ)/3=q by rw [he]; push_cast; ring]
    exact target_count hq hs t

end TernarySlice

#print axioms TernarySlice.target_count
#print axioms TernarySlice.inner_count
