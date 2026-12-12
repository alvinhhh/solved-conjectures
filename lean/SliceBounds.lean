import SliceCounts

namespace TernarySlice

variable {L q s t b N D x y z : ℕ}

/-- The formula has the same value on both scales at an endpoint. -/
theorem count_boundary (hq : 0 < q) (t : ℕ) :
    countTarget (3*q) (3*q) t = countTarget q (3*q) t := by
  have h3 : 0 < 3*q := by omega
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  apply Nat.cast_injective (R := ℝ)
  rw [← target_count h3 le_rfl, ← target_count hq (by omega)]
  push_cast
  unfold target
  rw [boundary ((t:ℝ)/(3*q))]
  unfold w
  rw [show 3*((t:ℝ)/(3*q)) = (t:ℝ)/q by field_simp]
  ring

theorem count_one (t : ℕ) : countTarget 1 1 t = 0 := by
  simp [countTarget, show t%1 = 0 by omega]

/-- Use strict lower and closed upper endpoints in the recursive hypothesis. -/
theorem inner_strict (hq : 0 < q) (he : L = 3*q) (hs : q < s) (t : ℕ) :
    inner L s t = ↑(if L < s then countTarget L s t else countTarget q s t) := by
  rw [inner_count hq he hs.le]
  rcases lt_trichotomy L s with h | h | h
  · rw [ite_eq_left h.le, ite_eq_left h]
  · subst s
    rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), he, count_boundary hq]
  · rw [ite_eq_right (not_le.mpr h), ite_eq_right (not_lt.mpr h.le)]

/-- Every term is bounded by the number of available ordered pairs with a shift. -/
theorem count_le_mul (hs : L ≤ s) (t : ℕ) : countTarget L s t ≤ s*t := by
  unfold countTarget
  dsimp only
  have h₁ := Nat.mul_le_mul (Nat.mod_le t L) (Nat.sub_le L (t%L))
  have h₂ := Nat.mul_le_mul_left (s-L)
    (show min L (min (t%(3*L)) (3*L-t%(3*L))) ≤ t from
      (min_le_right _ _).trans ((min_le_left _ _).trans (Nat.mod_le _ _)))
  apply (Nat.add_le_add h₁ h₂).trans
  rw [Nat.mul_comm t L, ← Nat.add_mul, Nat.add_sub_of_le hs]

/-- Upper bound in count units, with no rounding of the quarter. -/
theorem count_quarter (hL : 0 < L) (hs : L ≤ s) (t : ℕ) :
    4*countTarget L s t ≤ L*L+4*(s-L)*L := by
  have h := mul_le_mul_of_nonneg_left (E_le ((t:ℝ)/L)) (sq_nonneg (L:ℝ))
  have h' := mul_le_mul_of_nonneg_left (u_le ((t:ℝ)/L))
    (mul_nonneg (sub_nonneg.mpr (show (L:ℝ) ≤ s by exact_mod_cast hs))
      (Nat.cast_nonneg (α:=ℝ) L))
  have H : 4*target L s t ≤ (L:ℝ)*L+4*(s-L)*L := by
    unfold target
    linarith only [h,h']
  rw [target_count hL hs, ← Nat.cast_sub hs] at H
  exact_mod_cast H

/-- Natural range, with no assumption about the order of the three counts. -/
def countSpread (x y z : ℕ) := max (max x y) z - min (min x y) z

theorem spread_count (x y z : ℕ) : spread x y z = ↑(countSpread x y z) := by
  have h : min (min x y) z ≤ max (max x y) z :=
    (min_le_right _ z).trans (le_max_right _ z)
  unfold spread countSpread
  rw [Nat.cast_sub h]
  push_cast
  rfl

theorem pairwise_count (x y z : ℕ) :
    min x y + min y z + min z x + countSpread x y z = x+y+z := by
  unfold countSpread
  omega

/-- Label the overlaps by unordered edges, in either cyclic orientation. -/
theorem outside_shift {xy yz zx : ℕ} (hsum : x+y+z=t)
    (hxy : xy ≤ x) (hyx : xy ≤ y) (hyz : yz ≤ y) (hzy : yz ≤ z)
    (hzx : zx ≤ z) (hxz : zx ≤ x) :
    countSpread x y z ≤ t-(xy+yz+zx) := by
  have h := Nat.add_le_add (Nat.add_le_add (le_min hxy hyx) (le_min hyz hzy))
    (le_min hzx hxz)
  have := pairwise_count x y z
  omega

theorem fourier_count (hn : 0 < N) (ht : t ≤ N)
    (h : 3*b*t*(N-t) ≤ 2*N*D) :
    (3:ℝ)/2*b*t*(1-(t:ℝ)/N) ≤ D := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hf : (3:ℝ)*b*t*↑(N-t : ℕ) ≤ 2*N*D := by exact_mod_cast h
  rw [Nat.cast_sub ht] at hf
  field_simp
  linarith only [hf]

end TernarySlice
