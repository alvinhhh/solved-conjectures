import ParikhBasic

/-! Equality in the area bound for the two middle letter counts. -/
namespace ParikhDistance

theorem rectangle {u A H x y Z W R T M : ℕ}
    (hu : 1 ≤ u) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (h22 : A*H = 2+Z+W)
    (h12 : R+H*x+2*Z = 2*u) (h21 : T+A*y+2*W = 2*u)
    (h11 : 2*u*u+M = x*y)
    (hz : 0 < Z → 2*u+5 ≤ 2*A+(R+H*x))
    (hw : 0 < W → 2*u+5 ≤ 2*H+(T+A*y)) :
    Z = 0 ∧ W = 0 ∧ R = 0 ∧ T = 0 ∧ M = 0 ∧ x = u*A ∧ y = u*H ∧
      ((A=1 ∧ H=2) ∨ (A=2 ∧ H=1)) := by
  have hsum : A + H ≤ A*H + 1 := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hA
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hH
    rw [ha, hb, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  have hZ : Z = 0 ∨ Z+3 ≤ A := by
    by_cases h : 0 < Z
    · have := hz h
      omega
    · omega
  have hW : W = 0 ∨ W+3 ≤ H := by
    by_cases h : 0 < W
    · have := hw h
      omega
    · omega
  have hprod : A*H = 2 := by omega
  have hshape : (A=1 ∧ H=2) ∨ (A=2 ∧ H=1) := by
    by_cases ha : A = 1
    · rw [ha, Nat.one_mul] at hprod
      exact Or.inl ⟨ha, hprod⟩
    · omega
  have hxmax : H*(u*A) = 2*u := by
    rw [show H*(u*A) = A*H*u by ring, hprod]
  have hymax : A*(u*H) = 2*u := by
    rw [show A*(u*H) = A*H*u by ring, hprod]
  have area : u*A*(u*H) = 2*u*u := by
    rw [show u*A*(u*H) = A*H*u*u by ring, hprod]
  have hx : x ≤ u*A := Nat.le_of_mul_le_mul_left (by omega) hH
  have hy : y ≤ u*H := Nat.le_of_mul_le_mul_left (by omega) hA
  have ex : x = u*A := by
    by_contra he
    have h₁ := Nat.mul_le_mul_left x hy
    have h₂ := Nat.mul_lt_mul_of_pos_right (show x < u*A by omega) (Nat.mul_pos hu hH)
    omega
  have ey : y = u*H := by
    by_contra he
    have h₁ := Nat.mul_le_mul_right y hx
    have h₂ := Nat.mul_lt_mul_of_pos_left (show y < u*H by omega) (Nat.mul_pos hu hA)
    omega
  rw [ex, hxmax] at h12
  rw [ey, hymax] at h21
  rw [ex, ey, area] at h11
  exact ⟨by omega, by omega, by omega, by omega, by omega, ex, ey, hshape⟩

end ParikhDistance
