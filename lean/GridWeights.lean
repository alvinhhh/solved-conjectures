import GridLayers
import Mathlib.Tactic.Ring

/-! Integer weights for mixtures with rational parameter a/b. -/
namespace GridScale

def amount (a b O B : ℕ) : ℕ := 2*(b-a)*O + a*B

theorem weight_bound {m a b O B T : ℕ} (ha : a ≤ b) (hcut : m*a ≤ 4*b)
    (h1 : m*O ≤ T) (h2 : (m ≤ 3 ∧ m*B ≤ 2*T) ∨ (4 ≤ m ∧ 2*B + (m-4)*O ≤ T)) :
    m * amount a b O B ≤ 2*b*T := by
  by_cases small : m*B ≤ 2*T
  · calc
      _ = 2*(b-a)*(m*O) + a*(m*B) := by unfold amount; ring
      _ ≤ 2*(b-a)*T + a*(2*T) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ small)
      _ = 2*((b-a)+a)*T := by ring
      _ = _ := by rw [Nat.sub_add_cancel ha]
  obtain ⟨h4, hlarge⟩ := h2.resolve_left (fun h => small h.2)
  have ho : 2*O ≤ B := by
    by_contra! h
    have h' := Nat.mul_le_mul_left m (Nat.le_of_lt h)
    rw [Nat.mul_left_comm m 2 O] at h'
    omega
  obtain ⟨z, hz⟩ : ∃ z, B = 2*O+z := ⟨B-2*O, by omega⟩
  have ht : m*O+2*z ≤ T := by
    have hh : (m-4)*O+4*O = m*O := by rw [← Nat.add_mul, Nat.sub_add_cancel h4]
    omega
  calc
    _ = 2*((b-a)+a)*(m*O) + m*a*z := by unfold amount; rw [hz]; ring
    _ = 2*b*(m*O) + m*a*z := by rw [Nat.sub_add_cancel ha]
    _ ≤ 2*b*(m*O) + 4*b*z := Nat.add_le_add_left (Nat.mul_le_mul_right z hcut) _
    _ = 2*b*(m*O+2*z) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht

theorem weight_strict {m a b : ℕ} (ha : a ≤ b) (hcut : 4*b < m*a) :
    2*b*(2*(13*m+1)) < m * amount a b 26 53 := by
  rw [show amount a b 26 53 = 52*((b-a)+a)+a by unfold amount; ring,
      Nat.sub_add_cancel ha, show 2*b*(2*(13*m+1)) = 52*(m*b)+4*b by ring,
      show m*(52*b+a) = 52*(m*b)+m*a by ring]
  exact Nat.add_lt_add_left hcut _

end GridScale

#print axioms GridScale.amount
#print axioms GridScale.weight_bound
#print axioms GridScale.weight_strict
