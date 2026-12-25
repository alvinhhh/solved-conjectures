import DescentBase
import Mathlib.Data.Fintype.Fin

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace XRayDescent

private theorem compare_sites {z : Fin 21 → ℝ} (h : Compatible 21 fine z)
    (a b c d : Fin 21)
    (hab : fine a.val + fine b.val = fineLevels (a.val+b.val))
    (hcd : fine c.val + fine d.val = fineLevels (c.val+d.val))
    (he : a.val + b.val = c.val + d.val) : z a + z b = z c + z d :=
  h a b c d ((table_iff fine_min a b).mpr hab) ((table_iff fine_min c d).mpr hcd) he

/-- After removing a linear combination of 1, the index, and the potential,
these three zero entries force all the others. -/
private theorem vanish {z : Fin 21 → ℝ} (h : Compatible 21 fine z)
    (h0 : z 0 = 0) (h2 : z 2 = 0) (h3 : z 3 = 0) : ∀ i, z i = 0 := by
  have e5 := compare_sites h 2 3 0 5 (by decide) (by decide) (by decide)
  have e6 := compare_sites h 3 3 0 6 (by decide) (by decide) (by decide)
  have e4 := compare_sites h 2 4 0 6 (by decide) (by decide) (by decide)
  have e1 := compare_sites h 1 4 0 5 (by decide) (by decide) (by decide)
  have e9 := compare_sites h 3 6 0 9 (by decide) (by decide) (by decide)
  have e10 := compare_sites h 4 6 0 10 (by decide) (by decide) (by decide)
  have e17 := compare_sites h 4 13 0 17 (by decide) (by decide) (by decide)
  have e14 := compare_sites h 3 14 0 17 (by decide) (by decide) (by decide)
  have e18 := compare_sites h 4 14 0 18 (by decide) (by decide) (by decide)
  have e20 := compare_sites h 13 13 6 20 (by decide) (by decide) (by decide)
  have e16 := compare_sites h 4 16 0 20 (by decide) (by decide) (by decide)
  have e19 := compare_sites h 3 16 0 19 (by decide) (by decide) (by decide)
  have e15 := compare_sites h 4 15 0 19 (by decide) (by decide) (by decide)
  have e7 := compare_sites h 7 18 5 20 (by decide) (by decide) (by decide)
  have e11 := compare_sites h 4 7 0 11 (by decide) (by decide) (by decide)
  have e8 := compare_sites h 3 8 0 11 (by decide) (by decide) (by decide)
  have e12 := compare_sites h 4 8 0 12 (by decide) (by decide) (by decide)
  have e13 := compare_sites h 16 16 14 18 (by decide) (by decide) (by decide)
  have h13 : z 13 = 0 := by linarith only [h0,h2,h3,e6,e4,e17,e14,e18,e20,e16,e13]
  have h5 : z 5 = 0 := by linarith only [e5, h2, h3, h0]
  have h6 : z 6 = 0 := by linarith only [e6, h3, h0]
  have h4 : z 4 = 0 := by linarith only [e4, h2, h0, h6]
  have h1 : z 1 = 0 := by linarith only [e1, h4, h0, h5]
  have h9 : z 9 = 0 := by linarith only [e9, h3, h6, h0]
  have h10 : z 10 = 0 := by linarith only [e10, h4, h6, h0]
  have h17 : z 17 = 0 := by linarith only [e17, h4, h13, h0]
  have h14 : z 14 = 0 := by linarith only [e14, h3, h0, h17]
  have h18 : z 18 = 0 := by linarith only [e18, h4, h14, h0]
  have h20 : z 20 = 0 := by linarith only [e20, h13, h6]
  have h16 : z 16 = 0 := by linarith only [e16, h4, h0, h20]
  have h19 : z 19 = 0 := by linarith only [e19, h3, h16, h0]
  have h15 : z 15 = 0 := by linarith only [e15, h4, h0, h19]
  have h7 : z 7 = 0 := by linarith only [e7, h18, h5, h20]
  have h11 : z 11 = 0 := by linarith only [e11, h4, h7, h0]
  have h8 : z 8 = 0 := by linarith only [e8, h3, h0, h11]
  have h12 : z 12 = 0 := by linarith only [e12, h4, h8, h0]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20

theorem fine_ray : Ray 21 fine := by
  constructor
  · rintro ⟨a,b,h⟩
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    norm_num [fine, spread, coarse] at h₀ h₁ h₂
    linarith
  intro z
  refine ⟨fun hz => ?_, linear_compatible⟩
  let a := z 0
  let b := z 3 - z 2
  let c := (z 2 - a - 2*b)/2
  let f (i : Fin 21) := a + b * i.val + c * fine i.val
  have hf : Compatible 21 fine f := linear_compatible ⟨a,b,c,fun _ => rfl⟩
  let y (i : Fin 21) := z i - f i
  have hy : Compatible 21 fine y := by
    intro i j k l hij hkl he
    unfold y
    linear_combination hz i j k l hij hkl he - hf i j k l hij hkl he
  have h0 : y 0 = 0 := by norm_num [y, f, a, fine, spread, coarse]
  have h2 : y 2 = 0 := by
    norm_num [y, f, c, fine, spread, coarse]
    ring
  have h3 : y 3 = 0 := by
    change z 3 - (a + b * ((3 : ℕ) : ℝ) + c * ((2 : ℕ) : ℝ)) = 0
    norm_num [c, b]
    ring
  exact ⟨a,b,c,fun i => sub_eq_zero.mp (vanish hy h0 h2 h3 i)⟩


end XRayDescent

#print axioms XRayDescent.fine_ray
