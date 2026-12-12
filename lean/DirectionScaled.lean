import DirectionModel

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CriticalDirection

def scaled (c x y : ℝ) : ℝ :=
    1 + F y / F x + (Fp x / F x) * (y-x + 2/F y)
    + c * (1 + F x / F y - (Fp y / F y) * (y-x - 2/F x))

theorem scaled_mul {x y : ℝ} (c : ℝ) (hx : 0 < x) (hy : 0 < y) :
    scaled c x y * (F x * F y) = L c x y := by
  have ha := (F_pos hx).ne'
  have hb := (F_pos hy).ne'
  unfold scaled L first
  field_simp [ha, hb]
  ring

#print axioms scaled
#print axioms scaled_mul
end CriticalDirection
