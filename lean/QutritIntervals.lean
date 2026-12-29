import QutritDet
import QutritMix
import QutritRoots

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit
open scoped ComplexOrder

/-- Opposite signs on three disjoint intervals isolate the whole spectrum.
The two conclusions use exactly the same three roots. -/
theorem isolate {u v a b c d e f : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hde : d < e) (hef : e ≤ f)
    (pa : poly u v a ≤ 0) (pb : 0 ≤ poly u v b) (pc : 0 ≤ poly u v c)
    (pd : poly u v d ≤ 0) (pe : poly u v e ≤ 0) (pf : 0 ≤ poly u v f) :
    (mat u v).PosDef ∧
    ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc c d, ∃ z ∈ Set.Icc e f,
      entropy (mat u v) = -x * Real.log x + -y * Real.log y + -z * Real.log z := by
  have hc := poly_continuous u v
  obtain ⟨x, hx, px⟩ := intermediate_value_Icc hab hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (poly u v a) (poly u v b) from ⟨pa, pb⟩)
  obtain ⟨y, hy, py⟩ := intermediate_value_Icc' hcd hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (poly u v d) (poly u v c) from ⟨pd, pc⟩)
  obtain ⟨z, hz, pz⟩ := intermediate_value_Icc hef hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (poly u v e) (poly u v f) from ⟨pe, pf⟩)
  have root (t : ℝ) (ht : poly u v t = 0) : (mat u v).charpoly.eval (t : ℂ) = 0 := by
    rw [eval_mat, ht, Complex.ofReal_zero]
  obtain ⟨pos, h⟩ := three_roots (mat_hermitian u v) (ha.trans_le hx.1)
    ((hx.2.trans_lt hbc).trans_le hy.1) ((hy.2.trans_lt hde).trans_le hz.1)
    (root x px) (root y py) (root z pz)
  exact ⟨pos, x, hx, y, hy, z, hz, h⟩

end Qutrit
