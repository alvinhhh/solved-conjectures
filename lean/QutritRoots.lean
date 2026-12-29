import Qutrit

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qutrit
open scoped ComplexOrder
open Matrix

theorem entropy_eq_sum_eigenvalues {A : State} (hh : A.IsHermitian) :
    entropy A = ∑ i, -hh.eigenvalues i * Real.log (hh.eigenvalues i) := by
  rw [entropy, hh.roots_charpoly_eq_eigenvalues]
  exact congrArg Multiset.sum (Multiset.map_map _ _ _)

theorem three_roots {A : State} (hh : A.IsHermitian) {x y z : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (ex : A.charpoly.eval (x : ℂ) = 0)
    (ey : A.charpoly.eval (y : ℂ) = 0)
    (ez : A.charpoly.eval (z : ℂ) = 0) :
    A.PosDef ∧ entropy A = -x * Real.log x + -y * Real.log y + -z * Real.log z := by
  have roots : A.charpoly.roots = (x : ℂ) ::ₘ (y : ℂ) ::ₘ {(z : ℂ)} := by
    symm
    apply Multiset.eq_of_le_of_card_le
    · have hd : ((x : ℂ) ::ₘ (y : ℂ) ::ₘ {(z : ℂ)}).Nodup := by
        simp [hxy.ne, hyz.ne, (hxy.trans hyz).ne]
      rw [Multiset.le_iff_subset hd, Multiset.cons_subset, Multiset.cons_subset,
        Multiset.singleton_subset]
      have hn := A.charpoly_monic.ne_zero
      exact ⟨(Polynomial.mem_roots hn).mpr ex, (Polynomial.mem_roots hn).mpr ey,
        (Polynomial.mem_roots hn).mpr ez⟩
    · simp [hh.roots_charpoly_eq_eigenvalues]
  constructor
  · apply hh.posDef_iff_eigenvalues_pos.mpr
    intro i
    have hi : (hh.eigenvalues i : ℂ) ∈ A.charpoly.roots := by
      rw [hh.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [roots] at hi
    simp only [Multiset.mem_cons, Multiset.mem_singleton, Complex.ofReal_inj] at hi
    rcases hi with h | h | h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hx.trans hxy
    · exact h.symm ▸ (hx.trans hxy).trans hyz
  · simp [entropy, roots, add_assoc]

end Qutrit
