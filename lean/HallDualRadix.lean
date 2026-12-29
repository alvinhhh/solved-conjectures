import HallDualCount

/-! Ordinary residue classes realize the prefix kernels on the dual side. -/

namespace HallShift.Radix

open scoped Classical

variable {P : Type} [AddCommGroup P] {p n : ℕ} [NeZero p]
    (hp : p.Prime) (f : P → ZMod (p^n))

theorem kernel_iff (i : Fin n) (u : P) :
    u ∈ (chart hp n).kernelAt f i ↔
      ∀ x, (f (x+u)).val % p^(i.val+1) = (f x).val % p^(i.val+1) := by
  constructor
  · intro h x
    apply (low_iff i.isLt _ _).mp
    intro j hj
    exact congrFun (h (x+u) x (add_sub_cancel_left _ _))
      ⟨j,Nat.lt_succ_iff.mp hj⟩
  · intro h x y e
    funext j
    have eq : y+u = x := by rw [← e,add_sub_cancel]
    have t := h y
    rw [eq] at t
    exact (low_iff i.isLt _ _).mpr t j.val (Nat.lt_succ_iff.mpr j.property)

variable [Fintype P] (cop : p.Coprime (Fintype.card P))

include cop

theorem graph_test (b : ZMod (p^n) → P) :
    Code (steps f) (graph b) ↔
      ∀ i : Fin n, ∀ y z : ZMod (p^n), y.val % p^i.val = z.val % p^i.val →
        b y - b z ∈ (chart hp n).kernelAt f i := by
  rw [(chart hp n).dual f b (by rw [ZMod.card]; exact (cop.pow_left _).symm)]
  constructor
  · intro h i y z e
    exact h i y z ((low_iff i.isLt.le y z).mpr e)
  · intro h i y z e
    exact h i y z ((low_iff i.isLt.le y z).mp e)

theorem graph_counts :
    Fintype.card (All (steps f)) = Fintype.card P * (chart hp n).dualProduct f ∧
    Fintype.card (Fixed (steps f)) =
      ∏ i : Fin n, Fintype.card ((chart hp n).kernelAt f i) ^ (p^i.val * (p-1)) :=
  (chart hp n).tree_count f (by rw [ZMod.card]; exact (cop.pow_left _).symm)

end HallShift.Radix
