import LinePorts

/-! Orientation for each adjacency in the nested cube. -/
namespace KuhnLine
open Equiv
variable {d : ℕ}

/-- Adjacent transpositions preserve the order along the shared facet. -/
theorem interior {L M : Colors d} {h : Fin (d+1)} {P : Order (d+1)}
    (p : Port L h P) (keep : ∀ i, i ≠ h → M i = L i)
    (π : Order d) {x y : Fin d} (xy : x ≠ y) :
    Port M h P ∧ direction (π * swap x y) P = -direction π P := by
  constructor
  · intro i
    rw [p i]
    split
    · rfl
    · next ne => rw [keep i ne]
  · simp [direction, map_mul, Perm.sign_swap xy]

theorem rotate_cast (i : Fin d) :
    finRotate (d+1) i.castSucc = i.succ := finRotate_of_lt i.isLt

/-- The two end facets, shared by cyclically shifted orderings. -/
theorem at_ends (hd : 0 < d) {L M : Colors d} {P : Order (d+1)}
    (p : Port L 0 P) (keep : ∀ i : Fin d, M i.castSucc = L i.succ)
    (π : Order d) :
    Port M (Fin.last d) (P * finRotate (d+1)) ∧
    direction (π * finRotate d) (P * finRotate (d+1)) = -direction π P := by
  constructor
  · intro i
    rw [Perm.mul_apply]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [finRotate_last,p.at_hole,ite_eq_left rfl]
    · rw [rotate_cast,p j.succ,ite_eq_right (Fin.succ_ne_zero j),
        ite_eq_right (Fin.castSucc_ne_last j),keep]
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    simp only [direction,map_mul,sign_finRotate,Units.val_mul,
      Nat.succ_sub_one,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
    have e : (-1:ℤ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
    calc
      _ = -((-1:ℤ)^(n+1) * (Perm.sign π : ℤ) * (Perm.sign P : ℤ)) *
          ((-1:ℤ)^n * (-1)^n) := by simp only [pow_succ]; ring
      _ = _ := by rw [e,mul_one]

/-- Add the new largest coordinate as the first step. -/
def prepend (π : Order d) : Order (d+1) :=
  (finRotate (d+1))⁻¹ * Perm.decomposeFin.symm (0,π)

theorem prepend_zero (π : Order d) : prepend π 0 = Fin.last d := by
  rw [prepend,Perm.mul_apply,Perm.decomposeFin_symm_apply_zero]
  exact (finRotate (d+1)).symm_apply_eq.mpr finRotate_last.symm

theorem prepend_succ (π : Order d) (i : Fin d) :
    prepend π i.succ = (π i).castSucc := by
  rw [prepend,Perm.mul_apply,Perm.decomposeFin_symm_apply_succ,Equiv.swap_self]
  exact (finRotate (d+1)).symm_apply_eq.mpr (rotate_cast _).symm

theorem prepend_sign (π : Order d) :
    (Perm.sign (prepend π) : ℤ) = (-1)^d * (Perm.sign π : ℤ) := by
  rw [prepend,map_mul,Perm.sign_inv,sign_finRotate,Perm.decomposeFin.symm_sign]
  simp

/-- A complete lower simplex has upward sign minus its full sign. At the
next dimension the corresponding zero omission has the full sign. -/
theorem between {L : Colors (d+1)} (π : Order d) (P : Order (d+1))
    (keep : ∀ i, L i.succ = (P i).castSucc) :
    Port L 0 (prepend P) ∧ direction (prepend π) (prepend P) = direction π P := by
  constructor
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [prepend_zero,ite_eq_left rfl]
    · rw [prepend_succ,ite_eq_right (Fin.succ_ne_zero i),keep]
  · rw [direction,direction,prepend_sign,prepend_sign]
    have e : (-1:ℤ)^(d+1) * (-1)^(d+1) = 1 := by rw [← mul_pow]; simp
    calc
      _ = ((-1:ℤ)^(d+1) * (-1)^(d+1)) *
          ((-1)^d * (Perm.sign π : ℤ) * (Perm.sign P : ℤ)) := by ring
      _ = _ := by rw [e, one_mul]

theorem source (π : Order 0) (P : Order 1) : -direction π P = -1 := by
  rw [Subsingleton.elim π 1,Subsingleton.elim P 1]
  simp [direction]

end KuhnLine

#print axioms KuhnLine.interior
#print axioms KuhnLine.rotate_cast
#print axioms KuhnLine.at_ends
#print axioms KuhnLine.prepend
#print axioms KuhnLine.prepend_zero
#print axioms KuhnLine.prepend_succ
#print axioms KuhnLine.prepend_sign
#print axioms KuhnLine.between
#print axioms KuhnLine.source
