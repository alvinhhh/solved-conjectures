import CollisionTest
import Mathlib.Logic.Equiv.Sum

/-! Replace the paired-record formulation by equal integer counts. -/

namespace OrderCollision

variable {I C R : Type} [Fintype I] [Fintype R]

def reading (D : Table I C R) (x : I → ℤ) (p : R) : (ℕ × ℕ) × ℤ :=
  (D.tag p, value (D.flow p) x)

def frequency (D : Table I C R) (x : I → ℤ) (k : (ℕ × ℕ) × ℤ) : ℕ :=
  Fintype.card {p // reading D x p = k}

def pairFiber (D : Table I C R) (x y : I → ℤ) (e : R ≃ R)
    (h : ∀ p, reading D x p = reading D y (e p)) (k : (ℕ × ℕ) × ℤ) :
    {p // reading D x p = k} ≃ {p // reading D y p = k} where
  toFun p := ⟨e p.val, (h p.val).symm.trans p.property⟩
  invFun q := ⟨e.symm q.val, by rw [h, e.apply_symm_apply]; exact q.property⟩
  left_inv p := by apply Subtype.ext; exact e.symm_apply_apply _
  right_inv p := by apply Subtype.ext; exact e.apply_symm_apply _

theorem histogram_eq (D : Table I C R) (x y : I → ℤ) :
    equalCounts D x y ↔ frequency D x = frequency D y := by
  constructor
  · rintro ⟨e, he⟩
    have h : ∀ p, reading D x p = reading D y (e p) :=
      fun p => Prod.ext (he p).1 (he p).2
    funext k
    exact Fintype.card_congr (pairFiber D x y e h k)
  · intro h
    let g := fun k => Fintype.equivOfCardEq (α := {p // reading D x p = k})
      (β := {p // reading D y p = k}) (congrFun h k)
    let e : R ≃ R := ((Equiv.sigmaFiberEquiv (reading D x)).symm.trans
      (Equiv.sigmaCongrRight g)).trans (Equiv.sigmaFiberEquiv (reading D y))
    refine ⟨e, ?_⟩
    intro p
    have ep : reading D y (e p) = reading D x p :=
      (g (reading D x p) ⟨p, rfl⟩).property
    exact ⟨congrArg Prod.fst ep.symm, congrArg Prod.snd ep.symm⟩

def separates (D : Table I C R) : Prop :=
  ∀ x y, allowed D x → allowed D y → frequency D x = frequency D y →
    ∀ c, |value (D.cycle c) x| = |value (D.cycle c) y|

theorem bounded_test (D : Table I C R) :
    separates D ↔
      ∀ x y, (∀ i, |x i| ≤ (radius (I ⊕ I) : ℤ)) →
        (∀ i, |y i| ≤ (radius (I ⊕ I) : ℤ)) →
        allowed D x → allowed D y → frequency D x = frequency D y →
        ∀ c, |value (D.cycle c) x| = |value (D.cycle c) y| := by
  constructor
  · exact fun h x y _ _ => h x y
  · intro test x y hx hy eq c
    by_contra bad
    have coll : collision D x y := ⟨hx, hy, (histogram_eq D x y).mpr eq, c, bad⟩
    obtain ⟨v,w,⟨hv,hw,he,⟨j,ne⟩⟩,bv,bw⟩ := (collision_box D).mp ⟨x,y,coll⟩
    exact ne (test v w bv bw hv hw ((histogram_eq D v w).mp he) j)

end OrderCollision
