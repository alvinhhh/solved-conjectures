import HallAnswer
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Coordinatewise primary projections for products of cyclic groups. -/

namespace HallShift.Coordinates

variable {p : ℕ} (hp : p.Prime)

def one (n : ℕ) [NeZero n] (h : p.Prime) :
    ZMod n ≃+* ZMod (ordProj[p] n) × ZMod (ordCompl[p] n) :=
  (ZMod.ringEquivCongr (Nat.ordProj_mul_ordCompl_eq_self n p).symm).trans
    (ZMod.chineseRemainder ((Nat.coprime_ordCompl h (NeZero.ne n)).pow_left _))

theorem first {n : ℕ} [NeZero n] (x : ZMod n) :
    (one n hp x).1 = (x.val : ZMod (ordProj[p] n)) := by
  calc
    _ = (one n hp (↑x.val)).1 := by rw [ZMod.natCast_zmod_val]
    _ = _ := by rw [map_natCast]; rfl

variable {ι : Type} (n : ι → ℕ) [∀ j, NeZero (n j)]

abbrev Host := ∀ j, ZMod (n j)
abbrev Primary (p : ℕ) := ∀ j, ZMod (ordProj[p] (n j))
abbrev Rest (p : ℕ) := ∀ j, ZMod (ordCompl[p] (n j))

def split : Host n ≃+ Primary n p × Rest n p where
  toFun x := (fun j => (one (n j) hp (x j)).1, fun j => (one (n j) hp (x j)).2)
  invFun y := fun j => (one (n j) hp).symm (y.1 j, y.2 j)
  left_inv x := by
    funext j
    exact (one (n j) hp).symm_apply_apply (x j)
  right_inv y := by
    apply Prod.ext
    · funext j
      exact congrArg Prod.fst ((one (n j) hp).apply_symm_apply (y.1 j,y.2 j))
    · funext j
      exact congrArg Prod.snd ((one (n j) hp).apply_symm_apply (y.1 j,y.2 j))
  map_add' x y := by
    apply Prod.ext
    · funext j
      exact congrArg Prod.fst (map_add (one (n j) hp) (x j) (y j))
    · funext j
      exact congrArg Prod.snd (map_add (one (n j) hp) (x j) (y j))

include hp

theorem same (x y : Host n) :
    (split hp n x).1 = (split hp n y).1 ↔
      ∀ j, (x j).val % (ordProj[p] (n j)) = (y j).val % (ordProj[p] (n j)) := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  change (one (n j) hp (x j)).1 = (one (n j) hp (y j)).1 ↔ _
  rw [first, first, ZMod.natCast_eq_natCast_iff']

omit hp in
theorem size (p : ℕ) (s : Finset ι) :
    (∏ j ∈ s, ordProj[p] (n j)) = ordProj[p] (∏ j ∈ s, n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, ih]
    exact (Nat.ordProj_mul p (NeZero.ne _) (Finset.prod_ne_zero_iff.mpr
      (fun i _ => NeZero.ne (n i)))).symm

end HallShift.Coordinates
