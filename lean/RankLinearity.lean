import RankCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Pi

noncomputable section
open Classical
open scoped BigOperators

namespace RankKernel

variable {F J : Type*} [Field F]

private theorem check_pair {s : Finset J} {f : J → Equiv.Perm F}
    (hf : ∀ k, f k 0 = 0) {i j : J} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (a b : F) :
    check s f (fun k => if k = i then a else if k = j then b else 0) =
      f i a + f j b := by
  classical
  have heq : ∀ k, f k (if k = i then a else if k = j then b else 0) =
      (if k = i then f i a else 0) + (if k = j then f j b else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp [hij]
    · by_cases hkj : k = j
      · subst k
        simp [hki]
      · simp [hki, hkj, hf]
  simp only [check, heq, Finset.sum_add_distrib]
  simp [hi, hj]

theorem linear_obstruction {C : Set (J → F)} {s : Finset J}
    {f : J → Equiv.Perm F} {i : J}
    (hi : i ∈ s) (hf : ∀ j, f j 0 = 0)
    (hsc : ∀ (w : J → F), check s f w = 0 → ∀ a : F, check s f (a • w) = 0)
    (ha : ∀ x y, f i (x+y) = f i x + f i y)
    (hv : ∀ x ∈ C, check s f x = 0) : affineSpan F C ≠ ⊤ := by
  classical
  let d : J → F := fun j => (f i).symm (-f j 1)
  have hrel (j : J) (hj : j ∈ s.erase i) (y : F) :
      f j y = -f i (y * d j) := by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
    let w : J → F := fun k => if k = i then d j else if k = j then 1 else 0
    have hw : check s f w = 0 := by
      rw [check_pair hf hi hjs (Ne.symm hji)]
      simp [d]
    have hscale := hsc w hw y
    have hsw : y • w = fun k => if k = i then y * d j else if k = j then y else 0 := by
      funext k
      simp [w, Pi.smul_apply, smul_eq_mul, mul_ite]
    rw [hsw, check_pair hf hi hjs (Ne.symm hji)] at hscale
    exact eq_neg_of_add_eq_zero_right hscale
  let g : F →+ F :=
    { toFun := f i
      map_zero' := hf i
      map_add' := ha }
  have hword (x : J → F) (hx : x ∈ C) : x i = ∑ j ∈ s.erase i, x j * d j := by
    apply (f i).injective
    have hsum : f i (x i) + ∑ j ∈ s.erase i, f j (x j) = 0 := by
      rw [Finset.add_sum_erase s (fun j => f j (x j)) hi]
      exact hv x hx
    have hrepl : (∑ j ∈ s.erase i, f j (x j)) =
        -f i (∑ j ∈ s.erase i, x j * d j) := by
      calc
        (∑ j ∈ s.erase i, f j (x j)) =
            ∑ j ∈ s.erase i, -f i (x j * d j) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hrel j hj (x j)
        _ = -(∑ j ∈ s.erase i, f i (x j * d j)) := by rw [Finset.sum_neg_distrib]
        _ = -f i (∑ j ∈ s.erase i, x j * d j) := by
          congr 1
          exact (map_sum g (fun j => x j * d j) (s.erase i)).symm
    rw [hrepl] at hsum
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hsum)
  let L : (J → F) →ₗ[F] F :=
    { toFun := fun x => x i - ∑ j ∈ s.erase i, x j * d j
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        exact add_sub_add_comm _ _ _ _
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_sub, Finset.mul_sum, mul_assoc] }
  have hspan : affineSpan F C ≤ L.ker.toAffineSubspace := by
    apply affineSpan_le.mpr
    intro x hx
    change L x = 0
    change x i - ∑ j ∈ s.erase i, x j * d j = 0
    exact sub_eq_zero.mpr (hword x hx)
  intro htop
  have he := hspan
  rw [htop] at he
  let e : J → F := Pi.single i (1 : F)
  have hunit : L e = 0 :=
    he (AffineSubspace.mem_top F (J → F) _)
  have hsumzero : (∑ j ∈ s.erase i, e j * d j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [e, hji]
  change e i - ∑ j ∈ s.erase i, e j * d j = 0 at hunit
  rw [hsumzero] at hunit
  simp [e] at hunit

end RankKernel
