import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Matched complements in a rank layer

The two lists of subspaces have a common index type. A permutation M matches
an image to a complementary kernel and d records the invertible middle map.
-/

namespace MatrixMapping

open Function

variable {I G : Type} [AddCommGroup I] [Group G]

def layerProduct (p : I → I → Option G) :
    Option (I × G × I) → Option (I × G × I) → Option (I × G × I)
  | some x, some y => (p x.2.2 y.1).map (fun a => (x.1, x.2.1 * a * y.2.1, y.2.2))
  | _, _ => none

def matchedAssignment (M : Equiv.Perm I) (d : I → G) (F : Equiv.Perm G) :
    Equiv.Perm (I × G × I) where
  toFun x := (M x.2.2, (d x.2.2)⁻¹ * F x.2.1, x.1 + x.2.2)
  invFun y := (y.2.2 - M.symm y.1, F.symm (d (M.symm y.1) * y.2.1), M.symm y.1)
  left_inv := by
    rintro ⟨i,g,a⟩
    simp
  right_inv := by
    rintro ⟨j,h,b⟩
    simp

private def productPermutation (D : Equiv.Perm G) : Equiv.Perm (I × G × I) where
  toFun x := (x.1, D x.2.1, x.1 + x.2.2)
  invFun y := (y.1, D.symm y.2.1, y.2.2 - y.1)
  left_inv := by
    rintro ⟨i,g,a⟩
    simp
  right_inv := by
    rintro ⟨i,g,b⟩
    simp

theorem matched_complete (p : I → I → Option G)
    (M : Equiv.Perm I) (d : I → G) (hd : ∀ a, p a (M a) = some (d a))
    (F : Equiv.Perm G) (hf : Bijective (fun x => x * F x)) :
    Bijective (fun x => layerProduct p x ((matchedAssignment M d F).optionCongr x)) := by
  let D := Equiv.ofBijective _ hf
  have he : (fun x => layerProduct p x ((matchedAssignment M d F).optionCongr x)) =
      (productPermutation (I := I) D).optionCongr := by
    funext x
    rcases x with _ | ⟨i,g,a⟩
    · rfl
    · change (p a (M a)).map (fun v => (i, g * v * ((d a)⁻¹ * F g), i + a)) =
        some (i, g * F g, i + a)
      simp [hd, mul_assoc]
  rw [he]
  exact Equiv.bijective _

/-- Projection onto a diagonal group and an additive row. Neither
the section nor the map on the row has to commute with the other factor. -/
theorem block_complete {D V : Type} [Group D] [AddGroup V]
    (s : D → G) (u : V → G)
    (hm : ∀ v w, u (v + w) = u v * u w)
    (coordinates : Bijective (fun x : D × V => s x.1 * u x.2))
    (other : Bijective (fun x : D × V => u x.2 * s x.1))
    (twist : ∀ d e, ∃ R : Equiv.Perm V, ∀ v, s d * u v * s e = s (d * e) * u (R v))
    (P : Equiv.Perm D) (Q : Equiv.Perm V)
    (hP : Bijective (fun d => d * P d)) (hQ : Bijective (fun v => v + Q v)) :
    ∃ F : Equiv.Perm G, (∀ d v, F (s d * u v) = u (Q v) * s (P d)) ∧
      Bijective (fun x => x * F x) := by
  let e := Equiv.ofBijective _ coordinates
  let h := Equiv.ofBijective _ other
  let F := e.symm.trans ((P.prodCongr Q).trans h)
  have he (d : D) (v : V) : F (s d * u v) = u (Q v) * s (P d) := by
    change h ((P.prodCongr Q) (e.symm (e (d,v)))) = h ((P.prodCongr Q) (d,v))
    rw [e.symm_apply_apply]
  refine ⟨F, he, ?_⟩
  let R := fun d e => (twist d e).choose
  have hr := fun d e => (twist d e).choose_spec
  let pd := Equiv.ofBijective _ hP
  let qv := Equiv.ofBijective _ hQ
  let Z : Equiv.Perm (D × V) :=
    { toFun := fun x => (pd x.1, R x.1 (P x.1) (qv x.2))
      invFun := fun x => (pd.symm x.1,
        qv.symm ((R (pd.symm x.1) (P (pd.symm x.1))).symm x.2))
      left_inv := by rintro ⟨d,v⟩; simp
      right_inv := by rintro ⟨d,v⟩; simp }
  have hout : (fun g => g * F g) = e.symm.trans (Z.trans e) := by
    funext g
    obtain ⟨⟨d,v⟩, rfl⟩ := e.surjective g
    change s d * u v * F (s d * u v) = e (Z (e.symm (e (d,v))))
    rw [he, e.symm_apply_apply, ← mul_assoc, mul_assoc (s d) (u v), ← hm]
    exact hr d (P d) (v + Q v)
  rw [hout]
  exact Equiv.bijective _

end MatrixMapping

#print axioms MatrixMapping.matched_complete
#print axioms MatrixMapping.block_complete

#print axioms MatrixMapping.layerProduct
#print axioms MatrixMapping.matchedAssignment
