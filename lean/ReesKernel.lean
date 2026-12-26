import ReesLift

/-!
# Lifting a resolution through the group kernel of a Rees matrix semigroup

The row over a quotient entry with group representative a has group
coordinate a * x. In a block with sandwich entry p and column representative b,
the column coordinates are p⁻¹ * y * p * b. This choice keeps the order of
factors even when the group is noncommutative.
-/

namespace ReesResolve
open Function

variable {I J G H T : Type} [Group G] [Group H]

def rees (p : J → I → G) (x y : I × G × J) : I × G × J :=
  (x.1, x.2.1 * p x.2.2 y.1 * y.2.1, y.2.2)

private def shiftKer (π : G →* H) (a b : G) (h : π a = (π b)⁻¹) : π.ker ≃ π.ker where
  toFun x := ⟨a * x.val * b, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.mp x.property, h]
    simp⟩
  invFun x := ⟨a⁻¹ * x.val * b⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.mp x.property,
      map_inv, map_inv, h]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    change a⁻¹ * (a * x.val * b) * b⁻¹ = x.val
    simp [← mul_assoc]
  right_inv x := by
    apply Subtype.ext
    change a * (a⁻¹ * x.val * b⁻¹) * b = x.val
    simp [← mul_assoc]

private def cosetCoords (I J : Type) (π : G →* H) (r : H → G) (hr : RightInverse r π) :
    (I × H × J) × π.ker ≃ I × G × J where
  toFun x := (x.1.1, r x.1.2.1 * x.2.val, x.1.2.2)
  invFun x := ((x.1, π x.2.1, x.2.2),
    ⟨(r (π x.2.1))⁻¹ * x.2.1, by rw [MonoidHom.mem_ker, map_mul, map_inv, hr, inv_mul_cancel]⟩)
  left_inv := by
    rintro ⟨⟨i,a,l⟩,u⟩
    have h : π (r a * u.val) = a := by
      rw [map_mul, hr, MonoidHom.mem_ker.mp u.property, mul_one]
    apply Prod.ext
    · exact congrArg (fun z => (i,z,l)) h
    · apply Subtype.ext
      change (r (π (r a * u.val)))⁻¹ * (r a * u.val) = u.val
      rw [h, inv_mul_cancel_left]
  right_inv := by
    rintro ⟨i,a,l⟩
    exact congrArg (fun z => (i,z,l)) (mul_inv_cancel_left (r (π a)) a)

/-- A resolution for the projected sandwich matrix and a complete mapping
of the kernel give a resolution of the full table. -/
theorem quotient_lift (π : G →* H) (hπ : Surjective π) (p : J → I → G)
    (t : T → (I × H × J) → (I × H × J))
    (ht : Resolution (rees (fun j i => π (p j i))) t)
    (f : π.ker → π.ker) (hf : Bijective f) (hp : Bijective (fun x => x * f x)) :
    ∃ s : T × π.ker → (I × G × J) → (I × G × J), Resolution (rees p) s := by
  obtain ⟨r, hr⟩ := hπ.hasRightInverse
  let e := cosetCoords I J π r hr
  let k := fun (x y : I × H × J) => p x.2.2 y.1 * r y.2.1
  let z := fun (x y : I × H × J) => x.2.1 * π (p x.2.2 y.1) * y.2.1
  let col := fun x y => shiftKer π (k x y)⁻¹ (k x y) (map_inv π _)
  have hs : ∀ x y, π ((r (z x y))⁻¹ * r x.2.1) = (π (k x y))⁻¹ := by
    intro x y
    dsimp only [k,z]
    rw [map_mul, map_inv, hr, hr, map_mul, hr]
    simp [mul_assoc]
  let sym := fun x y => shiftKer π _ _ (hs x y)
  refine lift_resolution _ _ t ht e col sym ?_ f hf hp
  rintro ⟨i,a,l⟩ ⟨j,b,m⟩ u v
  change (i, r a * u.val * p l j *
      (r b * (((p l j * r b)⁻¹ * v.val) * (p l j * r b))), m) =
    (i, r (a * π (p l j) * b) *
      (((r (a * π (p l j) * b))⁻¹ * r a) * (u.val * v.val) * (p l j * r b)), m)
  simp [mul_assoc]

end ReesResolve

#print axioms ReesResolve.quotient_lift

#print axioms ReesResolve.rees
