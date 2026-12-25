import SVLoop

/-! An order-eight commutative loop satisfying i), ii), iv), vi) but neither iii) nor v).

`(false, z)` is the element `z` of the cyclic subloop `A`, and `(true, z)` is `x_z`. -/

namespace AssocTest

/-- `a·b = a+b`, `a·x_c = x_c·a = x_{a xor c}`, `x_c·x_d = c+d`. -/
def oct : Law (Bool × Fin 4) where
  e := (false, 0)
  mul a b := (xor a.1 b.1, if xor a.1 b.1 then a.2 ^^^ b.2 else a.2 + b.2)
  ld a b := (xor a.1 b.1, if b.1 then a.2 ^^^ b.2 else b.2 - a.2)
  rd b a := (xor b.1 a.1, if b.1 then b.2 ^^^ a.2 else b.2 - a.2)

/-- The cyclic subloop of order four. -/
def core : Set (Bool × Fin 4) := {x | x.1 = false}

/-! ### Affine dihedral maps -/

private def aff (s : Bool) (c z : Fin 4) : Fin 4 := if s then c - z else c + z

private theorem aff_comp : ∀ s c t d z,
    aff s c (aff t d z) = aff (xor s t) (aff s c d) z := by decide +kernel

private theorem aff_zero : ∀ s c, aff s c 0 = c := by decide +kernel

private theorem aff_invol : ∀ s z, aff s 0 (aff s 0 z) = z := by decide +kernel

private theorem aff_add : ∀ s a b,
    aff s 0 (a + b) = aff s 0 a + aff s 0 b := by decide +kernel

/-! ### Every translation is affine on each coset -/

private theorem step_left : ∀ i a p, ∃ r s c, ∀ w,
    oct.mul (i, a) (p, w) = (r, aff s c w) := by decide +kernel

private theorem step_right : ∀ i a p, ∃ r s c, ∀ w,
    oct.mul (p, w) (i, a) = (r, aff s c w) := by decide +kernel

private theorem step_unleft : ∀ i a p, ∃ r s c, ∀ w,
    oct.ld (i, a) (p, w) = (r, aff s c w) := by decide +kernel

private theorem step_unright : ∀ i a p, ∃ r s c, ∀ w,
    oct.rd (p, w) (i, a) = (r, aff s c w) := by decide +kernel

private theorem push {g f : Bool × Fin 4 → Bool × Fin 4}
    (hg : ∀ p, ∃ r s c, ∀ w, g (p, w) = (r, aff s c w))
    (hf : ∃ p s c, ∀ z, f (false, z) = (p, aff s c z)) :
    ∃ p s c, ∀ z, g (f (false, z)) = (p, aff s c z) := by
  obtain ⟨p, t, d, h⟩ := hf
  obtain ⟨r, s, c, k⟩ := hg p
  exact ⟨r, xor s t, aff s c d, fun z => by rw [h, k, aff_comp]⟩

/-- A word sends `A` into one coset, by an affine dihedral map. -/
private theorem word_aff {f : Bool × Fin 4 → Bool × Fin 4} (hf : Word oct f) :
    ∃ p s c, ∀ z, f (false, z) = (p, aff s c z) := by
  induction hf with
  | start => exact ⟨false, false, 0, by decide +kernel⟩
  | left a _ ih => exact push (g := fun y => oct.mul a y) (step_left a.1 a.2) ih
  | right a _ ih => exact push (g := fun y => oct.mul y a) (step_right a.1 a.2) ih
  | unleft a _ ih => exact push (g := fun y => oct.ld a y) (step_unleft a.1 a.2) ih
  | unright a _ ih => exact push (g := fun y => oct.rd y a) (step_unright a.1 a.2) ih

/-! ### Every word permutes the two cosets -/

private theorem xor_left : ∀ a p x : Bool, xor a (xor p x) = xor (xor a p) x := by decide

private theorem xor_right : ∀ a p x : Bool, xor (xor p x) a = xor (xor a p) x := by decide

private theorem word_flag {f : Bool × Fin 4 → Bool × Fin 4} (hf : Word oct f) :
    ∃ p, ∀ x, (f x).1 = xor p x.1 := by
  induction hf with
  | start => exact ⟨false, fun x => (Bool.false_xor x.1).symm⟩
  | left a _ ih =>
    obtain ⟨p, h⟩ := ih
    exact ⟨xor a.1 p, fun x => (congrArg (xor a.1) (h x)).trans (xor_left _ _ _)⟩
  | right a _ ih =>
    obtain ⟨p, h⟩ := ih
    exact ⟨xor a.1 p, fun x => (congrArg (fun t => xor t a.1) (h x)).trans (xor_right _ _ _)⟩
  | unleft a _ ih =>
    obtain ⟨p, h⟩ := ih
    exact ⟨xor a.1 p, fun x => (congrArg (xor a.1) (h x)).trans (xor_left _ _ _)⟩
  | unright a _ ih =>
    obtain ⟨p, h⟩ := ih
    exact ⟨xor a.1 p, fun x => (congrArg (fun t => xor t a.1) (h x)).trans (xor_right _ _ _)⟩

/-! ### Inner maps -/

private theorem inner_flag {f : Bool × Fin 4 → Bool × Fin 4} (hf : Inner oct f)
    (x : Bool × Fin 4) : (f x).1 = x.1 := by
  obtain ⟨p, h⟩ := word_flag hf.1
  have h0 : false = xor p false := (congrArg Prod.fst hf.2).symm.trans (h oct.e)
  rw [Bool.xor_false] at h0
  rw [h x, ← h0, Bool.false_xor]

/-- An inner map restricts to `z ↦ z` or `z ↦ -z` on `A`. -/
private theorem inner_core {f : Bool × Fin 4 → Bool × Fin 4} (hf : Inner oct f) :
    ∃ s, ∀ z, f (false, z) = (false, aff s 0 z) := by
  obtain ⟨p, s, c, h⟩ := word_aff hf.1
  have h0 : ((false, 0) : Bool × Fin 4) = (p, aff s c 0) := hf.2.symm.trans (h 0)
  rw [aff_zero] at h0
  obtain ⟨hp, hc⟩ := Prod.mk.inj h0
  subst hp
  subst hc
  exact ⟨s, h⟩

/-! ### The loop laws and the conditions -/

private theorem oct_loop : IsLoop oct := by
  have h1 : ∀ i a, oct.mul oct.e (i, a) = (i, a) := by decide +kernel
  have h2 : ∀ i a, oct.mul (i, a) oct.e = (i, a) := by decide +kernel
  have h3 : ∀ i a j b, oct.ld (i, a) (oct.mul (i, a) (j, b)) = (j, b) := by decide +kernel
  have h4 : ∀ i a j b, oct.mul (i, a) (oct.ld (i, a) (j, b)) = (j, b) := by decide +kernel
  have h5 : ∀ i a j b, oct.rd (oct.mul (i, a) (j, b)) (j, b) = (i, a) := by decide +kernel
  have h6 : ∀ i a j b, oct.mul (oct.rd (i, a) (j, b)) (j, b) = (i, a) := by decide +kernel
  exact ⟨fun a => h1 a.1 a.2, fun a => h2 a.1 a.2,
    fun a b => h3 a.1 a.2 b.1 b.2, fun a b => h4 a.1 a.2 b.1 b.2,
    fun a b => h5 a.1 a.2 b.1 b.2, fun a b => h6 a.1 a.2 b.1 b.2⟩

private theorem xor_core : ∀ a b : Bool, a = false → b = false → xor a b = false := by decide

private theorem eq_of_xor : ∀ a b : Bool, xor a b = false → a = b := by decide

private theorem oct_normal : Normal oct core := by
  refine ⟨⟨rfl, fun a ha b hb => ⟨xor_core _ _ ha hb, xor_core _ _ ha hb,
    xor_core _ _ ha hb⟩⟩, fun f hf a => ?_⟩
  change (f a).1 = false ↔ a.1 = false
  rw [inner_flag hf a]

private theorem oct_C1 : C1 oct core := by
  intro f hf
  obtain ⟨s, hs⟩ := inner_core hf
  refine ⟨⟨fun a ha => (inner_flag hf a).trans ha, ?_, ?_⟩, ?_⟩
  · rintro ⟨i, a⟩ (rfl : i = false) ⟨j, b⟩ (rfl : j = false) h
    rw [hs, hs] at h
    have h' := congrArg (aff s 0) (congrArg Prod.snd h)
    exact congrArg (Prod.mk false) ((aff_invol s a).symm.trans (h'.trans (aff_invol s b)))
  · rintro ⟨i, b⟩ (rfl : i = false)
    exact ⟨(false, aff s 0 b), rfl, by rw [hs, aff_invol]⟩
  · rintro ⟨i, a⟩ (rfl : i = false) ⟨j, b⟩ (rfl : j = false)
    rw [hs, hs]
    exact (hs (a + b)).trans (congrArg (Prod.mk false) (aff_add s a b))

private theorem oct_C2 : C2 oct core := by
  have h : ∀ i a j b, oct.mul (i, a) (j, b) = oct.mul (j, b) (i, a) := by decide +kernel
  exact fun a _ b _ => h a.1 a.2 b.1 b.2

private theorem oct_C4 : C4 oct core := by
  have h : ∀ a b i x, oct.mul (oct.mul (false, a) (i, x)) (false, b) =
      oct.mul (false, a) (oct.mul (i, x) (false, b)) := by decide +kernel
  rintro ⟨i, a⟩ (rfl : i = false) ⟨j, b⟩ (rfl : j = false) x
  exact h a b x.1 x.2

/-- The associator depends on its last argument only through the coset. -/
private theorem assoc_flag : ∀ a i x r u,
    assoc oct (false, a) (i, x) (r, u) = assoc oct (false, a) (i, x) (r, 0) := by
  decide +kernel

private theorem oct_C6 : C6 oct core := by
  rintro ⟨i, a⟩ (rfl : i = false) ⟨j, x⟩ ⟨r, u⟩ ⟨t, v⟩ h
  obtain rfl : r = t := eq_of_xor r t h
  rw [assoc_flag a j x r u, assoc_flag a j x r v]

private theorem oct_not_C3 : ¬ C3 oct core := fun h =>
  absurd (h (false, 1) rfl (false, 1) rfl (true, 0)) (by decide +kernel)

private theorem oct_not_C5 : ¬ C5 oct core := fun h =>
  absurd (h (false, 1) rfl (false, 1) rfl (true, 0)) (by decide +kernel)

theorem witness : IsLoop oct ∧ Normal oct core ∧ C1 oct core ∧ C2 oct core ∧
    C4 oct core ∧ C6 oct core ∧ ¬ C3 oct core ∧ ¬ C5 oct core :=
  ⟨oct_loop, oct_normal, oct_C1, oct_C2, oct_C4, oct_C6, oct_not_C3, oct_not_C5⟩

end AssocTest

#print axioms AssocTest.oct
#print axioms AssocTest.core
#print axioms AssocTest.witness
