import InnerDefs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace InnerMatrix

/-- Row-major coordinates for a two-by-two matrix. -/
structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

namespace Mat

variable {R : Type}

theorem ext {x y : Mat R} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x
  cases y
  simp_all

instance finiteMat [Finite R] : Finite (Mat R) :=
  Finite.of_injective (fun x : Mat R => (x.a, x.b, x.c, x.d)) (by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
    simpa using h)

def product [CommRing R] (x y : Mat R) : Mat R :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

instance matrixMonoid [CommRing R] : Monoid (Mat R) where
  mul := product
  one := ⟨1,0,0,1⟩
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    apply Mat.ext <;> dsimp [product] <;> ring
  one_mul x := by
    change product ⟨1,0,0,1⟩ x = x
    apply Mat.ext <;> simp [product]
  mul_one x := by
    change product x ⟨1,0,0,1⟩ = x
    apply Mat.ext <;> simp [product]

def reduce (n : ℕ) (x : Mat ℤ) : Mat (ZMod n) :=
  ⟨x.a, x.b, x.c, x.d⟩

theorem reduce_mul (n : ℕ) (x y : Mat ℤ) :
    reduce n (x * y) = reduce n x * reduce n y := by
  change reduce n (product x y) = product (reduce n x) (reduce n y)
  simp [reduce, product]

private theorem int_detect {x y : ℤ}
    (h : ∀ n : ℕ, [NeZero n] → (x : ZMod n) = (y : ZMod n)) : x = y := by
  by_contra hne
  let n := (x - y).natAbs + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have hd : (n : ℤ) ∣ x - y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, h n, sub_self]
  have hbound := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hne)
  rw [Int.natAbs_natCast] at hbound
  exact Nat.not_succ_le_self _ hbound

/-- Every multiplicative submonoid of these integer matrices is residually finite. -/
theorem submonoid_rf (M : Submonoid (Mat ℤ)) : IsRF M := by
  intro x y hxy
  by_contra hn
  have heq (n : ℕ) [NeZero n] : reduce n x.val = reduce n y.val := by
    let f : M →ₙ* Mat (ZMod n) := ⟨fun a => reduce n a.val, fun a b => reduce_mul n a.val b.val⟩
    exact Classical.byContradiction fun h => hn ⟨_, inferInstance, inferInstance, f, h⟩
  apply hxy
  apply Subtype.ext
  exact Mat.ext (int_detect fun n _ => congrArg Mat.a (heq n))
    (int_detect fun n _ => congrArg Mat.b (heq n))
    (int_detect fun n _ => congrArg Mat.c (heq n))
    (int_detect fun n _ => congrArg Mat.d (heq n))

end Mat

def gen : Set (Mat ℤ) :=
  {⟨1,0,1,1⟩, ⟨1,0,-1,1⟩, ⟨1,1,0,1⟩, ⟨0,1,0,0⟩}

def exampleMonoid : Submonoid (Mat ℤ) := Submonoid.closure gen

abbrev Carrier := ↥exampleMonoid

def T : Carrier := ⟨⟨1,0,1,1⟩, Submonoid.subset_closure (by simp [gen])⟩
def U : Carrier := ⟨⟨1,0,-1,1⟩, Submonoid.subset_closure (by simp [gen])⟩
def P : Carrier := ⟨⟨1,1,0,1⟩, Submonoid.subset_closure (by simp [gen])⟩
def Q : Carrier := ⟨⟨0,1,0,0⟩, Submonoid.subset_closure (by simp [gen])⟩
def Z : Carrier := Q * Q

theorem TU : T * U = 1 := by apply Subtype.ext; rfl
theorem UT : U * T = 1 := by apply Subtype.ext; rfl

theorem fg : IsFG Carrier := by
  let A : Set Carrier := Subtype.val ⁻¹' gen
  have ha : A.Finite := by
    have hf : gen.Finite := by simp [gen]
    exact hf.preimage Subtype.val_injective.injOn
  refine ⟨A, ha, top_unique ?_⟩
  have hone : (1 : Carrier) ∈ Subsemigroup.closure A := by
    rw [← TU]
    exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure (by simp [A, T, gen]))
      (Subsemigroup.subset_closure (by simp [A, U, gen]))
  rintro ⟨x,hx⟩ _
  exact Submonoid.closure_induction (s := gen)
    (motive := fun y hy => (⟨y, hy⟩ : Carrier) ∈ Subsemigroup.closure A)
    (fun _ h => Subsemigroup.subset_closure h) hone
    (fun _ _ _ _ h k => Subsemigroup.mul_mem _ h k) hx


theorem t_pow (n : ℕ) : (T ^ n).val = ⟨1,0,n,1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change Mat.product (T ^ n).val ⟨1,0,1,1⟩ = _
    rw [ih]
    simp [Mat.product]

theorem u_pow (n : ℕ) : (U ^ n).val = ⟨1,0,-(n : ℤ),1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change Mat.product (U ^ n).val ⟨1,0,-1,1⟩ = _
    rw [ih]
    simp [Mat.product, add_comm]

/-- The left and right stabilizer equations force all entries except the upper right to vanish. -/
theorem domain_form (x : Carrier) (hl : P * x = x) (hr : x * P = x) :
    x.val = ⟨0,x.val.b,0,0⟩ := by
  have l : Mat.product ⟨1,1,0,1⟩ x.val = x.val := congrArg Subtype.val hl
  have r : Mat.product x.val ⟨1,1,0,1⟩ = x.val := congrArg Subtype.val hr
  have ha := congrArg Mat.b r
  have hc := congrArg Mat.a l
  have hd := congrArg Mat.b l
  simp [Mat.product] at ha hc hd
  exact Mat.ext ha rfl hc hd

theorem fix_zero (n : ℕ) : U ^ n * Z * T ^ n = Z := by
  apply Subtype.ext
  change Mat.product (Mat.product (U ^ n).val ⟨0,0,0,0⟩) (T ^ n).val = ⟨0,0,0,0⟩
  simp [Mat.product]

theorem separation (n : ℕ) (hn : 0 < n) (x : Carrier) (hl : P * x = x) (hr : x * P = x)
    (hl' : P * (U ^ n * x * T ^ n) = U ^ n * x * T ^ n)
    (hr' : (U ^ n * x * T ^ n) * P = U ^ n * x * T ^ n) : x = Z := by
  have h := domain_form x hl hr
  have h0 : (U ^ n * x * T ^ n).val.a = 0 := congrArg Mat.a (domain_form _ hl' hr')
  change (Mat.product (Mat.product (U ^ n).val x.val) (T ^ n).val).a = 0 at h0
  rw [t_pow, u_pow, h] at h0
  have hx : x.val.b = 0 := by simpa [Mat.product, hn.ne'] using h0
  apply Subtype.ext
  change x.val = ⟨0,0,0,0⟩
  exact h.trans (by rw [hx])

theorem q_ne_zero : Q ≠ Z := by
  intro h
  have : (1 : ℤ) = 0 := congrArg (fun x : Carrier => x.val.b) h
  exact one_ne_zero this

theorem p_fixes_q : P * Q = Q ∧ Q * P = Q :=
  ⟨Subtype.ext rfl, Subtype.ext rfl⟩

theorem p_fixes_zero : P * Z = Z ∧ Z * P = Z :=
  ⟨Subtype.ext rfl, Subtype.ext rfl⟩

end InnerMatrix

#print axioms InnerMatrix.Mat.ext
#print axioms InnerMatrix.Mat.reduce_mul
#print axioms InnerMatrix.Mat.submonoid_rf
#print axioms InnerMatrix.TU
#print axioms InnerMatrix.UT
#print axioms InnerMatrix.fg
#print axioms InnerMatrix.t_pow
#print axioms InnerMatrix.u_pow
#print axioms InnerMatrix.domain_form
#print axioms InnerMatrix.fix_zero
#print axioms InnerMatrix.separation
#print axioms InnerMatrix.q_ne_zero
#print axioms InnerMatrix.p_fixes_q
#print axioms InnerMatrix.p_fixes_zero
