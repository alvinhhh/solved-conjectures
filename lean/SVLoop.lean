import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Function

/-! Loop operations and the six conditions from Section 4. -/

namespace AssocTest

structure Law (X : Type) where
  e : X
  mul : X → X → X
  ld : X → X → X
  rd : X → X → X

variable {X : Type} (q : Law X)

def IsLoop : Prop :=
  (∀ a, q.mul q.e a = a) ∧ (∀ a, q.mul a q.e = a) ∧
  (∀ a b, q.ld a (q.mul a b) = b) ∧ (∀ a b, q.mul a (q.ld a b) = b) ∧
  (∀ a b, q.rd (q.mul a b) b = a) ∧ (∀ a b, q.mul (q.rd a b) b = a)

def assoc (a b c : X) : X := q.rd (q.rd (q.mul (q.mul a b) c) (q.mul b c)) a

/-- Translation words, allowing inverses at each step. -/
inductive Word : (X → X) → Prop where
  | start : Word id
  | left {f} (a : X) : Word f → Word (fun x => q.mul a (f x))
  | right {f} (a : X) : Word f → Word (fun x => q.mul (f x) a)
  | unleft {f} (a : X) : Word f → Word (fun x => q.ld a (f x))
  | unright {f} (a : X) : Word f → Word (fun x => q.rd (f x) a)

def Inner (f : X → X) : Prop := Word q f ∧ f q.e = q.e

variable (A : Set X)

def Subloop : Prop :=
  q.e ∈ A ∧ ∀ a ∈ A, ∀ b ∈ A, q.mul a b ∈ A ∧ q.ld a b ∈ A ∧ q.rd a b ∈ A

def Normal : Prop :=
  Subloop q A ∧ ∀ f, Inner q f → ∀ a, f a ∈ A ↔ a ∈ A

def C1 : Prop :=
  ∀ f, Inner q f → Set.BijOn f A A ∧
    ∀ a ∈ A, ∀ b ∈ A, f (q.mul a b) = q.mul (f a) (f b)

def C2 : Prop := ∀ a ∈ A, ∀ b ∈ A, q.mul a b = q.mul b a
def C3 : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ x, q.mul (q.mul a b) x = q.mul a (q.mul b x)
def C4 : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ x, q.mul (q.mul a x) b = q.mul a (q.mul x b)
def C5 : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ x, q.mul (q.mul x a) b = q.mul x (q.mul a b)
def C6 : Prop :=
  ∀ a ∈ A, ∀ x u v, q.rd u v ∈ A → assoc q a x u = assoc q a x v

def A3 : Prop := C1 q A ∧ C2 q A ∧ C3 q A ∧ C4 q A ∧ C5 q A ∧ C6 q A

end AssocTest

#print axioms AssocTest.Law
#print axioms AssocTest.IsLoop
#print axioms AssocTest.assoc
#print axioms AssocTest.Word
#print axioms AssocTest.Inner
#print axioms AssocTest.Subloop
#print axioms AssocTest.Normal
#print axioms AssocTest.C1
#print axioms AssocTest.C2
#print axioms AssocTest.C3
#print axioms AssocTest.C4
#print axioms AssocTest.C5
#print axioms AssocTest.C6
#print axioms AssocTest.A3
